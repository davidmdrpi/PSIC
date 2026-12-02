#!/usr/bin/env python3
"""Measure what a deployment-scale round costs on this host (one core, Python).

* entropy source: os.urandom (the kernel's ChaCha20 DRBG) and SHAKE-256 output
  rates. Neither is the *uniform* broadcast the theorem assumes: a DRBG is
  only pseudorandom, and anyone who keeps its seed can replay the broadcast.
  The numbers bound how fast this host could even emit candidate bytes.
* receiver ingest: UDP datagrams received through the kernel on loopback
  (a sender in another process; testbed-sized 1,267-byte datagrams and
  9,000-byte jumbo frames), the testbed's streaming selector with its
  whole-broadcast SHA-256 digest, and per-datagram HMAC-SHA256 verification.
  Selecting the r blocks themselves is negligible; seeing the stream is not.
* pad: the Toeplitz hash for each deployment profile's sample size.

The output is a per-core rate and, for the deployment table's rates, how many
such cores a receiver would need. Python on one core is a floor, not a design:
a real receiver would filter in the NIC or in hardware.
"""

from __future__ import annotations

import argparse
import hashlib
import hmac
import json
import math
import os
import platform
import socket
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import deployment_params as dp  # noqa: E402
import psic_net as net  # noqa: E402
import psic_testbed as tb  # noqa: E402
from stratified_extractor import Profile as ExtProfile, extract_pad  # noqa: E402


def rate(fn, total_bytes: int) -> float:
    t0 = time.perf_counter()
    fn()
    return total_bytes / (time.perf_counter() - t0)


def cpu_model() -> str:
    try:
        for line in Path("/proc/cpuinfo").read_text().splitlines():
            if line.startswith("model name"):
                return line.split(":", 1)[1].strip()
    except OSError:
        pass
    return platform.processor() or "unknown"


SENDER = r"""
import socket, sys, time
port, size, secs = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
buf = bytes(size)
end = time.monotonic() + secs
while time.monotonic() < end:
    for _ in range(256):
        try:
            s.sendto(buf, ("127.0.0.1", port))
        except OSError:
            pass
"""


def udp_ingest(size: int, secs: float) -> float:
    """Bytes per second one Python receiver gets from a busy UDP sender on loopback."""
    r = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    r.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 8 << 20)
    r.bind(("127.0.0.1", 0))
    r.settimeout(0.5)
    sender = subprocess.Popen([sys.executable, "-c", SENDER, str(r.getsockname()[1]), str(size), str(secs + 1)])
    buf = bytearray(size)
    try:
        r.recv_into(buf)  # sender is up
        got, t0 = 0, time.perf_counter()
        while time.perf_counter() - t0 < secs:
            got += r.recv_into(buf)
        return got / (time.perf_counter() - t0)
    except socket.timeout:
        return 0.0
    finally:
        sender.kill()
        sender.wait()
        r.close()


def bench(total_mib: int) -> dict:
    total = total_mib << 20
    chunk = 1 << 16
    block = os.urandom(chunk)
    out: dict = {"host": {"cpu": cpu_model(), "python": platform.python_version(),
                          "machine": platform.machine()}, "stream_mib": total_mib}

    def urandom():
        for _ in range(total // chunk):
            os.urandom(chunk)

    def shake():
        hashlib.shake_256(b"seed").digest(total)

    out["entropy_bytes_per_s"] = {"os.urandom": rate(urandom, total), "shake_256": rate(shake, total)}

    key = os.urandom(tb.KEY_BYTES)

    def keeper():
        k = tb.Keeper("honest", key)
        mv = memoryview(block)
        for _ in range(total // chunk):
            k.feed(mv)

    secs = max(0.5, total_mib / 256)
    out["receiver_bytes_per_s"] = {
        "UDP ingest, 1,267-byte datagrams": udp_ingest(1267, secs),
        "UDP ingest, 9,000-byte jumbo frames": udp_ingest(9000, secs),
        "stream selector + SHA-256 digest": rate(keeper, total),
    }
    auth = os.urandom(32)
    payload = os.urandom(net.DG_PAYLOAD)
    rid = os.urandom(16)
    header = net.DG_HEADER.pack(net.DG_MAGIC, tb.PROFILE_ID, rid, 0, 1, 0, len(payload))
    dgram = header + payload + net.dg_tag(auth, header, payload)
    n = max(1, total // len(dgram) // 4)

    def verify():
        for _ in range(n):
            hmac.compare_digest(dgram[-32:], net.dg_tag(auth, dgram[: net.DG_HEADER.size],
                                                         dgram[net.DG_HEADER.size : -32]))

    out["receiver_bytes_per_s"]["datagram HMAC verify"] = rate(verify, n * len(dgram))
    pads = {}
    for p in dp.profiles():
        size = p.read_bytes
        if size in pads:
            continue
        ext = ExtProfile(rows=p.r, column_bits=1, block_bytes=p.b // 8, output_bytes=64)
        sample, seed = os.urandom(ext.sample_bytes), os.urandom((ext.seed_bits + 7) // 8)
        t0 = time.perf_counter()
        extract_pad(sample, seed, profile=ext)
        pads[size] = round(1000 * (time.perf_counter() - t0), 3)
    out["pad_ms_by_sample_bytes"] = pads
    return out


def cores(need: float, per_core: float) -> str:
    """Whole cores required (rounded up) and the fractional core equivalent."""
    if per_core <= 0:
        return "n/a (measurement unavailable)"
    x = need / per_core
    return f"{math.ceil(x):,} ({x:,.2f})"


def report(res: dict) -> str:
    lines = [f"Host: {res['host']['cpu']}, Python {res['host']['python']} ({res['host']['machine']}), one core",
             "", "| Measurement | Rate per core |", "|---|---|"]
    for k, v in res["entropy_bytes_per_s"].items():
        lines.append(f"| entropy: {k} | {dp.fmt_rate(8 * v)} |")
    for k, v in res["receiver_bytes_per_s"].items():
        shown = dp.fmt_rate(8 * v) if v > 0 else "unavailable (no datagrams received)"
        lines.append(f"| receiver: {k} | {shown} |")
    lines += ["", "| Sample (honest reads) | Toeplitz pad, one round |", "|---|---|"]
    for size, ms in res["pad_ms_by_sample_bytes"].items():
        lines.append(f"| {int(size):,} B | {ms} ms |")  # JSON round trips turn keys into strings
    sel = 8 * res["receiver_bytes_per_s"]["UDP ingest, 9,000-byte jumbo frames"]
    src = 8 * res["entropy_bytes_per_s"]["os.urandom"]
    lines += ["", "Cores needed to keep up, at the measured per-core rates:", "",
              "| Profile | Round | Broadcast rate | Receiver cores, UDP jumbo ingest: whole (fractional) "
              "| Source cores, os.urandom: whole (fractional) |",
              "|---|---|---|---|---|"]
    for p in dp.profiles()[1:]:
        if p.fraction not in (0.05, 0.5):
            continue
        for w, sec in (("1 h", 3600), ("1 day", 86400)):
            r = p.N / sec
            lines.append(f"| {p.label}, {p.fraction:.0%} | {w} | {dp.fmt_rate(r)} | {cores(r, sel)} | "
                         f"{cores(r, src)} |")
    return "\n".join(lines)


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--mib", type=int, default=256, help="stream size per measurement (MiB)")
    ap.add_argument("--json", help="write the raw measurements")
    args = ap.parse_args(argv)
    res = bench(args.mib)
    print(report(res))
    if args.json:
        Path(args.json).write_text(json.dumps(res, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
