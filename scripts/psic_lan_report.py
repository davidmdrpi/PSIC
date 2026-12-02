#!/usr/bin/env python3
"""Reconcile a standalone PSIC run with the two receiver journals, offline."""

import argparse
from collections import Counter
import hashlib
import ipaddress
import json
import math
from pathlib import Path
import re

import psic_testbed as tb


def build_report(run, journals, setting, expected_rounds=100):
    if expected_rounds < 1:
        raise ValueError("expected round count must be positive")
    trial = run["trial"]
    hosts = trial["hosts"]
    roles = {"coordinator", "broadcaster", *tb.ROLES}
    if set(hosts) != roles:
        raise ValueError("all six roles must supply trial metadata")
    rows = run["reports"]
    if not rows:
        raise ValueError("no completed rounds")
    checks = {}

    revisions = {hosts[n]["commit"] for n in roles}
    checks["matching_revisions"] = len(revisions) == 1 and all(re.fullmatch("[0-9a-f]{40}", c) for c in revisions)
    interfaces = {n: ipaddress.IPv4Address(hosts[n]["interface_ipv4"]) for n in roles - {"coordinator"}}
    if setting == "physical-lan":
        checks["physical_inventory"] = (hosts["alice"]["host"] != hosts["bob"]["host"]
                                        and interfaces["alice"] != interfaces["bob"]
                                        and all(not (ip.is_loopback or ip.is_unspecified) for ip in interfaces.values()))
        checks["clean_checkouts"] = all(host["dirty_scripts"] is False for host in hosts.values())
        checks["expected_physical_rounds"] = trial["requested_rounds"] == expected_rounds
    count = len(rows)
    checks["complete_run"] = count == trial["requested_rounds"] and len({r["round"] for r in rows}) == count
    checks["live_one_use_multicast"] = (run["key_mode"] == "one-use" and run["transport"] == "multicast"
        and all(r["mode"] == "live" and r["transport"] == "multicast" and r["seed_source"] == "fresh"
                and r["key_index"] == i and r["index"] == i for i, r in enumerate(rows)))
    checks["fresh_inputs"] = all(len({r[field] for r in rows}) == count for field in ("seed_sha256", "broadcast"))

    # Compare identities as well as counts. Equal totals can hide a missing event in another round.
    for role, event in (("alice", "emit"), ("bob", "accept")):
        expected = Counter()
        for r in rows:
            n = r["alice_emissions"] if role == "alice" else int(r["results"]["bob"]["accepted"])
            expected[(r["round"], r["seed_sha256"])] += n
        actual = Counter((e["round"], e["seed"]) for e in journals[role])
        checks[f"{role}_journal"] = (all(e["event"] == event for e in journals[role])
                                      and all(n in (0, 1) for n in expected.values()) and actual == +expected)

    # Re-evaluate the protocol evidence; ignore the coordinator's cached pass/fail labels.
    for label, ok, _ in tb.evaluate("lan", rows, run["events"], run["key_mode"], journals):
        checks[label] = ok is True
    for role in ("recorder-bounded", "recorder-control"):
        decisions = Counter((e["event"], e["round_index"], e["key_index"]) for e in run["events"]
                            if e["peer"] == role and e["event"] in ("commit", "disclose"))
        checks[f"{role}_key_schedule"] = decisions == Counter(
            (kind, r["index"], r["key_index"]) for r in rows for kind in ("commit", "disclose"))
    accepted = [r for r in rows if r["results"]["bob"]["accepted"]]
    emitted = [r for r in rows if r["alice_emissions"]]
    checks["emitted_context"] = all(bool(r["alice"]) == bool(r["alice_emissions"]) for r in rows) and all(
        r["alice"]["key_slot"] == r["key_index"] and r["alice"]["round"] == r["round"]
        and r["alice"]["seed"] == r["seed_sha256"] and r["alice"]["key_mode"] == "one-use" for r in emitted)
    checks["accepted_context"] = all(r["alice_emissions"] == 1 and r["results"]["bob"]["record_ok"] is True
                                     for r in accepted)
    recovered = sum(r["commits"]["recorder-control"]["status"] == "committed"
                    and r["results"]["recorder-control"]["record_ok"] is True for r in emitted)
    checks["full_control"] = bool(emitted) and recovered == len(emitted)
    checks["bounded_control"] = all(r["commits"]["recorder-bounded"]["status"] == "committed"
                                    and r["results"]["recorder-bounded"]["recovery"] != "untested"
                                    and r["results"]["recorder-bounded"]["replay_probe"] == "none" for r in rows)
    latencies = [r["results"]["bob"]["latency_ms"] for r in accepted]
    checks["measured_delivery"] = bool(latencies) and all(math.isfinite(t) and t >= 0 for t in latencies)
    aborts = Counter()
    for r in rows:
        bob = r["results"]["bob"]
        if not bob["accepted"]:
            alice = r["results"]["alice"]
            aborts[bob.get("reason") or alice.get("reason") or "no accepted ciphertext"] += 1
    return {"setting": setting, "passed": all(checks.values()), "checks": checks,
            "trial": trial, "attempted_rounds": count, "accepted_records": len(accepted),
            "delivery_rate": len(accepted) / count, "abort_causes": dict(aborts),
            "journal_events": {role: len(entries) for role, entries in journals.items()},
            "full_control": {"eligible": len(emitted), "recovered": recovered},
            "bob_seed_to_accept_ms": {"observations": len(latencies), "p50": tb.pct(latencies, .50),
                                      "p95": tb.pct(latencies, .95), "max": max(latencies, default=None)}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run", required=True, type=Path)
    parser.add_argument("--alice-journal", required=True, type=Path)
    parser.add_argument("--bob-journal", required=True, type=Path)
    parser.add_argument("--setting", choices=("rehearsal", "physical-lan"), required=True,
                        help="operator declaration of where the evidence was collected")
    parser.add_argument("--expected-rounds", type=int, default=100,
                        help="required number of physical-trial rounds (default: 100)")
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    if args.expected_rounds < 1:
        parser.error("--expected-rounds must be positive")
    paths = {"run": args.run, "alice": args.alice_journal, "bob": args.bob_journal}
    if args.output.resolve() in {p.resolve() for p in paths.values()}:
        parser.error("choose a separate output file to preserve the evidence")
    try:
        raw = {name: path.read_bytes() for name, path in paths.items()}
        journals = {role: [json.loads(line) for line in raw[role].splitlines()] for role in ("alice", "bob")}
        result = build_report(json.loads(raw["run"]), journals, args.setting, args.expected_rounds)
        result["input_sha256"] = {name: hashlib.sha256(data).hexdigest() for name, data in raw.items()}
        args.output.write_text(json.dumps(result, indent=2, allow_nan=False) + "\n")
    except (KeyError, OSError, ValueError, TypeError) as exc:
        parser.exit(2, f"incomplete or invalid trial evidence: {exc}\n")
    return 0 if result["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
