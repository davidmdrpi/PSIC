"""Tests for the deployment-scale profiles (scripts/deployment_params.py).

The solver checks the exact integer hypotheses of
PSIC.DeploymentProfile.profile_bsm / profile_reuse; these tests check that the
checker is sensitive, that the chosen profiles are minimal, and that the Lean
file holds exactly the solver's instances.
"""

import json
import subprocess
import sys
import tempfile
import unittest
from dataclasses import replace
from pathlib import Path

import deployment_params as dp

HERE = Path(__file__).resolve().parent


class Profiles(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ps = dp.profiles()

    def test_every_profile_satisfies_the_lean_hypotheses(self):
        self.assertEqual(len(self.ps), 1 + len(dp.BUDGETS) * len(dp.FRACTIONS))
        for p in self.ps:
            with self.subTest(p.key):
                self.assertEqual(p.checks(), {k: True for k in p.checks()})
                self.assertEqual(p.r * p.c * p.b <= p.N, True)

    def test_broadcast_meets_the_advertised_fraction_in_whole_bytes(self):
        for p in self.ps:
            pct = int(p.key.rsplit("_", 1)[1])
            with self.subTest(p.key):
                self.assertLessEqual(100 * p.s, pct * p.N)  # the adversary keeps at most pct% of N
                self.assertEqual(p.N % 8, 0)  # whole bytes on the wire
                if p.key != "lab_5":
                    self.assertEqual(p.N, dp.broadcast_bits(p.s, pct))
                    self.assertGreater(100 * p.s, pct * (p.N - 8))  # and no larger than needed

    def test_checker_is_sensitive(self):
        for p in self.ps:
            with self.subTest(p.key):
                self.assertFalse(replace(p, s=2 * p.s).checks()["H1"])  # twice the storage
                self.assertFalse(replace(p, m=p.m - p.m // 10 - 1).checks()["H1"])  # too few heavy blocks
                self.assertFalse(replace(p, hb=p.hb - 1).checks()["H3"])  # hashing threshold
                self.assertFalse(replace(p, c=p.c + 1).checks()["hN"])  # c is the most columns that fit

    def test_rows_are_minimal_for_the_chosen_block_size(self):
        for p in self.ps:
            with self.subTest(p.key):
                self.assertIsNone(dp.candidate(p.key, p.label, p.N, p.s, p.r - 1, p.b))

    def test_heavy_bits_is_the_least_threshold(self):
        for r in (2, 40, 110, 206, 535):
            h = dp.heavy_bits(dp.ELL, r)
            need = 2**dp.ELL * r * r * 2 ** (2 * dp.E)
            self.assertLessEqual(need, 2 ** (2 * h))
            self.assertGreater(need, 2 ** (2 * (h - 1)))

    def test_honest_work_depends_on_the_fraction_not_the_budget(self):
        by_fraction = {}
        for p in self.ps[1:]:
            by_fraction.setdefault(round(p.fraction, 6), set()).add((p.r, p.b))
        for fraction, layouts in by_fraction.items():
            self.assertEqual(len(layouts), 1, (fraction, layouts))

    def test_lean_file_holds_exactly_these_instances(self):
        self.assertTrue(dp.check_lean(self.ps))
        text = dp.LEAN_FILE.read_text()
        for p in self.ps:
            self.assertIn(f"theorem {p.key}_bsm", text)
            self.assertIn(f"theorem {p.key}_reuse", text)


class Bench(unittest.TestCase):
    def test_quick_benchmark_runs(self):
        with tempfile.TemporaryDirectory() as d:
            out = Path(d) / "b.json"
            proc = subprocess.run([sys.executable, str(HERE / "deployment_bench.py"), "--mib", "8", "--json", str(out)],
                                  capture_output=True, text=True, timeout=300)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            res = json.loads(out.read_text())
        self.assertTrue(all(v > 0 for v in res["entropy_bytes_per_s"].values()))
        self.assertGreater(res["receiver_bytes_per_s"]["stream selector + SHA-256 digest"], 0)
        self.assertEqual(sorted(map(int, res["pad_ms_by_sample_bytes"])),
                         sorted({p.read_bytes for p in dp.profiles()}))
        import deployment_bench as bench
        text = bench.report(res)  # a reloaded JSON report renders
        self.assertIn("whole (fractional)", text)
        broken = json.loads(json.dumps(res))
        broken["receiver_bytes_per_s"]["UDP ingest, 9,000-byte jumbo frames"] = 0.0  # missed measurement
        self.assertIn("n/a (measurement unavailable)", bench.report(broken))

    def test_core_counts_round_up(self):
        import deployment_bench as bench
        self.assertEqual(bench.cores(44.4e9, 13.4e9), "4 (3.31)")  # 3 cores would give 40.2 Gbit/s
        self.assertEqual(bench.cores(1.0, 3.0), "1 (0.33)")
        self.assertEqual(bench.cores(5.0, 0.0), "n/a (measurement unavailable)")


if __name__ == "__main__":
    unittest.main()
