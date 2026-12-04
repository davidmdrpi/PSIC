"""Exhaustive small-field checks of the active game's essential assumptions.

These are finite semantic controls, not numerical evidence for the production
security parameter and not replacements for the Lean proofs.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
import unittest

P = 5


def run_round(a, point, mask, choose, safe=False):
    tag = (a * point + mask) % P
    candidate = choose(tag)
    if candidate is None:
        return (a, tag, None, False)
    b, claim = candidate
    accepts = (b == a and claim == tag) if safe else (b * point + mask) % P == claim
    return (a, tag, candidate, accepts)


def adaptive_trace(keys, safe):
    history = []
    for point, mask in keys:
        # Both the authenticated message and the attack adapt to the complete
        # earlier transcript, including rejection/acceptance and genuine tags.
        last_accept = history[-1][-1] if history else False
        last_tag = history[-1][1] if history else 0
        a = (1 + last_tag + int(last_accept)) % P
        b = (a + (2 if last_accept else 1)) % P
        history.append(run_round(a, point, mask,
                                 lambda t: (b, (t + last_tag + 1) % P), safe))
    return tuple(history)


class ActiveFeedbackModel(unittest.TestCase):
    def test_adaptive_feedback_real_ideal_distance(self):
        rounds = 3
        real, ideal = Counter(), Counter()
        forged = 0
        for flat in product(range(P), repeat=2 * rounds):
            keys = list(zip(flat[::2], flat[1::2]))
            tr, ti = adaptive_trace(keys, False), adaptive_trace(keys, True)
            real[tr] += 1
            ideal[ti] += 1
            forged += any(e[-1] for e in tr)  # every submitted vector differs
            self.assertFalse(any(e[-1] for e in ti))
        total = P ** (2 * rounds)
        tv = Fraction(sum(abs(real[h] - ideal[h]) for h in real.keys() | ideal.keys()), 2 * total)
        expected = 1 - Fraction(P - 1, P) ** rounds
        self.assertEqual(Fraction(forged, total), expected)
        self.assertEqual(tv, expected)
        self.assertLessEqual(tv, Fraction(rounds, P))

    def test_exact_delivery_drop_and_wrong_tag(self):
        for point, mask in product(range(P), repeat=2):
            self.assertTrue(run_round(2, point, mask, lambda t: (2, t))[-1])
            self.assertFalse(run_round(2, point, mask, lambda t: None)[-1])
            self.assertFalse(run_round(2, point, mask, lambda t: (2, (t + 1) % P))[-1])

    def test_negative_control_reopening_a_spent_pad(self):
        # One guessed mask succeeds with probability 1/p. Allowing the rejected
        # record to retry every possible tag under the same pad succeeds surely.
        first, repeated = 0, 0
        for point, mask in product(range(P), repeat=2):
            results = [run_round(1, point, mask, lambda t, u=u: (0, u))[-1]
                       for u in range(P)]
            first += results[0]
            repeated += any(results)
        self.assertEqual(Fraction(first, P * P), Fraction(1, P))
        self.assertEqual(Fraction(repeated, P * P), 1)

    def test_negative_control_reusing_mac_material(self):
        # Two genuine tags under the same (point, mask) reveal both values.
        # This is different from safely reusing only the sampling key over
        # fresh independent broadcasts.
        forged = 0
        for point, mask in product(range(P), repeat=2):
            t1, t2 = (point + mask) % P, (2 * point + mask) % P
            recovered_point = (t2 - t1) % P
            recovered_mask = (t1 - recovered_point) % P
            claim = (3 * recovered_point + recovered_mask) % P
            forged += run_round(2, point, mask, lambda t: (3, claim))[-1]
        self.assertEqual(Fraction(forged, P * P), 1)


if __name__ == "__main__":
    unittest.main()
