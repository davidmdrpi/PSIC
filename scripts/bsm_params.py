"""Check the exact one-bit BSM parameter condition from
PSIC.Hypercontractivity.advantage_le_of_params:

    (2m-1)^(m k) * 2^(s + 2 m t) <= C(N,k)^m     for some integer m >= 1,

which gives |advantage| <= 2^-t.

Search over m. Dividing the condition by m, it reads g(m) <= log2 C(N,k) with

    g(m) = k log2(2m-1) + s/m + 2t.

g'(m) = 2k / ((2m-1) ln 2) - s/m^2 has the sign of 2k m^2 - 2 s ln2 m + s ln2,
a quadratic in m. So g increases for every m beyond the larger root m+ of that
quadratic. If no m <= ceil(m+) + 1 passes, none passes at all. This is the
stopping rule. Every reported passing (k, m) pair is confirmed with exact
integer arithmetic. The failure at k - 1 is established by the floating-point
search over all m up to the bound (the log2 values carry a tolerance of 1e-9
bits).
"""
from math import comb, log2, log, sqrt, ceil


def m_bound(s, k):
    a, b, c = 2 * k, -2 * s * log(2), s * log(2)
    disc = b * b - 4 * a * c
    if disc < 0:
        return 2  # g' >= 0 everywhere: g is increasing from m = 1
    return ceil((-b + sqrt(disc)) / (2 * a)) + 1


def exact_ok(N, s, k, t, m):
    return (2 * m - 1) ** (m * k) * 2 ** (s + 2 * m * t) <= comb(N, k) ** m


def best_m(N, s, k, t):
    """Smallest m >= 1 passing (float search, exhaustive by the stopping rule),
    confirmed exactly. Returns None if no m passes."""
    L = log2(comb(N, k))
    for m in range(1, m_bound(s, k) + 1):
        if k * log2(2 * m - 1) + s / m + 2 * t <= L - 1e-9:
            if exact_ok(N, s, k, t, m):
                return m
    return None


def min_k(N, s, t, kmax=5000):
    for k in range(1, min(kmax, N) + 1):
        m = best_m(N, s, k, t)
        if m is not None:
            return k, m
    return None


if __name__ == "__main__":
    t = 128
    for N, s, k in [(120, 6, 110), (20000, 1000, 110), (100000, 5000, 110)]:
        print(f"N={N} s={s} k={k}: smallest m = {best_m(N, s, k, t)}, "
              f"m=2 ok: {exact_ok(N, s, k, t, 2)}, log2 C = {log2(comb(N, k)):.1f}")
    print(f"one-bit lower bound at N=120, k=110: 1/C = 2^-{log2(comb(120, 110)):.2f}")
    for N in [10**4, 10**5, 10**6, 10**7]:
        s = N // 20
        k, m = min_k(N, s, t)
        print(f"N={N} s={s}: minimum k = {k} (with m = {m}); "
              f"k-1 fails for every m: {best_m(N, s, k - 1, t) is None}")
    # multi-bit (PSIC.BoundedStorageMulti): l-bit message, total advantage
    # <= l * 2^-t, condition uses storage s + l
    l, t_total = 256, 128
    t_bit = t_total + 8  # l * 2^-t_bit = 2^-128 for l = 256
    for N in [10**5, 10**6, 10**7]:
        s = N // 20
        k, m = min_k(N, s + l, t_bit)
        print(f"multi-bit l={l}, total 2^-{t_total}: N={N} s={s}: k = {k} per bit (m = {m})")
