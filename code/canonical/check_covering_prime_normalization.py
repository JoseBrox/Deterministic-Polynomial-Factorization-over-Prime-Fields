"""Exact checks for the covering-prime and normalization tariff.

Finite arithmetic controls corroborate the written proof; they do not
implement the geometric lift or establish its conditional quadratic tariff.
Run with Python 3; no third-party packages are required.
"""
from fractions import Fraction as Q
import json


def factor_table(limit):
    spf = list(range(limit + 1))
    for p in range(2, int(limit ** 0.5) + 1):
        if spf[p] == p:
            for n in range(p * p, limit + 1, p):
                if spf[n] == n:
                    spf[n] = p
    return spf


def factors(n, spf):
    ans = []
    while n > 1:
        p = spf[n]
        v, d = 0, 1
        while n % p == 0:
            n //= p
            v += 1
            d *= p
        ans.append((p, v, d))
    return ans


def le_power(x, exponent, n):
    return pow(x, exponent.denominator) <= pow(n, exponent.numerator)


def check_selector(limit, s):
    spf = factor_table(limit)
    c = (s + 1) * (s + 2) / (3 * s + 4)
    beta = 5 * (s + 1) / (3 * s + 4)
    count, alternate = 0, 0
    for n in range(3, limit + 1, 2):
        fs = factors(n, spf)
        if len(fs) < 2 or sum(v for _, v, _ in fs) < 3:
            continue
        r, v, d = min(fs, key=lambda t: pow(t[0], s.numerator) * pow(t[2], s.denominator))
        cost = pow(r, s.numerator) * pow(d, s.denominator)
        bound = c * s.denominator
        assert le_power(cost, bound, n), (n, fs, r, "norm")
        assert le_power(r ** 3 * d, beta, n), (n, fs, r, "roots-1")
        assert le_power(r ** 4, beta, n), (n, fs, r, "roots-2")
        assert r ** 4 * d <= n ** 2 * r ** 3 * d
        exact_pattern = sum((Q(v, 1) / (s + v) for _, v, _ in fs), Q(0))
        assert le_power(cost, s.denominator / exact_pattern, n)
        alternate += r != fs[0][0]
        count += 1
    return {"s": str(s), "limit": limit, "mixed_nonsemiprimes": count,
            "selected_prime_not_least": alternate,
            "c": str(c), "root_beta": str(beta)}


def ledger(s, conditional=False):
    w = Q(9, 4)
    c = (s + 1) * (s + 2) / (3 * s + 4)
    beta = 5 * (s + 1) / (3 * s + 4)
    b = (s + 5) / 2
    alpha = (s + 2) / (3 * s + 4)
    gamma = (3 + c) / (b + 1)
    A = 2 + b * gamma
    D = 5 + beta - gamma
    L_rows = {
        "medium": 2 + b * gamma,
        "large_nonsemiprime": 5 + c - gamma,
        "large_semiprime": 5 - gamma + alpha * (s + 1),
        "outer_mixed": (s + 7) / 2,
        "outer_nonsquare_prime_power": 4 + s / 3,
        "inner_nonsemiprime": 4 + c,
        "scalar_composite": 3 + s / 2,
        "first_division_projection": w / 2 + 4,
        "small_root_baseline": 2 + (w + Q(11, 2)) / 2,
        "inner_closure": w + 3,
        "outer_closure": w + 2,
        "mask_and_equation": Q(5),
        "Berlekamp": w + 2,
        "cutoff": Q(4),
    }
    L2_rows = {
        "large_nonsemiprime_roots": D,
        "large_semiprime_roots": 5 - gamma + 4 * alpha,
        "medium_roots": 2 + 4 * gamma,
        "small_roots": Q(5),
        "outer_mixed_roots": Q(5),
        "outer_nonsquare_prime_power_roots": Q(5),
        "inner_nonsemiprime_roots": 4 + beta,
        "scalar_composite_roots": Q(9, 2),
        "mask_and_moving": Q(4),
    }
    assert alpha > Q(1, 3)
    assert gamma > Q(1, 2)
    assert alpha > 2 * (1 - gamma)
    assert all(v <= A for v in L_rows.values()), L_rows
    assert all(v <= D for v in L2_rows.values()), L2_rows
    assert L_rows["medium"] == L_rows["large_nonsemiprime"] == L_rows["large_semiprime"]
    if conditional:
        assert s == 4 and A == Q(527, 88) and D == Q(999, 176)
        assert 6 - A == Q(1, 88)
        assert D < 6 and 5 < 6 and 4 < 6
    else:
        assert A == Q(5809, 846) and D == Q(2432, 423)
    return {"s": str(s), "alpha": str(alpha), "gamma": str(gamma),
            "A": str(A), "D": str(D),
            "L_rows": {k: str(v) for k, v in L_rows.items()},
            "L2_rows": {k: str(v) for k, v in L2_rows.items()}}


def check_continuous_patterns():
    count = 0
    from itertools import product
    for s in (Q(13, 2), Q(17, 4), Q(4)):
        c = (s + 1) * (s + 2) / (3 * s + 4)
        for k in range(2, 6):
            for vs in product(range(1, 9), repeat=k):
                if sum(vs) < 3:
                    continue
                theta = 1 / sum((Q(v, 1) / (s + v) for v in vs), Q(0))
                assert theta <= c
                count += 1
    return count


def energy_ledger(s, gamma, alpha, A_expected, D_expected):
    """Full revised ledger using a live seed and the triangle size lemma."""
    w = Q(9, 4)
    c = (s + 1) * (s + 2) / (3 * s + 4)
    beta = 5 * (s + 1) / (3 * s + 4)
    b = (s + 5) / 2
    L_rows = {
        "medium": 2 + b * gamma,
        "large_nonsemiprime_one_seed_prime": 6 + s / 2 - (s + 6) * gamma / 4,
        "large_nonsemiprime_both_seed_primes": s + 6 - (s + 2) * gamma,
        "large_semiprime": 5 - gamma + alpha * (s + 1),
        "seed_nonsemiprime": 4 + c,
        "seed_semiprime": 4 + alpha * (s + 1),
        "outer_mixed": (s + 7) / 2,
        "outer_nonsquare_prime_power": 4 + s / 3,
        "inner_nonsemiprime": 4 + c,
        "scalar_composite": 3 + s / 2,
        "first_division_projection": w / 2 + 4,
        "large_first_projection_one_seed_prime": 3 - gamma + (w + 3) / 2 + (2 - gamma) / 4,
        "large_first_projection_both_seed_primes": 4 - 2 * gamma + (w + 3) / 2,
        "large_first_projection_semiprime": 3 - gamma + (w + 3) / 2 + alpha,
        "small_root_baseline": 2 + (w + Q(11, 2)) / 2,
        "inner_closure": w + 3,
        "outer_closure": w + 2,
        "mask_and_equation": Q(5),
        "Berlekamp": w + 2,
        "cutoff": Q(4),
    }
    L2_rows = {
        "large_one_prime_roots_1": Q(15, 2) - Q(9, 4) * gamma,
        "large_one_prime_roots_2": 7 - 2 * gamma,
        "large_one_prime_shared_roots": 6 - Q(5, 2) * gamma,
        "large_both_primes_roots": 9 - 5 * gamma,
        "large_both_primes_shared_roots": 8 - 6 * gamma,
        "large_semiprime_roots": 5 - gamma + 4 * alpha,
        "large_semiprime_shared_roots": 3 - gamma + 5 * alpha,
        "seed_nonsemiprime_roots": 4 + beta,
        "seed_semiprime_roots": 4 + 4 * alpha,
        "medium_roots": 2 + 4 * gamma,
        "small_roots": Q(5),
        "outer_mixed_roots": Q(5),
        "outer_nonsquare_prime_power_roots": Q(5),
        "inner_nonsemiprime_roots": 4 + beta,
        "scalar_composite_roots": Q(9, 2),
        "mask_and_moving": Q(4),
        "even_degree_tournament": Q(2),
    }
    assert alpha > Q(1, 3)
    assert gamma > Q(4, 5)
    assert alpha + gamma > 1
    assert max(L_rows.values()) == A_expected
    assert max(L2_rows.values()) == D_expected
    return {"s": str(s), "alpha": str(alpha), "gamma": str(gamma),
            "A": str(A_expected), "D": str(D_expected),
            "L_rows": {k: str(v) for k, v in L_rows.items()},
            "L2_rows": {k: str(v) for k, v in L2_rows.items()}}


if __name__ == "__main__":
    result = {
        "selectors": [check_selector(30000, Q(13, 2)), check_selector(30000, Q(17, 4)), check_selector(30000, Q(4))],
        "multiplicity_patterns": check_continuous_patterns(),
        "current_ledger": ledger(Q(13, 2)),
        "conditional_complete_lift_ledger": ledger(Q(4), True),
        "conditional_hypothesis": "Complete marked geometric lift, excluding separately charged branch-root data, has q^(2+epsilon) N cost including compact preparation, adapted divisor extraction, and uniformization.",
        "improved_current_energy_ledger": energy_ledger(
            Q(13, 2), Q(19, 23), Q(17, 50), Q(27, 4), Q(519, 92)),
        "conditional_fast_relation_energy_ledger": energy_ledger(
            Q(17, 4), Q(2122, 2479), Q(17, 50), Q(1597, 268), Q(13818, 2479)),
        "conditional_full_quadratic_lift_energy_ledger": energy_ledger(
            Q(4), Q(31, 36), Q(17, 50), Q(47, 8), Q(89, 16)),
    }
    assert Q(4) / (Q(27, 4) - 5) == Q(16, 7)
    assert Q(5) / (Q(27, 4) - 6) == Q(20, 3)
    assert (Q(519, 92) - 5) * Q(16, 7) < 3
    assert Q(1597, 268) < 6
    print(json.dumps(result, indent=2))
