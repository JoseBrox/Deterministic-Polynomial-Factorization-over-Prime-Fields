"""Tiny prime-field factoring demonstrator. Not the algorithm analyzed in the paper.

Run with no arguments to replay three explicit dense coefficient fixtures.
Coefficient arrays are in ascending powers; factors are monic.
"""
from itertools import product
from math import isqrt


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def divide(f, g, p):
    a = f.copy()
    q = [0] * max(0, len(f) - len(g) + 1)
    while len(a) >= len(g):
        i = len(a) - len(g)
        c = a[-1]
        q[i] = c
        for j, b in enumerate(g):
            a[i + j] = (a[i + j] - c * b) % p
        trim(a)
    return trim(q), a


def factor(f, p):
    if p < 2 or any(p % i == 0 for i in range(2, isqrt(p) + 1)):
        raise ValueError("p must be prime")
    f = trim([a % p for a in f])
    if not f:
        raise ValueError("the zero polynomial has no list of irreducible factors")
    lead = f[-1]
    f = [a * pow(lead, -1, p) % p for a in f]
    factors = []
    d = 1
    while 2 * d <= len(f) - 1:
        for cs in product(range(p), repeat=d):
            g = [*cs, 1]
            mult = 0
            while len(f) >= len(g):
                quotient, remainder = divide(f, g, p)
                if remainder:
                    break
                f = quotient
                mult += 1
            if mult:
                factors.append((g, mult))
        d += 1
    if len(f) > 1:
        factors.append((f, 1))
    return lead, factors


if __name__ == "__main__":
    assert factor([1, 0, 0, 0, 1], 2) == (1, [([1, 1], 4)])
    assert factor([1, 2, 1, 2], 3) == (2, [([2, 1], 1), ([1, 0, 1], 1)])
    assert factor([4], 5) == (4, [])
    print("Three tiny factorization examples passed.")
