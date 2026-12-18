#!/usr/bin/env python3
"""Exact controls for the v164 polynomial-norm/rational-trace proof.

Run: python research/audits_v164/check_rational_trace_batch.py
Dependency: SymPy (used only by an independent symbolic determinant oracle).

The candidate uses quotient arithmetic, power moments and Newton identities.
It deliberately uses elementary multiplication, not the asymptotically fast
triangular power-projection implementation.  These tests validate identities,
including nilpotents and colliding poles; they are not a timing claim.
"""
from __future__ import annotations

import random
import sympy as sp


class PrimeField:
    def __init__(self, p):
        self.p = p
        self.rank = 1
        self.zero = 0
        self.one = 1

    def scalar(self, x):
        return int(x) % self.p

    def add(self, x, y):
        return (x + y) % self.p

    def neg(self, x):
        return -x % self.p

    def mul(self, x, y):
        return x * y % self.p

    def flat(self, x):
        return [x]


class MonicQuotient:
    """Dense monic quotient over another commutative ring."""
    def __init__(self, base, modulus):
        assert modulus[-1] == base.one
        self.base = base
        self.modulus = tuple(modulus)
        self.degree = len(modulus) - 1
        assert self.degree >= 1
        self.rank = base.rank * self.degree
        self.zero = (base.zero,) * self.degree
        self.one = (base.one,) + (base.zero,) * (self.degree - 1)

    def scalar(self, x):
        return (self.base.scalar(x),) + self.zero[1:]

    def embed(self, x):
        return (x,) + self.zero[1:]

    def add(self, x, y):
        return tuple(self.base.add(a, b) for a, b in zip(x, y))

    def neg(self, x):
        return tuple(self.base.neg(a) for a in x)

    def mul(self, x, y):
        d, b = self.degree, self.base
        z = [b.zero for _ in range(2*d-1)]
        for i, a in enumerate(x):
            for j, c in enumerate(y):
                z[i+j] = b.add(z[i+j], b.mul(a, c))
        for j in range(2*d-2, d-1, -1):
            for i in range(d):
                z[j-d+i] = b.add(z[j-d+i], b.neg(b.mul(z[j], self.modulus[i])))
        return tuple(z[:d])

    def generator(self):
        if self.degree == 1:
            return self.embed(self.base.neg(self.modulus[0]))
        return (self.base.zero, self.base.one) + self.zero[2:]

    def flat(self, x):
        return [v for a in x for v in self.base.flat(a)]


def evaluate(ring, coefficients, x):
    y = ring.zero
    for c in reversed(coefficients):
        y = ring.add(ring.mul(y, x), c)
    return y


def derivative(base, f):
    return [base.mul(base.scalar(i), f[i]) for i in range(1, len(f))]


def mul_matrix_over_fp(A, a):
    M = A.degree
    columns = []
    for i in range(M):
        basis = tuple(int(j == i) for j in range(M))
        columns.append(A.mul(a, basis))
    return sp.Matrix(M, M, lambda i, j: columns[j][i])


def norm_and_traces(P, d, numerators, p):
    """Candidate identity algorithm. Coefficients are in increasing order."""
    F = PrimeField(p)
    A = MonicQuotient(F, P)
    C = MonicQuotient(A, d)
    U = C.generator()
    jac_A = tuple(derivative(F, P))
    jac_C = C.mul(C.embed(jac_A), evaluate(C, [C.embed(x) for x in derivative(A, d)], U))
    m = C.rank
    assert p > m

    def top(c):
        return c[-1][-1]

    powers = [C.one]
    for _ in range(m):
        powers.append(C.mul(powers[-1], U))
    traces = [top(C.mul(jac_C, powers[t])) for t in range(m+1)]
    # c[k] is the coefficient of X^(m-k) in charpoly(U).
    c = [1]
    for k in range(1, m+1):
        c.append((-sum(c[k-i]*traces[i] for i in range(1, k+1)) * pow(k, -1, p)) % p)
    Delta = list(reversed(c))

    outputs = []
    for b in numerators:
        assert len(b) <= C.degree
        bU = evaluate(C, [C.embed(x) for x in b], U)
        weight = C.mul(C.embed(jac_A), bU)
        moments = [top(C.mul(weight, powers[t])) for t in range(m)]
        Q = [0] * m
        for i, a in enumerate(Delta):
            for t in range(min(i, m)):
                Q[i-t-1] = (Q[i-t-1] + a*moments[t]) % p
        outputs.append((Q, moments))
    return Delta, outputs


def poly_expression(coefficients, X):
    return sum(int(a)*X**i for i, a in enumerate(coefficients))


def symbolic_oracle(P, d, b, p):
    """Independent norm/trace via a size-M polynomial multiplication matrix.

    det(D+Z B)=det(D)*(1+Z trace(D^-1 B)+O(Z^2)).
    This oracle forms the determinant; the proposed fast algorithm does not.
    """
    X, Z = sp.symbols('X Z')
    A = MonicQuotient(PrimeField(p), P)
    M = A.degree
    Dmat = sp.zeros(M)
    Bmat = sp.zeros(M)
    for i, coefficient in enumerate(d):
        Dmat += mul_matrix_over_fp(A, coefficient)*X**i
    for i, coefficient in enumerate(b):
        Bmat += mul_matrix_over_fp(A, coefficient)*X**i
    determinant = sp.Poly((Dmat+Z*Bmat).det(method='domain-ge'), Z, X, modulus=p)
    Delta = sp.Poly(determinant.as_expr().subs(Z, 0), X, modulus=p)
    Q = sp.Poly(sp.diff(determinant.as_expr(), Z).subs(Z, 0), X, modulus=p)
    return Delta, Q


def check_case(P, d, numerators, p=101):
    X = sp.Symbol('X')
    Delta, outputs = norm_and_traces(P, d, numerators, p)
    for b, (Q, _) in zip(numerators, outputs):
        expected_D, expected_Q = symbolic_oracle(P, d, b, p)
        assert sp.Poly(poly_expression(Delta, X), X, modulus=p) == expected_D
        assert sp.Poly(poly_expression(Q, X), X, modulus=p) == expected_Q
    return Delta, outputs


def extension_characteristic_control():
    # k=F_9=F_3[w]/(w^2+1), A=k[T]/(T^2-aT+b).
    # Relative rank 2 < p=3, but absolute rank 4 > p.
    F = PrimeField(3)
    k = MonicQuotient(F, [1, 0, 1])
    a, b = k.generator(), k.add(k.one, k.generator())
    A = MonicQuotient(k, [b, k.neg(a), k.one])
    T = A.generator()
    jac = (k.neg(a), k.scalar(2))
    s1 = A.mul(jac, T)[-1]
    s2 = A.mul(jac, A.mul(T, T))[-1]
    c1 = k.neg(s1)
    c2 = k.mul(k.neg(k.add(s2, k.mul(c1, s1))), k.scalar(2))
    assert c1 == k.neg(a) and c2 == b
    return 1


def main():
    rng = random.Random(163_20261130)
    cases = 0
    # Split, irreducible, and nonreduced coefficient algebras.  No oracle
    # decomposition is used by the candidate.
    polynomials = [
        [7, 1],
        [6, 96, 1],                 # (T-2)(T-3)
        [1, 0, 1],                 # nonsplit when p=103
        [4, 97, 1],                # (T-2)^2 over F_101
        [95, 11, 95, 1],           # (T-1)(T-2)(T-3)
    ]
    for idx, P0 in enumerate(polynomials):
        p = 103 if idx == 2 else 101
        P = [v % p for v in P0]
        A = MonicQuotient(PrimeField(p), P)
        for D in [1, 2, 3]:
            for _ in range(2):
                d = [tuple(rng.randrange(p) for _ in range(A.degree)) for _ in range(D)] + [A.one]
                bs = [[tuple(rng.randrange(p) for _ in range(A.degree)) for _ in range(D)] for _ in range(2)]
                bs.append([A.zero])
                check_case(P, d, bs, p)
                cases += 1

    # Nilpotent U extension: d=(U-T)^2, even with nonsplit T.
    for P, p in [([6, 96, 1], 101), ([1, 0, 1], 103), ([4, 97, 1], 101)]:
        A = MonicQuotient(PrimeField(p), P)
        t = A.generator()
        d = [A.mul(t, t), A.neg(A.mul(A.scalar(2), t)), A.one]
        check_case(P, d, [[A.one], [A.zero, A.one]], p)
        cases += 1

    # Two square-free supports share U=4.  Both coefficients and cancelled
    # poles are checked against an independently expanded rational sum.
    p = 101
    P = [6, 96, 1]
    A = MonicQuotient(PrimeField(p), P)
    t = A.generator()
    d = [A.mul(A.scalar(4), t), A.neg(A.add(t, A.scalar(4))), A.one]
    # p_i/d_i = 1/(X-T)+2/(X-4), respectively 1/(X-T)+(2T-5)/(X-4).
    b1 = [A.neg(A.add(A.scalar(4), A.mul(A.scalar(2), t))), A.scalar(3)]
    c = A.add(A.mul(A.scalar(2), t), A.scalar(-5))
    b2 = [A.neg(A.add(A.scalar(4), A.mul(c, t))), A.add(A.one, c)]
    Delta, outputs = check_case(P, d, [b1, b2], p)
    X = sp.Symbol('X')
    delta = sp.Poly((X-2)*(X-3)*(X-4), X, modulus=p)
    DD = sp.Poly(poly_expression(Delta, X), X, modulus=p)
    repeated = DD.exquo(delta)
    for Q, _ in outputs:
        sp.Poly(poly_expression(Q, X), X, modulus=p).exquo(repeated)
    assert sp.rem(sp.Poly(poly_expression(outputs[1][0], X), X, modulus=p),
                  sp.Poly((X-4)**2, X, modulus=p)).is_zero
    cases += 1
    extension_characteristic_control()
    print(f'Exact quotient norm/rational-trace cases: {cases}')
    print('Independent symbolic determinant identities: 98')
    print('Colliding support and complete pole cancellation: passed')
    print('Nonreduced base and nonreduced upper quotient: passed')
    print('Relative Newton characteristic p > MD with p <= EMD: passed')
    print('All rational trace controls passed; no fast-asymptotic timing claim.')


if __name__ == '__main__':
    main()
