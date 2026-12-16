#!/usr/bin/env python3
"""Finite arithmetic for Uniform average mixing on paths. Python 3.9+, no packages."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial as fact, isqrt
import sys

if not __debug__:
    sys.exit("Use normal Python mode so assertions run.")

def pattern(v):
    return tuple(sorted(abs(x) for x in v if x))

def norm(v):
    return sum(map(abs, v))

@cache
def series(k):
    # Coefficient of z^k in exp(t(z + 1/z)) through t^8.
    return [Q(1, fact((j-k)//2)*fact((j+k)//2)) if j >= k and (j-k)%2 == 0
            else Q(0) for j in range(9)]

def multiply(a, b):
    return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(9)]

@cache
def expansion(v, s):
    g = [Q(s**j, fact(j)) for j in range(9)]
    for x in v:
        g = multiply(g, series(x))
    h = series(0).copy()
    h[0] -= 1
    terms = []
    for _ in range((8-sum(v))//2+1):
        terms.append(g)
        g = multiply(g, h)
    return terms

def coefficients(n, s=None):
    # For odd q (s is None), only charge zero coefficients are requested.
    if s is None:
        powers = [256*n**4, -288*n**3, 113*n**2, -18*n, 1]
        scales = [fact(j)**2 for j in range(5)]
    else:
        c = 2*n
        powers = [1600*c**4, -1120*c**3, 276*c**2, -28*c, 1]
        scales = [fact(2*j) for j in range(5)]
    @cache
    def f(v):
        if sum(v) > 8:
            return 0
        assert len(v) <= n
        value = sum(comb(n-len(v), a) * sum(row[2*j]*powers[j]*scales[j]
                                            for j in range(5))
                    for a, row in enumerate(expansion(v, s or 0)))
        assert value.denominator == 1
        return int(value)
    return f

# A 5 by 7 grid, folded or ordinary.
@cache
def folded(e):
    rows = []
    for A in product(range(-2, 3), repeat=2):
        for B in product(range(-3, 4), repeat=3):
            v = A + B + tuple(z for x in A for y in B for z in (x+y, x+e*y))
            if 0 < norm(v) <= 10:
                rows.append(v)
    return rows

def grid_checks():
    for e, counts in [(1, {5:8, 7:4, 8:18, 9:12, 10:30}),
                      (-1, {5:6, 7:4, 10:42})]:
        rows = folded(e)
        assert Counter(map(norm, rows)) == counts
        assert all(max(map(abs, v)) == 1 for v in rows if norm(v) < 10)
    reps = set()
    for v in product(range(-5, 6), repeat=5):
        if norm(v) + 2*sum(abs(1+x+y) for x in v[:2] for y in v[2:]) <= 5:
            reps.add(v)
    assert reps == {(-1,-1,0,0,0), (0,0,-1,-1,-1)}
    print("Folded grid counts and origin representations verified.")

def lines(n, p):
    # Integer multiples of disjoint p-lines of total weight at most ten.
    k = n//p
    for r in range(1, 10//p+1):
        for ids in combinations_with_replacement(range(k), r):
            nz = sorted(set(ids))
            for signs in product((-1, 1), repeat=len(nz)):
                a = dict(zip(nz, signs))
                yield tuple(a.get(i//p, 0)*ids.count(i//p) for i in range(n))

def ordinary():
    yield from lines(35, 5)
    for i in range(5):
        for a in (-1, 1):
            col = tuple(a*int(k%5 == i) for k in range(35))
            yield col
            for j in range(7):
                yield tuple(x-a*int(k//5 == j) for k, x in enumerate(col))

def joined(blocks):
    out = [()]
    for block in blocks:
        rows = list(block)
        size = len(rows[0])
        out = [u+v for u in out for v in [(0,)*size]+rows if norm(u)+norm(v) <= 10]
    return [v for v in out if norm(v)]

def exceptional(n, p, ell):
    # The nonzero common slice. Each marked line has its first slot marked.
    # Remaining slots come last. Only used for d = p*ell.
    k = ell//2
    assert n == p*k+p//2
    def extend(v, budget):
        if len(v) == p*k:
            w = v+(-1,)*(p//2)
            yield w
            yield tuple(-x for x in w)
        else:
            for a in range(-4, 5):
                row = (1+a,)+(a,)*(p-1)
                if norm(row) <= budget:
                    yield from extend(v+row, budget-norm(row))
    yield from extend((), 10-p//2)

def small_relations(q, n, s):
    # For odd q we discard charges other than 0, 2, -2 afterwards.
    if q%35 == 0:
        if q == 35 or (q == 70 and s == 0):
            return folded(1)
        if q == 70:
            return folded(-1)
        assert q == 140
        return joined([folded(1), folded(-1)]) if s else list(ordinary())
    for p in (3, 5, 7):
        if q%p == 0 and q != 6:
            L = list(lines(n, p))
            if q in (33, 39, 51, 57, 55) or (q in (110, 130) and s == 0):
                L.extend(exceptional(n, p, q//p//(1 if s is None else 2)))
            return L
    return []

def tests(n, singles):
    # One of each pair +/- b, and the sign of the second entry.
    for i in range(n):
        if singles:
            yield i, None, 0
        yield i, i, 1
        for j in range(i):
            for a in (-1, 1):
                yield i, j, a

def shifted(v, i, j, a):
    u = list(v)
    u[i] -= 1
    if j is not None:
        u[j] -= a
    return pattern(u)

def small(q, n, s):
    f = coefficients(n, s)
    odd = s is None
    L = small_relations(q, n, s)
    if odd:
        L = [v for v in L if abs(sum(v)) in (0, 2)]
    assert len(set(L)) == len(L)
    assert set(L) == {tuple(-x for x in v) for v in L}
    assert all(len(v) == n and 5 <= norm(v) <= 10 for v in L)
    M = f(()) + sum(f(pattern(v)) for v in L if not odd or not sum(v))
    D = -f((1, 1))
    if not odd:
        A = f((2,))+D
        assert A >= 0
        g = (isqrt(8*n)+1)//2
        M += Q(A*(g*g+2*n), 2*g)
    def H(i, j, a):
        base = f((1, 1)) if odd and a == -1 else 0
        if not odd:
            base = f((1,)) if not a else -D
        return base + sum(f(shifted(v, i, j, a)) for v in L
                          if not odd or sum(v) == 1+a)
    if odd and q%3 == 0 and n >= 7:
        D = -H(3, 0, -1)
    if q == 33:
        gain = -(H(1, 0, -1)+D)
        assert gain == 17072
        M += 15*gain
    cost = 0
    for i, j, a in tests(n, not odd):
        u = int(a == -1) if odd else (1 if a else s)
        err = H(i, j, a)+D*u
        if q == 33 and a == -1 and i//3 == j//3:
            err += gain
            assert err == 0
        cost += 2*abs(err)
    slack = (q-1)*D-M-cost
    assert D > 0 and M > 0 and slack > 0, (q, n, s, D, M, cost, slack)
    return len(L), D, M, cost, slack

def small_checks():
    groups = []
    for q in range(5, 64, 2):
        if q%15 and q%21:
            groups.append((q, q//2, None))
    for q in range(4, 153, 2):
        if q%6 == 0 and q > 6:
            continue
        for s in [0, 1]:
            n = q//4-(s if q%4 == 0 else 0)
            if 2 <= n < 38:
                groups.append((q, n, s))
    results = []
    for q, n, s in groups:
        row = small(q, n, s)
        if "--all" in sys.argv:
            print("q n s | relations D M cost slack |", q, n, s, "|", *row)
        results.append((Q(row[-1], row[2]), q, n, s, row))
    for s in (None, 0, 1):
        data = [x for x in results if x[3] == s]
        low = min(data)
        print("s =", s, "cases", len(data), "smallest slack/M at q =", low[1],
              "with (relations, D, M, cost, slack) =", *low[-1])

# Polynomial certificates on the three infinite ranges (two even flags).
def U10(n):
    return (Q(2*n, 5)+2)**2/2+2*n+100

@cache
def shape_losses(k):
    # Visit 0 and every signed b of weight one or two. For j fresh
    # indices we use a fixed set of j, then multiply by binom(n-k,j).
    terms = Counter()
    for j in range(3):
        r = (1,)*k+(0,)*j
        if not j:
            terms[0, pattern(r)] += 1
        for x, y, a in tests(k+j, True):
            if all(t in (x, y) for t in range(k, k+j)):
                for sign in (-1, 1):
                    v = list(r)
                    v[x] -= sign
                    if y is not None:
                        v[y] -= sign*a
                    if norm(v) <= 8:
                        terms[j, pattern(v)] += 1
    return terms

def even_tail(n, s):
    f = coefficients(n, s)
    D = -f((1, 1))
    A = f((2,))+D
    P = (4*n-1)*D-f(())-Q(A*(64+2*n), 16)
    losses = [2*n*(f((1,))+s*D)]
    for k, U in [(5, Q(2*n, 5)+2), (7, Q(2*n, 7)+2),
                 (8, 22), (9, 14), (10, U10(n))]:
        for (j, pat), count in shape_losses(k).items():
            losses.append(U*comb(n-k, j)*count*f(pat))
    return [D, A, P, *losses]

def odd_tail(m):
    f = coefficients(m)
    D = -f((1, 1))
    assert f((1,)*6) == -72*m-1728
    loss = 22*(16*(72*m+1728)+(16*m+1)*576)+U10(m)*25*576
    return [D, 1, 2*m*D-f(())-loss]

def three_tail(t):
    m = 3*t+1
    f = coefficients(m)
    def R(i, j):
        ans = 0
        for a in range(t):
            for b in range(t):
                if a == b:
                    continue
                v = [int(x//3 == a)-int(x//3 == b) for x in range(m)]
                ans += f(shifted(v, i, j, -1))
        return ans
    R0, X, Y, Z = [R(0, j) for j in (0, 1, 3, m-1)]
    D = -f((1, 1))-Y
    loss = 32*(10*(72*m+1728)+5*m*576)+12*t*15*576
    return [D, 1, 2*m*D-f(())-R0-loss, 6*t*(X-Y), 6*t*(Z-Y)]

def certify(name, start, fn):
    rows = [fn(x) for x in range(start, start+7)]
    coeffs = []
    for k in range(7):
        D, A, P, *losses = rows[0]
        if k >= 5:
            assert not any(rows[0])
        else:
            assert D >= 0 and A >= 0 and (k or (D and A))
            coeffs.append(P-sum(map(abs, losses)))
        rows = [[b-a for a, b in zip(u, v)] for u, v in zip(rows, rows[1:])]
    assert all(x > 0 for x in coeffs)
    print(name, "Newton lower coefficients", *coeffs)

if __name__ == "__main__":
    grid_checks()
    small_checks()
    for s in (0, 1):
        certify("Even, s="+str(s), 38, lambda n: even_tail(n, s))
    certify("Odd, 3 does not divide q", 32, odd_tail)
    certify("Odd, 3 divides q", 11, three_tail)
    print("All finite arithmetic checks passed.")
