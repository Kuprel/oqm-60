#!/usr/bin/env python3
"""Second check of the finite relation lists in check.py via actual cyclotomic columns.

Build Phi_d from X^d-1 by exact monic division. Solve columns over Q and
enumerate all integer assignments to the free variables with l1 budget 10.
Compare the patterns to the array method. Recompute the coefficient of the
square by signed walks and the corrections on the actual frequency labels.
"""
from functools import cache
from fractions import Fraction as Q
from math import comb, isqrt
from collections import Counter
import check

def divmod_poly(f, g):
    assert g[-1] == 1
    rem = list(f)
    quot = [0]*(len(f)-len(g)+1)
    for i in reversed(range(len(quot))):
        a = quot[i] = rem[i+len(g)-1]
        for j, b in enumerate(g):
            rem[i+j] -= a*b
    return quot, rem[:len(g)-1]

@cache
def phi(d):
    v = [-1]+[0]*(d-1)+[1]
    for a in range(1, d):
        if d%a == 0:
            v, rem = divmod_poly(v, phi(a))
            assert not any(rem)
    return v

def columns(q, s):
    # 2cos(2pi*i/q) or 2cos(pi*i/q) in the original representative order.
    d = q if s is None else 2*q
    for i in range(1, (q+1)//2):
        if s is None or int(i%2 == (q//2)%2) == s:
            f = [0]*d
            f[i] = f[-i] = 1
            yield divmod_poly(f, phi(d))[1]

def solve(cols):
    # Each dependent variable becomes a linear form in the free ones.
    n = len(cols)
    A = [list(map(Q, u)) for u in zip(*cols) if any(u)]
    pivots, free = [], []
    for i in range(n):
        k = len(pivots)
        j = next((j for j in range(k, len(A)) if A[j][i]), None)
        if j is None:
            free.append(i)
            continue
        pivots.append(i)
        A[k], A[j] = A[j], A[k]
        A[k] = [x/A[k][i] for x in A[k]]
        for j, row in enumerate(A):
            if k != j and row[i]:
                A[j] = [x-row[i]*y for x, y in zip(row, A[k])]
    rows = []
    for j, index in enumerate(pivots):
        terms = [(i, -A[j][i]) for i in free if A[j][i]]
        rows.append((index, terms))
    return free, rows

def enumerate_short(cols):
    n = len(cols)
    free, rows = solve(cols)
    # Choose the free slot resolving the most remaining pivot rows first.
    order, after = [], []
    while free:
        def gain(i):
            return sum(all(j == i or j in order for j, _ in terms)
                       for _, terms in rows)
        i = max(free, key=gain)
        free.remove(i)
        order.append(i)
        ready = [(j, u) for j, u in rows if all(k in order for k, _ in u)]
        rows = [row for row in rows if row not in ready]
        after.append(ready)
    x = [0]*n
    def visit(level, remaining):
        if level == len(order):
            if remaining != 10:
                yield tuple(x)
            return
        i = order[level]
        for val in range(-remaining, remaining+1):
            x[i] = val
            budget = remaining-abs(val)
            for j, terms in after[level]:
                out = sum(x[k]*a for k, a in terms)
                if out and out.denominator != 1:
                    break
                x[j] = int(out)
                budget -= abs(x[j])
                if budget < 0:
                    break
            else:
                yield from visit(level+1, budget)
    yield from visit(0, 10)

def signature(q, n, s, L):
    # Opposite directions have equal coefficients. Count both, retaining signs.
    f = check.coefficients(n, s)
    odd = s is None
    raw_mass = sum(f(check.pattern(v)) for v in L if not odd or not sum(v))
    counts = Counter()
    for i, j, a in check.tests(n, not odd):
        h = sum(f(check.shifted(v, i, j, a)) for v in L if not odd or sum(v) == 1+a)
        tag = a if odd else (0 if j is None else 2 if i == j else 1)
        counts[tag, h] += 2
    return raw_mass, counts

def walk_coefficients(n, s):
    """Count words by deleting one step. A zero step has multiplicity s.
    For the odd seed only balanced words are wanted, in one fixed sign order.
    """
    @cache
    def ways(k, v):
        if k < sum(v):
            return 0
        if k == 0:
            return 1
        total = (s or 0)*ways(k-1, v)
        if len(v) < n:
            total += 2*(n-len(v))*ways(k-1, (1,)+v)
        for i, x in enumerate(v):
            rest = v[:i] + v[i+1:]
            total += ways(k-1, tuple(sorted(rest+(x+1,))))
            total += ways(k-1, tuple(sorted(rest+(x-1,))) if x > 1 else rest)
        return total

    @cache
    def coeff(v):
        if sum(v) > 8 or (s is None and sum(v)%2):
            return 0
        root = (16*n*n, -9*n, 1) if s is None else (160*n*n, -28*n, 1)
        ans = 0
        for i, a in enumerate(root):
            for j, b in enumerate(root):
                k = 2*(i+j)
                count = ways(k, v)
                if s is None:
                    count, rem = divmod(count, comb(k, k//2))
                    assert rem == 0
                ans += a*b*count
        return ans
    return coeff

def packed_columns(cols):
    # This map is injective on all signed sums of up to ten columns.
    # The difference of two sums has digit magnitudes strictly below base.
    base = 20*max(abs(a) for col in cols for a in col)+3
    return [sum(a*base**i for i, a in enumerate(col)) for col in cols]

def verify_raw(q, s, cols, relations):
    n = len(cols)
    x = packed_columns(cols)
    odd = s is None
    f = walk_coefficients(n, s)
    zero = (0,)*n
    rows = [zero] + relations
    assert all(sum(v[i]*x[i] for i in range(n)) == 0 for v in rows)
    assert all(sum(map(abs,v)) >= 5 for v in relations)
    by_charge = {}
    for r in rows:
        by_charge.setdefault(sum(r) if odd else 0, []).append(r)

    def seed(v):
        return sum(f(tuple(sorted(abs(a-b) for a, b in zip(r,v) if a != b)))
                   for r in by_charge.get(sum(v) if odd else 0, ()))

    def vector(i, j, sign):
        v = [0]*n
        v[i] += 1
        if j is not None:
            v[j] += sign
        return tuple(v)

    D = -f((1,1))
    if odd and q%3 == 0 and n >= 7:
        # The first and second physical frequencies lie on different triples.
        D = -seed(vector(1, 0, -1))
    adjust = Counter()
    if odd and q == 33:
        for i in range(1, 6):
            tri = [x[i-1], x[10-i], x[10+i]]
            assert sum(tri) == 0
            for a in tri:
                for b in tri:
                    adjust[a-b] += 17072
    if not odd:
        g = (isqrt(8*n)+1)//2
        A = f((2,))+D
        assert g > 0 and A >= 0
        monomials = [(0,g)] + [(2*z*sign,-1) for z in x for sign in (1,-1)]
        for a, u in monomials:
            for b, v in monomials:
                adjust[a+b] += u*v
        adjust = Counter({a: Q(A*c, 2*g) for a,c in adjust.items()})

    mass = seed(zero) + adjust[0]
    seen = {0}
    cost = 0
    for i in range(n):
        choices = [(i,1)] + [(j,sign) for j in range(i) for sign in (1,-1)]
        if not odd:
            choices.append((None,0))
        for j, sign in choices:
            freq = x[i]+(sign*x[j] if j is not None else 0)
            assert freq not in seen and -freq not in seen
            seen.update((freq,-freq))
            target = int(sign == -1) if odd else (s if j is None else 1)
            H = seed(vector(i,j,sign)) + adjust[freq]
            cost += 2*abs(H+D*target)
    assert len(seen) == 1+2*n*(n+int(not odd))
    slack = (q-1)*D - mass - cost
    assert D > 0 and mass > 0 and slack > 0
    assert (len(relations), D, mass, cost, slack) == check.small(q,n,s), (q,n,s)

def run(q, s):
    cols = list(columns(q, s))
    n = len(cols)
    if n < 2 or (s is not None and n >= 38):
        return 0
    found = list(enumerate_short(cols))
    model = check.small_relations(q, n, s)
    def trim(rows):
        return [v for v in rows if s is not None or abs(sum(v)) in (0, 2)]
    found, model = trim(found), trim(model)
    def histogram(rows):
        return Counter((check.pattern(v), sum(v) if s is None else 0) for v in rows)
    assert histogram(found) == histogram(model), (q, s, len(found), len(model))
    if found:
        assert signature(q, n, s, found) == signature(q, n, s, model), (q, s)
    verify_raw(q, s, cols, found)
    return 1

if __name__ == "__main__":
    count = sum(run(q, None) for q in range(5, 64, 2) if q%15 and q%21)
    count += sum(run(q, s) for q in range(4, 153, 2) if q%6 or q == 6 for s in (0, 1))
    assert count == 122
    print("Direct cyclotomic elimination and signed walks agree on all 122 finite groups.")
