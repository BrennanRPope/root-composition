#!/usr/bin/env python3
"""Checks for 7.2.12, Chebyshev's real zeros seen from the circle.

Exact where it can be (fractions and whole-number coefficients); numpy only for the root finding.
Evidence beside the Lean file, not a proof. Run with: python3 tools/run_checks.py <this file>
"""
import cmath, math
from fractions import Fraction as F
import numpy as np

results = []
def check(name, ok):
    results.append(bool(ok)); print(("PASS " if ok else "FAIL ") + name)

def T(n):
    """Chebyshev T_n as whole-number coefficients, lowest power first."""
    a, b = [1], [0, 1]
    if n == 0: return a
    for _ in range(n - 1):
        c = [0] + [2 * x for x in b]
        for i, x in enumerate(a): c[i] -= x
        a, b = b, c
    return b

def ev(p, x):
    s = 0
    for c in reversed(p): s = s * x + c
    return s

def comp(p, q):
    """p(q(x)) as coefficients."""
    out = [0]
    for c in reversed(p):
        prod = [0] * (len(out) + len(q) - 1)
        for i, a in enumerate(out):
            for j, b in enumerate(q): prod[i + j] += a * b
        prod[0] += c
        out = prod
    while len(out) > 1 and out[-1] == 0: out.pop()
    return out

# 1. the operation: composing a with itself n times at k = 1 is (1 + a)^n - 1, exactly
def circ(k, a, b): return a + b + k * a * b
ok = True
for a in [F(1, 3), F(-2, 5), F(7, 2)]:
    x = F(0)
    for n in range(1, 9):
        x = circ(1, x, a)
        ok &= (1 + x == (1 + a) ** n)
check("composing a with itself n times has slope (1 + a)^n (fractions, n <= 8)", ok)

# 2. the side view: T_n((z + 1/z)/2) = (z^n + z^-n)/2, exactly in fractions
ok = True
for z in [F(2), F(3, 7), F(-5, 2), F(11, 4)]:
    for n in range(0, 13):
        ok &= ev(T(n), (z + 1 / z) / 2) == (z ** n + z ** -n) / 2
check("T_n((z + 1/z)/2) = (z^n + 1/z^n)/2 exactly, n <= 12, four fractions z", ok)

# 3. composition: T_m(T_n) = T_mn, whole-number coefficients
check("T_m(T_n(x)) = T_mn(x) as polynomials, 1 <= m, n <= 7",
      all(comp(T(m), T(n)) == T(m * n) for m in range(1, 8) for n in range(1, 8)))

# 4. zeros: every root is real, inside (-1, 1), at cos((2j+1)pi/(2n))
worst_im, worst_pos, ok_inside, ok_place = 0.0, 0.0, True, True
for n in range(1, 25):
    r = np.roots(list(reversed([float(c) for c in T(n)])))
    worst_im = max(worst_im, float(np.max(np.abs(r.imag))))
    ok_inside &= bool(np.all(np.abs(r.real) < 1))
    want = sorted(math.cos((2 * j + 1) * math.pi / (2 * n)) for j in range(n))
    worst_pos = max(worst_pos, max(abs(a - b) for a, b in zip(sorted(r.real), want)))
print(f"   largest imaginary part of a root, n <= 24: {worst_im:.1e}; largest miss from cos((2j+1)pi/2n): {worst_pos:.1e}")
check("every root of T_n is real (imaginary part below 1e-8), n <= 24", worst_im < 1e-8)
check("every root of T_n is strictly inside (-1, 1), n <= 24", ok_inside)
check("the roots are cos((2j+1)pi/(2n)), j < n (to 1e-8), n <= 24", worst_pos < 1e-8)

# 5. the circle picture: the 2n points with z^(2n) = -1 have length 1, and their shadows are the roots
ok = True
for n in range(1, 13):
    zs = [cmath.exp(1j * math.pi * (2 * j + 1) / (2 * n)) for j in range(2 * n)]
    ok &= all(abs(abs(z) - 1) < 1e-12 and abs(z ** (2 * n) + 1) < 1e-9 for z in zs)
    shadows = sorted({round(((z + 1 / z) / 2).real, 12) for z in zs})
    ok &= len(shadows) == n and all(abs(ev(T(n), s)) < 1e-9 for s in shadows)
check("the 2n points with z^(2n) = -1 are on the circle and pair into the n roots, n <= 12", ok)

# 6. levels: T_n(x) = c, all n solutions real for |c| <= 1; for |c| > 1 at most two are real (a bound, kept)
ok_in, ok_out = True, True
for n in range(2, 13):
    for c in np.linspace(-1, 1, 21):
        p = [float(x) for x in T(n)]; p[0] -= c
        r = np.roots(list(reversed(p)))
        ok_in &= bool(np.all(np.abs(r.imag) < 1e-6) and np.all(np.abs(r.real) <= 1 + 1e-9))
    for c in [1.05, 1.5, 3.0, -1.05, -1.5, -3.0]:
        p = [float(x) for x in T(n)]; p[0] -= c
        r = np.roots(list(reversed(p)))
        ok_out &= int(np.sum(np.abs(r.imag) < 1e-9)) <= 2
check("T_n(x) = c has only real solutions, all in [-1, 1], for 21 levels c in [-1, 1], 2 <= n <= 12", ok_in)
check("for |c| > 1 at most two solutions are real, 2 <= n <= 12 (the picture's other side)", ok_out)

print(f"\n{sum(results)} of {len(results)} pass")
