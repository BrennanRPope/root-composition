#!/usr/bin/env python3
"""Checks for 0.4.4.5.1, pull by position: a number system whose new unit's square varies from grain to grain.

Numeric mirrors of lean-library/FusedAlgebra/Topics/Lean_0_4_4_5_1__PullByPosition.lean, plus what Lean does not
carry (many grains, rings of 12 to 40, the bridge). Exact fractions in every verdict except the marked spectra
(floats, numpy). Evidence, not proof.
"""
import random, itertools
from fractions import Fraction as F
import numpy as np

random.seed(20261208)
results = []
def check(name, ok):
    results.append(bool(ok))
    print(("PASS " if ok else "FAIL ") + name)

def rq(lo=-5, hi=5):
    d = random.randint(1, 3); return F(random.randint(lo * d, hi * d), d)
def is_sq(x):
    if x < 0: return False
    def isq(n):
        r = int(round(n ** 0.5)); return any(c >= 0 and c * c == n for c in (r - 1, r, r + 1))
    return isq(x.numerator) and isq(x.denominator)
def fsqrt(x): return F(int(round(x.numerator ** 0.5)), int(round(x.denominator ** 0.5)))
def roots(p, q):
    D = p * p + 4 * q
    if not is_sq(D): return []
    s = fsqrt(D); return sorted({(p + s) / 2, (p - s) / 2})
def umul(p, q, a, b): return (a[0]*b[0] + q*a[1]*b[1], a[0]*b[1] + a[1]*b[0] + p*a[1]*b[1])

# ---------- A. many grains, each with its own knob
def gmul(knobs, x, y): return [umul(p, q, a, b) for (p, q), a, b in zip(knobs, x, y)]
def rval(n): return [(rq(), rq()) for _ in range(n)]
print("A. Grains side by side, each with its own knob")
COMPLEX, DUAL, SPLIT = (F(0), F(-1)), (F(0), F(0)), (F(0), F(1))
ok = True; counts = []
for _ in range(60):
    knobs = [random.choice([COMPLEX, DUAL, SPLIT, (F(0), F(-2)), (F(1), F(-1))]) for _ in range(5)]
    chans = [(g, r) for g, (p, q) in enumerate(knobs) for r in roots(p, q)]
    counts.append(len(chans) == sum(len(roots(p, q)) for p, q in knobs))
    for g, r in chans:
        read = lambda x: x[g][0] + x[g][1] * r
        for _ in range(10):
            x, y = rval(5), rval(5)
            ok &= read(gmul(knobs, x, y)) == read(x) * read(y)
check("every grain's own channel is a reading of the whole (60 random 5-grain worlds, 10 pairs each)", ok)
ok = True
for _ in range(400):
    knobs = [COMPLEX, DUAL]
    c = [rq() for _ in range(4)]
    read = lambda x: c[0]*x[0][0] + c[1]*x[0][1] + c[2]*x[1][0] + c[3]*x[1][1]
    one = [(F(1), F(0)), (F(1), F(0))]
    good = read(one) == 1 and all(read(gmul(knobs, x, y)) == read(x) * read(y)
                                  for x, y in [(rval(2), rval(2)) for _ in range(6)])
    ok &= good == (c == [0, 0, 1, 0])
check("a complex grain beside a dual grain: of 400 random linear readings only (0, 0, 1, 0) works, the dual plain part",
      ok)
ok = True
for _ in range(300):
    knobs = [random.choice([COMPLEX, DUAL, (F(0), F(-3))]) for _ in range(6)]
    x = [((F(0), rq()) if k == DUAL else (F(0), F(0))) for k in knobs]
    ok &= all(v == (0, 0) for v in gmul(knobs, x, x))
    y = rval(6)
    zero = all(v == (0, 0) for v in gmul(knobs, y, y))
    ok &= zero == all((v == (0, 0)) if k != DUAL else (v[0] == 0) for k, v in zip(knobs, y))
check("ghosts (x x = 0) live exactly on the unpulled grains, as pure u there (300 random 6-grain worlds)", ok)

# ---------- B. the boundary
print("\nB. The boundary between neighbouring grains")
def transports(src, dst, D=(1, 2, 3)):
    """fraction r in grain dst with r^2 = p r + q (p, q the source knob), searched over a grid"""
    p, q = src; out = []
    for a in range(-6, 7):
        for b in range(-6, 7):
            for d in D:
                r = (F(a, d), F(b, d))
                if umul(dst[0], dst[1], r, r) == (q + p * r[0], p * r[1]): out.append(r)
    return sorted(set(out))
check(f"complex -> dual: {transports(COMPLEX, DUAL)} (none)", transports(COMPLEX, DUAL) == [])
check(f"dual -> complex: {transports(DUAL, COMPLEX)} (only by dropping the ghost)",
      transports(DUAL, COMPLEX) == [(0, 0)])
check(f"dual -> dual: a whole line, r = (0, b): {len(transports(DUAL, DUAL))} found on the grid",
      all(r[0] == 0 for r in transports(DUAL, DUAL)) and len(transports(DUAL, DUAL)) > 10)
pulls = [F(1), F(2), F(3), F(4), F(1, 4), F(9, 4), F(8), F(1, 2)]
ok = True; table = []
for w in pulls:
    for w2 in pulls:
        exists = bool(transports((F(0), -w), (F(0), -w2), D=range(1, 9)))
        ok &= exists == is_sq(w / w2)
        if exists: table.append((str(w), str(w2)))
check(f"between pulls w and w': a turn passes exactly when w/w' is a fraction square (64 pairs; e.g. 1 and 4, 2 and 8; "
      f"never 1 and 2)", ok and ("1", "2") not in table)
ok = True
for _ in range(200):
    w, e = random.choice([F(1), F(2), F(3), F(1, 2)]), random.choice([F(1), F(2), F(1, 3), F(-3, 2)])
    w2 = w / (e * e); r = (F(0), e)
    T = lambda x: (x[0] + x[1] * r[0], x[1] * r[1])
    x, y = (rq(), rq()), (rq(), rq())
    ok &= T(umul(F(0), -w, x, y)) == umul(F(0), -w2, T(x), T(y))
check("and when it passes, a + b u -> a + b r keeps products (200 random pairs)", ok)

# ---------- C. coupled grains: the tick's pull is a meeting
print("\nC. Coupled grains: the pull is a meeting with the neighbours")
def lap(n):  # ring of len(n) grains, edge i joins i and i+1 with strength n[i]
    N = len(n); M = [[F(0)] * N for _ in range(N)]
    for i in range(N):
        j = (i + 1) % N
        M[i][i] += n[i]; M[j][j] += n[i]; M[i][j] -= n[i]; M[j][i] -= n[i]
    return M
def rank(M):
    m = [r[:] for r in M]; R = len(m); C = len(m[0]); rk = 0
    for c in range(C):
        piv = next((i for i in range(rk, R) if m[i][c] != 0), None)
        if piv is None: continue
        m[rk], m[piv] = m[piv], m[rk]
        for i in range(R):
            if i != rk and m[i][c] != 0:
                f = m[i][c] / m[rk][c]; m[i] = [u - f * v for u, v in zip(m[i], m[rk])]
        rk += 1
    return rk
def clusters(n):
    N = len(n); cuts = sum(1 for v in n if v == 0)
    return 1 if cuts <= 1 else cuts
ok = True
for _ in range(200):
    N = random.randint(4, 14)
    n = [F(0) if random.random() < 0.3 else F(random.randint(1, 6), random.randint(1, 3)) for _ in range(N)]
    M = lap(n)
    ok &= all(sum(row) == 0 for row in M)                       # the common motion is always a ghost
    ok &= N - rank(M) == clusters(n)                            # one ghost per cluster
check("on rings of 4 to 14 grains with random meeting strengths (some cut): the common motion is always a ghost, and "
      "the ghosts are exactly one per cluster (200 rings, exact ranks)", ok)
x = [rq() for _ in range(6)]; c = rq(); w = F(1)
onsite = lambda v: [-w * t for t in v]
check("an on-site pull -w x moves the frame's own zero (shifting every grain by c changes the pull)",
      onsite([t + c for t in x]) != onsite(x) or c == 0)

def spectrum(n):
    return np.sort(np.linalg.eigvalsh(np.array([[float(v) for v in r] for r in lap(n)])))
def sort_modes(n, tol=1e-9):
    mu = spectrum(n)
    return (int(np.sum(np.abs(mu) < tol)), int(np.sum((mu > tol) & (mu < 4 - tol))), int(np.sum(mu > 4 + tol)))
N = 24
world = [F(1)] * 11 + [F(0)] * 13     # a pulled region (grains 0 to 11 joined), then 12 grains with no meetings
g, t, s = sort_modes(world)
check(f"a pulled region beside an unpulled one (24 grains): {g} ghosts (the region's common motion + 12 lone grains), "
      f"{t} turning modes, {s} split [floats]", (g, t, s) == (13, 11, 0))
world3 = [F(3)] * 11 + [F(0)] * 13
g3, t3, s3 = sort_modes(world3)
check(f"pull 3 instead of 1: {g3} ghosts, {t3} turning, {s3} split: too strong a meeting splits modes instead of "
      f"turning [floats]", g3 == 13 and s3 > 0)
mins = []
for eps in (F(1, 10), F(1, 100), F(1, 1000)):
    n = [F(1)] * 11 + [eps] * 13          # weak meetings across the unpulled side
    mu = spectrum(n)
    mins.append((float(eps), mu[1]))
ratios = [m / e for e, m in mins]
check(f"a weak meeting e across the unpulled side leaves one ghost and a near-ghost whose pull shrinks like e "
      f"(slowest mode / e = {[round(r, 4) for r in ratios]}) [floats]",
      all(abs(np.sort(spectrum([F(1)] * 11 + [F(1, 10)] * 13))[0]) < 1e-9 for _ in [0])
      and abs(ratios[1] - ratios[2]) < 0.01 * ratios[2])

print(f"\n{sum(results)} of {len(results)} pass")
