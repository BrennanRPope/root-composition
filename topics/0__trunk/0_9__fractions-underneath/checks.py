"""0.9 Fractions underneath: checks for the page's claims (see README.md).

Every number here is a Python Fraction (exact) unless it is the smooth value being approached.

1. Turns with fraction parts: t -> ((1 - t²)/(1 + t²), 2t/(1 + t²)) has c² + s² = 1, and products of such turns
   stay on the circle with fraction parts.
2. Boosts with fraction parts: t -> ((1 + t²)/(1 - t²), 2t/(1 - t²)) has g² - h² = 1, keeps t² - x², and two
   boosts compose to the boost at half-speed (s + t)/(1 + st), the operation at its wall.
3. The limit: exact fraction speeds sp(k/N) come within 2/N of every speed in [0, 1) (checked on a fine grid).
4. Only limits: half light speed, the eighth turn and Tsirelson's 2√2 are approached by exact fractions with
   shrinking gaps, but never hit (no fraction squares to 2 or 3, checked on all fractions up to a size).
5. e as a limit: n steps of the operation at dial 1/n from 0 to 1, (1 + 1/n)^n, are exact fractions whose gap
   to e shrinks like e/(2n); no fraction is e.
6. A finite grid is not fractions: on the integers mod p only finitely many boosts exist, so speeds have a smallest
   gap; on fractions they don't (bounding result kept).
7. What quantum keeps: an exact 50/50 split exists with fraction complex parts, (1 + i)/2, and the matrix
   ½[[1 + i, 1 − i], [1 − i, 1 + i]] is exactly unitary; the textbook Hadamard 1/√2 is not needed.
8. Tsirelson from fraction settings: with settings a fraction turn apart, the CHSH value 6c − 4c³ is a fraction below
   2√2 and closes on it, never reaching it.
9. e trapped (Lean `e_trapped`): low n = (1 + 1/n)^n rises, up n = (1 + 1/n)^(n+1) falls, low n ≤ up n, and
   up n − low n ≤ 4/n, all as exact fractions for n = 1 to 200; e sits in every interval.
10. Fourier on fractions: the period-4 discrete transform ½[i^(jk)] is exactly unitary with Gaussian fraction parts;
   C109's convolution rule holds exactly with a fraction wave φ(m) = m²; and no fraction turn has cosine ±1/2
   (third or sixth turn, checked for denominators below 200), so periods 3 and 6 are only limits.
"""
from fractions import Fraction as F
import math
import random

ok = True


def check(name, cond):
    global ok
    print(("PASS " if cond else "FAIL ") + name)
    ok = ok and cond


random.seed(9)
rand = [F(random.randint(-50, 50), random.randint(1, 50)) for _ in range(200)]


def turn(t):
    return ((1 - t * t) / (1 + t * t), 2 * t / (1 + t * t))


def tmul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def boost(t):
    return ((1 + t * t) / (1 - t * t), 2 * t / (1 - t * t))


def bmul(x, y):
    return (x[0] * y[0] + x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def sp(t):
    return 2 * t / (1 + t * t)


# 1. turns
ts = [turn(t) for t in rand]
check("1a every fraction t gives a turn c² + s² = 1 exactly", all(c * c + s * s == 1 for c, s in ts))
prods = [tmul(ts[i], ts[i + 1]) for i in range(len(ts) - 1)]
check("1b products of fraction turns stay exact turns", all(c * c + s * s == 1 for c, s in prods))

# 2. boosts
rb = [t for t in rand if t * t != 1]
bs = [boost(t) for t in rb]
check("2a every fraction half-speed gives a boost g² - h² = 1 exactly", all(g * g - h * h == 1 for g, h in bs))
ev = [(F(random.randint(-9, 9), 7), F(random.randint(-9, 9), 5)) for _ in range(len(bs))]
check("2b boosts keep t² - x² exactly",
      all((g * t + h * x) ** 2 - (h * t + g * x) ** 2 == t * t - x * x for (g, h), (t, x) in zip(bs, ev)))
good = 0
pairs = 0
for i in range(len(rb) - 1):
    s, t = rb[i], rb[i + 1]
    if 1 + s * t == 0:
        continue
    u = (s + t) / (1 + s * t)
    if u * u == 1:
        continue
    pairs += 1
    good += bmul(boost(s), boost(t)) == boost(u)
check(f"2c half-speeds compose by velocity addition (s + t)/(1 + st), {good}/{pairs} pairs exact", good == pairs)
check("2d the speed of half-speed t is 2t/(1 + t²)",
      all(boost(t)[1] / boost(t)[0] == sp(t) for t in rb))

# 3. density
for N in (10, 100, 1000):
    speeds = sorted(sp(F(k, N)) for k in range(N + 1))
    worst = max(b - a for a, b in zip(speeds, speeds[1:]))
    check(f"3 N = {N}: exact speeds sp(k/N) leave no gap wider than 2/N (widest {float(worst):.5f})",
          worst <= F(2, N))

# 4. only limits
def best_t(target, N):
    return min((F(k, N) for k in range(N)), key=lambda t: abs(float(sp(t)) - target))


gaps_half = [abs(float(sp(best_t(0.5, N))) - 0.5) for N in (10, 100, 1000)]
check(f"4a half light speed approached: gaps {['%.1e' % g for g in gaps_half]} shrink, never 0",
      gaps_half[0] > gaps_half[1] > gaps_half[2] > 0)
# eighth turn: cos = sin needs t = √2 - 1; Pell-style convergents of √2 give fraction turns closing in
conv = []
p, q = 1, 1
for _ in range(8):
    p, q = p + 2 * q, p + q  # p/q -> √2
    t = F(p, q) - 1
    c, s = turn(t)
    conv.append(abs(float(c - s)))
check(f"4b eighth turn approached: |cos - sin| falls to {conv[-1]:.1e}, never 0",
      all(a > b > 0 for a, b in zip(conv, conv[1:])))
# 2√2 = √8: convergents of √8
sq8 = []
p, q = 3, 1
for _ in range(8):
    p, q = 3 * p + 8 * q, p + 3 * q  # p² - 8q² = 1 preserved
    sq8.append(abs(float(F(p, q)) - 2 * math.sqrt(2)))
check(f"4c Tsirelson's 2√2 approached by fractions to {sq8[-1]:.1e}, never hit",
      all(a > b > 0 for a, b in zip(sq8, sq8[1:])))
hits = [F(a, b) for b in range(1, 200) for a in range(0, 3 * b) if F(a, b) ** 2 in (2, 3, 8)]
check("4d no fraction a/b (b < 200) squares to 2, 3 or 8", not hits)

# 5. e
eg = []
for n in (10, 100, 1000):
    v = (1 + F(1, n)) ** n  # n steps of the operation at dial 1/n, a ∘ b = a + b + ab/n, each step 1, from 0
    acc = F(0)
    for _ in range(n):
        acc = acc + 1 + acc * 1 / n
    assert 1 + acc / n == v  # the weight 1 + k·a on dial k = 1/n
    eg.append((n, math.e - float(v)))
check("5 n steps of the operation at dial 1/n give the weight (1 + 1/n)^n exactly, closing on e like e/(2n): "
      + ", ".join(f"n={n} gap {g:.2e} (e/2n {math.e / (2 * n):.2e})" for n, g in eg),
      all(0.5 < g / (math.e / (2 * n)) < 1.0 for n, g in eg))

# 6. a finite grid has finitely many boosts
p = 13
gp = [(g, h) for g in range(p) for h in range(p) if (g * g - h * h) % p == 1]
check(f"6 mod {p} there are exactly {len(gp)} boosts (finitely many, p - 1 = {p - 1}), fractions have infinitely many",
      len(gp) == p - 1)

# 7. exact 50/50 split with Gaussian fractions
a = (F(1, 2), F(1, 2))  # (1 + i)/2 as (re, im)
check("7a |(1 + i)/2|² = 1/2 exactly", a[0] ** 2 + a[1] ** 2 == F(1, 2))


def cm(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def cc(x):
    return (x[0], -x[1])


U = [[(F(1, 2), F(1, 2)), (F(1, 2), F(-1, 2))], [(F(1, 2), F(-1, 2)), (F(1, 2), F(1, 2))]]
UU = [[tuple(sum(cm(cc(U[k][i]), U[k][j])[r] for k in range(2)) for r in range(2)) for j in range(2)] for i in range(2)]
check("7b ½[[1+i, 1−i], [1−i, 1+i]] is exactly unitary and splits each state 50/50",
      UU == [[(1, 0), (0, 0)], [(0, 0), (1, 0)]] and all(x[0] ** 2 + x[1] ** 2 == F(1, 2) for row in U for x in row))

# 8. Tsirelson from fraction settings
vals = []
for N in (10, 100, 1000):
    best = max((6 * turn(F(k, N))[0] - 4 * turn(F(k, N))[0] ** 3 for k in range(N + 1)))
    vals.append(best)
check("8 fraction settings give CHSH values below 2√2, closing in: "
      + ", ".join(f"{float(2 * math.sqrt(2) - float(v)):.1e}" for v in vals),
      all(v * v < 8 for v in vals) and vals[0] <= vals[1] <= vals[2])

# 9. e trapped between fraction sequences (Lean e_trapped)
lo = [None] + [(1 + F(1, n)) ** n for n in range(1, 201)]
hi = [None] + [(1 + F(1, n)) ** (n + 1) for n in range(1, 201)]
check("9 for n = 1..200, low n = (1 + 1/n)^n rises, up n = (1 + 1/n)^(n+1) falls, low ≤ e ≤ up, gap ≤ 4/n "
      f"(gap at 200: {float(hi[200] - lo[200]):.2e}, bound {4 / 200:.2e})",
      all(lo[n] <= lo[n + 1] and hi[n + 1] <= hi[n] for n in range(1, 200))
      and all(lo[n] <= hi[n] and hi[n] - lo[n] <= F(4, n) and float(lo[n]) <= math.e <= float(hi[n])
              for n in range(1, 201)))

# 10. Fourier on fractions
I4 = [(F(1), F(0)), (F(0), F(1)), (F(-1), F(0)), (F(0), F(-1))]  # i^0..i^3
D = [[(I4[(j * k) % 4][0] / 2, I4[(j * k) % 4][1] / 2) for k in range(4)] for j in range(4)]
DD = [[tuple(sum(cm(cc(D[m][i]), D[m][j])[r] for m in range(4)) for r in range(2)) for j in range(4)] for i in range(4)]
check("10a the period-4 discrete Fourier transform ½[i^(jk)] is exactly unitary with Gaussian fraction parts",
      DD == [[(1, 0) if i == j else (0, 0) for j in range(4)] for i in range(4)])

kd = F(1, 3)


def op(a, b):
    return a + b + kd * a * b


def chi(a):  # wave φ(1 + k·a) with the multiplicative fraction φ(m) = m²
    return (1 + kd * a) ** 2


def transform(f):
    return sum(w * chi(a) for a, w in f)


def conv(f, g):
    return [(op(a, b), v * w) for a, v in f for b, w in g]


fs = [(F(1, 2), F(3)), (F(-2, 5), F(-1, 7)), (F(4), F(2, 3))]
gs = [(F(-1, 4), F(5)), (F(7, 3), F(1, 2))]
check("10b C109 on fractions: transform(f ∗ g) = transform(f)·transform(g) exactly at dial 1/3 with φ(m) = m²",
      transform(conv(fs, gs)) == transform(fs) * transform(gs))
third = [(a, b) for b in range(1, 200) for a in range(-b, b + 1)
         if (F(a, b) ** 2 == F(3, 4))]  # s with s² = 1 − (1/2)² = 3/4
check("10c no fraction s (denominator < 200) has s² = 3/4, so no fraction turn has cosine ±1/2 (third, sixth turns)",
      not third)

print("ALL PASS" if ok else "SOME FAIL")
