"""Checks for 4.1.7.5 (the zigzags near the straight path decide the total). Exact fractions, but for Z6, which is marked.
Run: python3 checks.py (writes checks_output.txt's lines and results.json)."""
import itertools, json, pathlib, random
from fractions import Fraction as F
from math import comb

HERE = pathlib.Path(__file__).parent; out, ok = {}, True
C, S = F(4, 5), F(3, 5)                                    # going on, and a turn at a right angle to it


def check(name, holds, says):
    global ok; ok &= bool(holds); out[name] = bool(holds); print(f"{'PASS' if holds else 'FAIL'}  {name}: {says}")


# An arrow is (re, im). A crowd is (what goes right, what goes left), each a list of arrows by place.
add = lambda a, b: (a[0] + b[0], a[1] + b[1]); sub = lambda a, b: (a[0] - b[0], a[1] - b[1])
real = lambda x, a: (x * a[0], x * a[1]); side = lambda x, a: (-x * a[1], x * a[0]); sq = lambda a: a[0] ** 2 + a[1] ** 2
square = lambda crowd: sum(map(sq, crowd[0])) + sum(map(sq, crowd[1]))


def step(crowd, c=C, s=S):
    R, L = crowd; return [(0, 0)] + [add(real(c, r), side(s, l)) for r, l in zip(R, L)], [add(real(c, l), side(s, r)) for r, l in zip(R, L)] + [(0, 0)]


def hill(half, right=(1, 0), left=(1, 0)):
    h = [j * (2 * half - j) for j in range(2 * half + 1)]; return [real(x, right) for x in h], [real(x, left) for x in h]


astray = lambda middle, n, j: 2 * (j - middle) - n
weigh = lambda crowd, middle, n: tuple([real(astray(middle, n, j), a) for j, a in enumerate(way)] for way in crowd)
uneven = lambda crowd: tuple([sub(b, a) for a, b in zip([(0, 0)] + way, way + [(0, 0)])] for way in crowd)
keep = lambda crowd, middle, n, near: tuple([a if abs(astray(middle, n, j)) <= near else (0, 0) for j, a in enumerate(way)] for way in crowd)


def steady(crowd, c, s, middle, n):
    R, L = crowd; X = weigh(crowd, middle, n)
    return [add(real(2 * s, x), add(real(-s, r), side(c, l))) for x, r, l in zip(X[0], R, L)], [add(real(2 * s, x), add(real(s, l), side(-c, r))) for x, r, l in zip(X[1], R, L)]


random.seed(3); holds = True
for c, s in ((C, S), (F(5, 13), F(12, 13)), (F(1), F(0)), (F(0), F(1))):
    crowd = tuple([(F(random.randint(-9, 9)), F(random.randint(-9, 9))) for _ in range(6)] for _ in range(2)); after = step(crowd, c, s)
    U = uneven(crowd); there = tuple([add(real(c, a), side(s, b)) for a, b in zip(U[g], U[1 - g])] for g in (0, 1))
    want = step(steady(crowd, c, s, 2, 4), c, s); got = steady(after, c, s, 2, 5)
    holds &= all(got[g][j] == add(want[g][j], side(c, there[1 - g][j])) for g in (0, 1) for j in range(7)) and square(after) == square(crowd) and square(uneven(after)) == square(uneven(crowd))
check("Z1", holds, "a step moves a crowd astray only by its unevenness, and keeps its square and its unevenness (four pairs of weights)")

half = 6; start = crowd = hill(half, (2, 1), (0, -3)); whole = square(start); worst = 0; holds = True
for n in range(1, 61):
    crowd = step(crowd); lhs = (2 * S) ** 2 * square(weigh(crowd, half, n)); bound = 2 * S * 2 * half + 2 + n * C * F(2, half)
    holds &= lhs <= bound ** 2 * whole; worst = max(worst, float(lhs / (bound ** 2 * whole)) ** .5)
check("Z2", holds, f"60 steps: the crowd is astray by no more than the bound, and at most {worst:.0%} of it")

half, stretch, stops = 2, 2, 3; start = hill(half, (1, 2), (3, 0)); kept = start; everyone = start; steps = stretch * stops; holds = True; many = strays = 0
for n in range(1, steps + 1):
    everyone, kept = step(everyone), step(kept)
    if n % stretch == 0: kept = keep(kept, half, n, stretch)
total = {(g, j): (0, 0) for g in (0, 1) for j in range(2 * half + 1 + steps)}; light = True
for place in range(2 * half + 1):
    for ways in itertools.product((0, 1), repeat=steps + 1):                 # 0 is to the right, 1 to the left; the first is how it starts
        a, at, near, seen = start[ways[0]][place], place, True, []
        for n, (before, now) in enumerate(zip(ways, ways[1:]), 1):
            a = real(C, a) if before == now else side(S, a); at += now == 0; seen.append(astray(half, n, at))
            if n % stretch == 0: near &= abs(seen[-1]) <= stretch
        many += 1; strays += not near
        if near: total[ways[-1], at] = add(total[ways[-1], at], a); light &= all(abs(x) <= 2 * stretch for x in seen)
holds = all(total[g, j] == kept[g][j] for g, j in total)
check("Z3", holds and light, f"{many} zigzags one by one: those near at every stop make up the kept crowd, and none of them is ever further astray than twice a stretch ({strays} stray)")
check("Z4", all(4 * a * (n - a) == n * n - astray(0, n, a) ** 2 for n in range(30) for a in range(n + 1)), "four times the two light readings are the steps squared less the square of how far astray")

shares = []; holds = True
for half, stops in ((8, 4), (16, 4), (8, 1)):                                   # with one stop the bound is under the whole
    stretch = half * half // stops; crowd = kept = tuple([(x * 1, 0) for x, _ in way] for way in hill(half)); whole = square(crowd)
    for n in range(1, half * half + 1):                                       # whole numbers: each step times five
        crowd, kept = step(crowd, 4, 3), step(kept, 4, 3)
        if n % stretch == 0: kept = keep(kept, half, n, stretch)
    rest = F(square(tuple([sub(a, b) for a, b in zip(x, y)] for x, y in zip(crowd, kept))), whole * 25 ** (half * half))
    holds &= (S * half) ** 2 * rest <= (4 * stops * stops) ** 2 and square(crowd) == whole * 25 ** (half * half); shares.append(float(rest) ** .5)
one_stop = shares.pop()
check("Z5", holds, f"four stops: the strays together come to {shares[0]:.1%} of the whole after 64 steps and {shares[1]:.1%} after 256, and with one stop to {one_stop:.1%} after 64, where the bound is {4 / (S * 8):.0%}; the whole is kept")

import numpy as np                                                            # from here on in floating point


def flow(half, stops=4, turn=.6j):
    stretch = half * half // stops; j = np.arange(2 * half + 1); h = (j * (2 * half - j)).astype(float); h /= np.sqrt(2 * (h ** 2).sum()); R, L = h + 0j, h + 0j; kR, kL = R, L

    def go(R, L): a = np.zeros(len(R) + 1, complex); b = a.copy(); a[1:] = .8 * R + turn * L; b[:-1] = .8 * L + turn * R; return a, b
    for n in range(1, half * half + 1):
        R, L = go(R, L); kR, kL = go(kR, kL)
        if n % stretch == 0: q = abs(2 * np.arange(len(R)) - n - 2 * half) <= stretch; kR, kL = kR * q, kL * q
    return R, L, kR, kL


for half in (32, 64):
    R, L, kR, kL = flow(half); shares.append(float(np.sqrt((abs(R - kR) ** 2 + abs(L - kL) ** 2).sum())))
R, L, kR, kL = flow(16); A, B, kA, kB = flow(16, turn=.6); m = len(R) // 2; one = abs(R[m]); long, short = abs(A[m] - kA[m]) / one, abs(R[m] - kR[m]) / one
check("Z6", all(a > 2.5 * b for a, b in zip(shares, shares[1:])) and long > 1e27 and short < .01, f"in floating point: the share falls on, to {shares[2]:.1%} after 1,024 steps and {shares[3]:.1%} after 4,096. At the middle place after 256 steps the strays' arrows, end to end, are {long:.0e} times as long as the total there, and they add up to {short:.1%} of it")

n, w = 20, -(S / C) ** 2; groups = [comb(n, k) ** 2 * w ** k for k in range(n + 1)]; total = sum(groups); big = max(range(n + 1), key=lambda k: abs(groups[k])); middle = [k for k in range(n + 1) if abs(k - big) <= 4]
check("Z7", abs(sum(groups[k] for k in middle)) > 100 * abs(total), f"the way that fails: 40 steps to the place straight on, grouped by turns back. The largest group ({big} turns back) is {float(abs(groups[big] / total)):,.0f} times the total, and the {len(middle)} groups about it add up to {float(abs(sum(groups[k] for k in middle) / total)):,.0f} times the total")

(HERE / "results.json").write_text(json.dumps(dict(checks=out, shares=[round(x, 5) for x in shares], strays_end_to_end=float(f"{long:.1e}"), strays_added=round(float(short), 5)), indent=1) + "\n")
print("all pass" if ok else "SOME FAIL"); raise SystemExit(not ok)
