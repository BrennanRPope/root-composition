"""3.3.3.4.28: does the clock net's sine come out as an average of whole-mark steps? Marks and shares are exact; arrows on the dial are floats (1e-9)."""
import json, os
from fractions import Fraction as F
import numpy as np
here = os.path.dirname(os.path.abspath(__file__)); results, data = {}, {}
N = 360; rng = np.random.default_rng(1)
arrow = lambda marks: np.exp(2j * np.pi * np.asarray(marks) / N)
near = lambda a, b: bool(np.allclose(a, b, atol=1e-9))


def check(name, ok, words):
    results[name] = bool(ok); __name__ == "__main__" and print(("PASS  " if ok else "FAIL  ") + name + ": " + words)


gaps = np.arange(-179, 180); share = F(1, 4); s = float(share); sine = np.sin(2 * np.pi * gaps / N)

# W1: the average of the marks is a straight line in the gap
marks = [share * 1 * int(g) + (1 - share) * 0 * int(g) for g in gaps]
check("W1 marks averaged give a straight line", all(m == share * int(g) for m, g in zip(marks, gaps)) and not near(np.array(marks, float), s * sine * N / (2 * np.pi)), "one history in four pulls by the whole gap: the average mark moves by a quarter of the gap, at every gap, and not by its sine")

# W2: many dials that all pull by the same whole number
spread_here, spread_there = rng.integers(-40, 41, 300), rng.integers(-40, 41, 300); ok = True
for n in (1, 2, 3):
    for g in (10, 35, 50):
        after, still = (arrow(spread_here + n * (spread_there + g * widened - spread_here)).mean() for widened in (1, 0))
        ok &= near(after / still, arrow(n * g))
check("W2 one whole number for all gives no sine", ok, "spread the dials as you like: widen the gap by g, and the average arrow turns by one, two or three times g more, whole marks again")

# W3: some histories pull by the whole gap, the others not at all
mix = (1 - s) + s * arrow(gaps)
check("W3 a share that pulls gives the sine", near(mix.imag, s * sine), "one history in four pulls by the whole gap: sideways, the average arrow moves by a quarter of the sine, at each of 359 gaps")

# W4: which mixes give the sine alone
def sideways(shares): return sum(float(p) * np.sin(2 * np.pi * n * gaps / N) for n, p in shares.items())
good = [{0: F(3, 4), 1: F(1, 4)}, {-1: F(1, 8), 0: F(1, 2), 1: F(3, 8)}, {-2: F(1, 8), 0: F(1, 2), 1: F(1, 4), 2: F(1, 8)}]
bad = [{0: F(7, 8), 2: F(1, 8)}, {0: F(5, 8), 1: F(1, 4), 2: F(1, 8)}, {0: F(3, 4), 1: F(1, 8), 3: F(1, 8)}]
waves = np.stack([np.sin(2 * np.pi * n * gaps / N) for n in range(1, 180)])
check("W4 other whole numbers have to balance", all(near(sideways(p), s * sine) for p in good) and not any(near(sideways(p), s * sine) for p in bad) and near(waves @ waves.T, np.eye(179) * 180), "the sine comes alone if pulls by two or more gaps are balanced by equal shares the other way, and only then: the waves of one, two, three gaps and so on are at right angles")

# W5: what is lost, exactly, and that it is the link cost
face = [(x, y) for x in range(-5, 6) for y in range(-5, 6) if x * x + y * y == 25]; ok = True
for stay in range(5):
    for go in range(5):
        for u in face:
            for v in face:
                m = [stay * u[i] + go * v[i] for i in (0, 1)]
                ok &= 25 * (stay + go) ** 2 - m[0] ** 2 - m[1] ** 2 == stay * go * sum((u[i] - v[i]) ** 2 for i in (0, 1)) == stay * go * 2 * (25 - u[0] * v[0] - u[1] * v[1])
check("W5 the length lost is the link cost", ok, "whole numbers, 25 pairs of shares, 144 pairs of hands: the square lost is stay times go times the link's cost, twice one minus the cosine")

# W6: gentler pulls don't help
rates = [[2 * w * (1 - w) * (1 - np.cos(a)) / (w * np.sin(a)) / (1 - w) for w in (.5, .1, .001)] for a in (.1, .5, 1., 2.)]
check("W6 a gentler pull loses as much for each turn", all(near(r, 2 * np.tan(a / 2)) for r, a in zip(rates, (.1, .5, 1., 2.))), "square lost for each bit turned is (1 - share) times twice the tangent of half the gap: small only where the gap is small, and there the sine is the straight line")

# W7: tick after tick. One coin for each link, so both ends are pulled alike
def crowd(marks, share, ticks, histories=20000):
    now = np.tile(marks, (histories, 1)); before = now.copy(); out = [arrow(now).mean(0)]
    for _ in range(ticks):
        pull = (rng.random(now.shape) < share) * ((np.roll(now, -1, 1) - now + N // 2) % N - N // 2)
        now, before = 2 * now - before + pull - np.roll(pull, 1, 1), now; out.append(arrow(now).mean(0))
    return np.array(out)


def net(marks, share, ticks):
    now = 2 * np.pi * np.asarray(marks) / N; before = now.copy(); out = [np.exp(1j * now)]
    for _ in range(ticks):
        pull = share * np.sin(np.roll(now, -1) - now); now, before = 2 * now - before + pull - np.roll(pull, 1), now; out.append(np.exp(1j * now))
    return np.array(out)


start = np.array([0, 20, 35, 40, 35, 20, 0, -20, -35, -40, -35, -20]); T = 12
many, held = crowd(start, .1, T), net(start, .1, T); size = np.abs(many).mean(1); apart = np.degrees(np.abs(np.angle(many * held.conj())))
check("W7 tick after tick the crowd fades", size[1] > .98 and size[-1] < .5 and apart[1].max() < 1.5, f"twelve clocks, one link in ten pulling, 20000 histories: after one tick the average is within {apart[1].max():.1f} degrees of the clock net and {size[1]:.2f} long, after {T} ticks it is {size[-1]:.2f} long")
data["size of the average, tick by tick"] = [round(float(x), 4) for x in size]
assert near(np.abs(held), 1)

# W8: the average doesn't say what comes next
coast = lambda pairs: sum(arrow(2 * now - before) for before, now in pairs) / 2
one, two = [(0, 0), (180, 90)], [(0, 90), (180, 0)]
same = all(near(sum(arrow(p[i]) for p in one), sum(arrow(p[i]) for p in two)) for i in (0, 1))
check("W8 the average doesn't say what comes next", same and near(coast(one), 1) and near(coast(two), -1), "two crowds with one average before and one average now: a tick later, with no pull at all, their averages point opposite ways")

# W9: a strand makes the same mix and keeps what the crowd loses
ok = True
for _ in range(300):
    k, m = map(int, rng.integers(1, 6, 2)); a = [int(x) for x in rng.integers(-9, 10, 8)]; q = k * k + m * m
    along = [k * k * a[j] + m * m * a[(j + 1) % 8] for j in range(8)]; across = [k * m * (a[j] - a[j - 1]) for j in range(8)]
    ok &= all(q * (k * k * a[j] ** 2 + m * m * a[(j + 1) % 8] ** 2) - along[j] ** 2 == across[(j + 1) % 8] ** 2 for j in range(8)) and sum(x * x for x in along + across) == q * q * sum(x * x for x in a)
check("W9 a strand keeps what the crowd loses", ok, "300 rings of eight: a strand's tick mixes a cell with the next in shares k*k and m*m, and the square that mix loses stands in the across part, to the last whole number")

if __name__ == "__main__":
    json.dump({"passes": sum(results.values()), "checks": results, **data}, open(os.path.join(here, "results.json"), "w"), indent=1)
    print(f"{sum(results.values())} of {len(results)} pass"); raise SystemExit(0 if all(results.values()) else 1)
