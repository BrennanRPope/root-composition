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
coin = [0, 0, 0, 1]; marks = [F(sum(100 + pull * int(g) for pull in coin), len(coin)) - 100 for g in gaps]
check("W1 marks averaged give a straight line", len({b - a for a, b in zip(marks, marks[1:])}) == 1 and not near(np.array(marks, float), s * sine * N / (2 * np.pi)), "one history in four pulls by the whole gap: the average mark moves by a quarter of the gap, at every gap, and not by its sine")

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
check("W5 the length lost is the link cost", ok, "whole numbers, 25 pairs of shares, 144 pairs of hands: the square lost is twice stay times go times the link's cost, one minus the cosine")

# W6: height, not turn; and one tick's loss, worked out from the arrows
angles, shares = np.radians([10, 75, 90, 150]), (.5, .25, .01)
sums = {(w, i): np.mean(np.r_[np.ones(round(100 * (1 - w))), np.full(round(100 * w), np.exp(1j * a))]) for w in shares for i, a in enumerate(angles)}
turn = {key: float(np.degrees(np.angle(z))) for key, z in sums.items()}; net_turn = {(w, i): float(np.degrees(w * np.sin(a))) for w in shares for i, a in enumerate(angles)}
lost = all(near((1 - abs(sums[w, i]) ** 2) / sums[w, i].imag, (1 - w) * 2 * np.tan(a / 2)) for w in shares for i, a in enumerate(angles))
check("W6 the sum's turn is the net's only for a small share", lost and abs(turn[.5, 2] - 45) < 1e-9 and turn[.5, 2] - net_turn[.5, 2] > 15 and all(abs(turn[.01, i] / net_turn[.01, i] - 1) < .02 for i in range(4)),
      f"a hundred hands, half of them pulled by a quarter turn: the sum turns {turn[.5, 2]:.1f} degrees and the clock net's hand {net_turn[.5, 2]:.1f}; a quarter pulled by 75 degrees: {turn[.25, 1]:.1f} and {net_turn[.25, 1]:.1f}; one in a hundred: within two in a hundred of each other. For each bit sideways the square lost is (1 - share) times twice the tangent of half the gap")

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
assert near(np.abs(held), 1)
data["size of the average, tick by tick"] = [round(float(x), 4) for x in size]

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

# W10: gentler pulls over more ticks. A quarter of the share and twice the ticks turn the clock net's hands about as far
def turned(z): return np.degrees(np.angle(z * arrow(start).conj()))
def follow(share, ticks):
    m, h = crowd(start, share, ticks)[-1], net(start, share, ticks)[-1]
    return float(np.abs(turned(h)).mean()), float((np.sign(turned(h)) * turned(m)).mean()), float(np.abs(m).mean())
gentler = [follow(w, ticks) for w, ticks in ((.4, 3), (.1, 6), (.025, 12), (.00625, 24))]
few, many_ticks = ([follow(w, ticks) for w in (.4, .1, .025)] for ticks in (3, 12))
check("W10 gentler pulls over more ticks follow worse, and it's the ticks", all(11 < g[0] < 15 and g[2] < .95 for g in gentler) and all(a[1] > b[1] for a, b in zip(gentler, gentler[1:])) and gentler[0][1] > 13 and gentler[-1][1] < 2 and all(g[1] > .85 * g[0] for g in few) and all(g[2] < .05 or g[1] < .2 * g[0] for g in many_ticks),
      "same ring, shares .4, .1, .025 and .00625 over 3, 6, 12 and 24 ticks: the net's hands turn " + ", ".join(f"{g[0]:.0f}" for g in gentler) + " degrees, the average hands " + ", ".join(f"{g[1]:.1f}" for g in gentler) + " the same way, and are " + ", ".join(f"{g[2]:.2f}" for g in gentler) + " long. With the share held at .4, .1 or .025, the average hands make " + ", ".join(f"{100 * g[1] / g[0]:.0f}" for g in few) + f" hundredths of the net's turn after 3 ticks. After 12, at .4 they are {many_ticks[0][2]:.2f} long, with no direction left to read, and at .1 and .025 they make " + " and ".join(f"{100 * g[1] / g[0]:.0f}" for g in many_ticks[1:]) + " hundredths")

if __name__ == "__main__":
    json.dump({"passes": sum(results.values()), "checks": results, **data}, open(os.path.join(here, "results.json"), "w"), indent=1)
    print(f"{sum(results.values())} of {len(results)} pass"); raise SystemExit(0 if all(results.values()) else 1)
