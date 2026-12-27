"""3.3.3.4.33: how far a crowd of paths gets from the clocks. The limit is the Lean file's; the crowds are run in floats."""
import itertools, json, os
from math import lgamma
import numpy as np
# `rate` is how far a cell with half the paths turns its hand in a tick, as on 3.3.3.4.30
here = os.path.dirname(os.path.abspath(__file__)); results = {}


def check(name, ok, words):
    results[name] = bool(ok); __name__ == "__main__" and print(("PASS  " if ok else "FAIL  ") + name + ": " + words)


def weights(strength, rate):
    """What comes over and what stays, so that twice their product, times the turn that all the paths in one cell would give (2 * rate), is the strength."""
    over = np.sin(.5 * np.arcsin(strength / (2 * rate))); return np.sqrt(1 - over ** 2), over
def growth(strength): return (strength + np.sqrt(strength ** 2 + 4 * strength)) / 2     # the least one whose square is the strength times one plus itself
def limit(paths, strength, rate, ticks, share=1.):
    """limitOnMiss of the Lean file for an even start, slip nought, divided by the growth and by the paths: the miss for a hand of length one. `share` spoils the growth, for F2."""
    stay, over = weights(strength, rate); each, spread, g = 2 * rate / paths, np.sqrt(paths), share * growth(strength); most = spread + ticks * 2 * stay * over * paths
    per_tick = g * (2 * over ** 2 * paths + 2 * stay * over * most + paths * each) + (1 + g) * paths * 2 * over ** 2 * each * most
    return ((g + paths * each) * spread * (1 + g) ** ticks + per_tick * ((1 + g) ** ticks - 1) / g) / g / paths
def tick_by_tick(paths, strength, rate, ticks):
    """crowd_near_clock_is_near_after_tick of the Lean file, again and again: the same limit before it is put in one line."""
    stay, over = weights(strength, rate); each = 2 * rate / paths; uneven = hand = np.sqrt(paths); pace = each * uneven; out = [hand / paths]
    for _ in range(ticks):
        pace, before = pace + 2 * over ** 2 * each * uneven + 2 * stay * over * each * hand, pace
        hand = hand + 2 * over ** 2 * paths + 2 * stay * over * uneven + paths * (each + pace); uneven += 2 * stay * over * paths; out.append(hand / paths)
    return np.array(out)

def crowd_run(paths, strength, rate, ticks, angle):
    """Two cells; a page says how many run through the second. At each tick: how far the pages are from the clock's hand, how far the average hand is, and how long it is."""
    n = np.arange(paths + 1); stay, over = weights(strength, rate); each = 2 * rate / paths
    size = .5 * (np.array([lgamma(paths + 1) - lgamma(j + 1) - lgamma(paths - j + 1) for j in n]) - paths * np.log(2)); record = np.exp(size + 1j * angle * n)
    hop = np.sqrt((n[:-1] + 1) * (paths - n[:-1])); values, vectors = np.linalg.eigh(np.diag(hop, 1) + np.diag(hop, -1)); step = (vectors * np.exp(1j * np.arcsin(over) * values)) @ vectors.T
    turn = np.exp(-.5j * each * (n * (n - 1) + (paths - n) * (paths - n - 1))); gap, pace, out = angle, 0., []
    for _ in range(ticks + 1):
        hand = np.exp(1j * gap); into = np.append(hop * record[1:] * 2 / paths, 0); mean = (record.conj() * into).sum()
        out.append((np.linalg.norm(into - hand * record), abs(mean - hand), abs(np.angle(mean / hand)), abs(mean))); pace -= strength * np.sin(gap); gap += pace; record = turn * (step @ record)
    return np.array(out).T

# F1: page by page, as the Lean file has it, against the runs by the count
def page_run(paths, strength, rate, ticks, angle):
    stay, over = weights(strength, rate); pages = np.array(list(itertools.product((0, 1), repeat=paths))); second = pages.sum(1); record = np.exp(1j * angle * second); shape = (2,) * paths; hands = []
    turn = np.exp(-1j * rate / paths * (second * (second - 1) + (paths - second) * (paths - second - 1)))
    for _ in range(ticks + 1):
        grid = record.reshape(shape); into = sum(2 * np.stack([np.take(grid, 1, j), 0 * np.take(grid, 0, j)], j) for j in range(paths)); hands.append((grid.conj() * into).sum() / (abs(grid) ** 2).sum() / paths)
        for j in range(paths): grid = stay * grid + 1j * over * np.flip(grid, j)
        record = turn * grid.reshape(-1)
    return np.array(hands)
by_page = page_run(7, .3, 1., 12, 1.); by_count = crowd_run(7, .3, 1., 12, 1.)
check("F1 the crowd of the Lean file is the crowd of the runs", np.allclose(abs(by_page), by_count[3]) and by_count[3].min() < .9, f"7 paths on 128 pages, 12 ticks: the average hand is as long as in the run by the count at every tick, down to {by_count[3].min():.3f}")

# F2: the limit against runs of every kind
grid = [(n, s, r, a) for n in (20, 100, 400) for s in (.01, .04, .3, 1.) for r in (.1, .3, 1., 3., 10.) for a in (0., 1., 2., np.pi) if s <= 2 * r]
runs = {g: crowd_run(g[0], g[1], g[2], 40, g[3]) for g in grid}; ticks = range(41); lines = {g[:3]: [limit(*g[:3], t) for t in ticks] for g in grid}; steps = {g[:3]: tick_by_tick(*g[:3], 40) for g in grid}
held = all((runs[g][1] <= runs[g][0] + 1e-9).all() and (runs[g][0] <= steps[g[:3]] + 1e-9).all() and (steps[g[:3]] <= np.array(lines[g[:3]]) + 1e-9).all() for g in grid); tight = max((runs[g][0] / steps[g[:3]])[5:].max() for g in grid); spoilt = sum(any(limit(*g[:3], t, .5) < tick for t, tick in enumerate(steps[g[:3]])) for g in grid)
check("F2 no run gets past the limit", held and tight > .5 and spoilt > 50, f"{len(grid)} runs of 40 ticks, 20 to 400 paths, four strengths, a cell with half of them turning 0.1 to 10 radians a tick, starts from no gap to upright: the average hand is never further off than the pages, those never further than the limit tick by tick, and that never past the line. Closest, after five ticks or more: {tight:.2f} of the limit tick by tick. With half the growth the line would be broken in {spoilt} of them")

# F3: the three things that were asked for
def written_out(paths, strength, rate, ticks):
    """The ring's radius as the page writes it."""
    g, s, over = growth(strength), strength / (2 * rate), weights(strength, rate)[1]; u = 1 / np.sqrt(paths) + s * ticks
    c = 2 * over ** 2 + s * u + 2 * rate / paths + 4 * rate * over ** 2 * u * (1 + g) / g
    return (1 + 2 * rate / g) / np.sqrt(paths) * (1 + g) ** ticks + c * ((1 + g) ** ticks - 1) / g
same = all(np.isclose(written_out(n, s, r, t), limit(n, s, r, t)) for n in (1, 50, 1e6) for s in (.01, .3, 1.) for r in (.5, 3, 40) for t in (0, 1, 25))
floor = [limit(1e21, .04, r, 10) for r in (1, 3, 10, 30)]; crowd_fixed = [limit(1e8, .04, r, 10) for r in (3, 10, 30, 100)]; together = [limit(100 * r ** 3, .04, r, 60) for r in (1e3, 1e6, 1e9, 1e12, 1e15)]
check("F3 floor, worse, nought", same and all(a > 8 * b for a, b in zip(floor, floor[1:])) and abs(limit(1e25, .04, 30, 10) / floor[-1] - 1) < .01 and all(np.diff(crowd_fixed) > 0) and all(a > 25 * b for a, b in zip(together, together[1:])) and together[-1] < .01, "after 10 ticks at strength 0.04, more paths than anyone could count and a cell with half of them that turns its hand 1, 3, 10, 30 radians a tick: the limit stops at " + ", ".join(f"{v:.2g}" for v in floor) + "; with a hundred million paths and 3, 10, 30, 100 radians it is " + ", ".join(f"{v:.2g}" for v in crowd_fixed) + "; after 60 ticks, with the paths going up as the cube of the rate, it goes down to " + f"{together[-1]:.2g}. The page's formula is the limit")

# F4: how loose is it for a clock that swings?
close = np.sin(.25); rates = 10 ** np.arange(-1.5, 6, .05)
def paths_asked(ticks): return next(10 ** e for e in np.arange(1, 25, .05) if min(limit(10 ** e, .04, r, ticks) for r in rates) <= close)
def paths_enough(ticks): return next(n for n in range(4, 200, 2) if min(crowd_run(n, .04, r, ticks, 1.)[1].max() for r in (.1, .15, .2, .3, .4, .5, .7, 1.)) <= close)
asked = {t: paths_asked(t) for t in (4, 8, 16, 32, 60)}; enough = {t: paths_enough(t) for t in asked}; seen = crowd_run(800, .04, 1., 60, 1.); past = next(t for t in range(61) if limit(800, .04, 1., t) > 1)
check("F4 for a clock that swings it is very loose", asked[32] > 1e9 * enough[32] and seen[1].max() < .1 and past < 12, "strength 0.04, one radian apart, a miss under a quarter radian for 4, 8, 16, 32, 60 ticks: the limit asks for " + ", ".join(f"{v:.0e}" for v in asked.values()) + " paths, the runs for " + ", ".join(map(str, enough.values())) + f", each at its own best rate. For 800 paths and one radian the limit is past 1 after {past} ticks, and the run's average hand is off by {seen[1].max():.3f} at most in 60")

# F5: from an upright start it is sharp
def two_clocks(strength, ticks, near):
    gap, pace = near, 0.
    for _ in range(ticks): pace += strength * gap; gap += pace; yield gap
apart = np.array(list(two_clocks(.04, 60, 1e-9))); by = apart[-1] / apart[-2] - 1; upright, swinging = (crowd_run(2000, .04, 1., 12, a)[0] for a in (np.pi, 1.)); one_line = limit(2000, .04, 1., 12); stepwise = tick_by_tick(2000, .04, 1., 12)[-1]
check("F5 no limit for every start can grow slower", abs(by - growth(.04)) < 1e-9 and upright[-1] > .6 * stepwise and swinging[-1] < .25 * upright[-1], f"two clocks that stand nearly upright get {1 + by:.4f} times as far apart at each tick, and 1 + g is {1 + growth(.04):.4f}. 2000 paths for 12 ticks from an upright start: the pages are off by {upright[-1]:.2f}, the limit tick by tick is {stepwise:.2f}, the line {one_line:.2f}. From one radian they are off by {swinging[-1]:.2f}")

# F6: the average hand by itself does better than the pages
crowds = (100, 200, 400, 800); off = [crowd_run(n, .04, 1., 20, 1.)[:2, 20] for n in crowds]; halves = [a[1] / b[1] for a, b in zip(off, off[1:])]; pages = [a[0] / b[0] for a, b in zip(off, off[1:])]
check("F6 the average hand's own miss goes as one over the number", all(1.85 < h < 2.15 for h in halves) and all(1.2 < h < 1.7 for h in pages), "strength 0.04, one radian a tick and one radian apart, 20 ticks, 100 to 800 paths: at each doubling the average hand's miss gets " + ", ".join(f"{h:.2f}" for h in halves) + " times smaller, and that of the pages " + ", ".join(f"{h:.2f}" for h in pages))

data = {"passes": sum(results.values()), "checks": results, "asked": {t: float(f"{v:.3g}") for t, v in asked.items()}, "enough": enough}
if __name__ == "__main__":
    json.dump(data, open(os.path.join(here, "results.json"), "w"), indent=1)
    print(f"{sum(results.values())} of {len(results)} pass"); raise SystemExit(0 if all(results.values()) else 1)
