"""3.3.3.4.30: what sets how fast a clock turns? Moves between two cells and the hidden order are exact, in whole numbers; the long runs are floats."""
import itertools, json, os
from math import lgamma
import numpy as np
here = os.path.dirname(os.path.abspath(__file__)); results, data = {}, {}


def check(name, ok, words):
    results[name] = bool(ok); __name__ == "__main__" and print(("PASS  " if ok else "FAIL  ") + name + ": " + words)


# Whole-number arrows as pairs, so that everything is exact
times = lambda z, w: (z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0])
plus = lambda z, w: (z[0] + w[0], z[1] + w[1])
square = lambda z: z[0] ** 2 + z[1] ** 2
gap = lambda z, w: times((z[0], -z[1]), w)
exchange = lambda stay, go, own, other: plus(times(stay, own), times(go, other))
small = list(itertools.product(range(-2, 3), repeat=2))

# S1: which weights move nothing between equal hands?
still = {(p, q): all(square(exchange(p, q, z, z)) == (square(p) + square(q)) * square(z) for z in small) for p in small for q in small}
check("S1 nothing moves without a gap only at a right angle", all(quiet == (gap(p, q)[0] == 0) for (p, q), quiet in still.items()), f"of {len(still)} pairs of small weights, {sum(still.values())} move nothing between equal hands, and they are the ones at a right angle")

# S2: then the sine moves the amount, and what one cell gains the other loses
def moved(p, q, a, b): return square(exchange(p, q, a, b)) - (square(p) + square(q)) * square(a)
rule = lambda p, q, a, b: -2 * gap(p, q)[1] * gap(a, b)[1] + square(q) * (square(b) - square(a))
right = [(p, q) for p, q in still if gap(p, q)[0] == 0]; tilted = [(p, q) for p, q in still if gap(p, q)[0] != 0]
pairs = list(itertools.product(small, small))
exact = all(moved(p, q, a, b) == rule(p, q, a, b) == -moved(p, q, b, a) for p, q in right for a, b in pairs)
fails = sum(any(moved(p, q, a, b) != rule(p, q, a, b) for a, b in pairs) for p, q in tilted)
check("S2 what moves is the sine and a spread", exact and fails == len(tilted), f"at a right angle, for every pair of small hands, the gain is the strength times the sideways part and a share of the difference, and the other cell loses just that. Of the {len(tilted)} pairs of weights at other angles none has this rule")

# S3: a cell's own square shows the order, a count on the page doesn't
quarter = [(1, 0), (0, 1), (-1, 0), (0, -1)]
def far(pages): return [plus(pages[0], pages[1]), plus(pages[0], times((-1, 0), pages[1]))]
own = lambda pages: [times(quarter[square(z) % 4], z) for z in pages]
first, second = own(far([(1, 0), (1, 0)])), far(own([(1, 0), (1, 0)]))
def by_count(record): return [[times(quarter[count * (count - 1) // 2 % 4], z) for count, z in enumerate(page)] for page in record]
def far_counts(record): return [[plus(a, times((sign, 0), b)) for a, b in zip(*record)] for sign in (1, -1)]
rng = np.random.default_rng(3); records = [[[tuple(int(x) for x in rng.integers(-5, 6, 2)) for _ in range(6)] for _ in range(2)] for _ in range(200)]
check("S3 the hand's own square shows the order, a count doesn't", first != second and all(by_count(far_counts(r)) == far_counts(by_count(r)) for r in records), f"two pages with hand 1, a quarter turn for each one that stands there: turned after the far step the sum is {first[0]}, before it {second[0]}. With counts nought to five written on the page, 200 records come out the same both ways")


# One strand on a ring: each two neighbours exchange, then each cell's hand turns by its own amount
def weights(pull, rate):
    """The exchange whose sine, times the turn that a full cell gives, is the clock net's pull: 2 · go · stay · rate = pull."""
    go = np.sin(.5 * np.arcsin(pull / rate)); return np.sqrt(1 - go ** 2), go
def ring_run(angles, pull, rate, ticks, sense=1):
    stay, go = weights(pull, rate); z = np.exp(1j * angles); now = angles.copy(); run, amounts = [now], []
    for _ in range(ticks):
        for start in (0, 1):
            a = np.arange(start, len(z), 2); b = (a + 1) % len(z); z = z.copy(); z[a], z[b] = stay * z[a] + 1j * sense * go * z[b], stay * z[b] + 1j * sense * go * z[a]
        z = z * np.exp(-1j * rate * (np.abs(z) ** 2 - 1)); now = now + np.angle(z * np.exp(-1j * now)); run.append(now); amounts.append(np.abs(z) ** 2)
    return np.array(run), np.array(amounts)
def net_run(angles, pull, ticks):
    """The clock net: the turn changes by the pull times the sines, both neighbours read at once."""
    now, turn, run = angles.copy(), 0, [angles.copy()]
    for _ in range(ticks): turn = turn + pull * (np.sin(np.roll(now, 1) - now) + np.sin(np.roll(now, -1) - now)); now = now + turn; run.append(now)
    return np.array(run)
level = lambda run: run - run.mean(1, keepdims=True)
start = np.radians([0, 20, 35, 40, 35, 20, 0, -20, -35, -40, -35, -20]); starts = [start] + [np.random.default_rng(seed).uniform(-.7, .7, 12) for seed in range(6)]

# S4: the clock net comes out, with no number fitted, and the miss shrinks as the amount turns the hand faster
rates = [1, 3, 10, 30, 100]
misses = {rate: [float(np.abs(level(ring_run(s, .1, rate, 300)[0]) - level(net_run(s, .1, 300))).max()) for s in starts] for rate in rates}
held = ring_run(start, .1, 10, 300)[1]
check("S4 the clock net's rule comes out", max(misses[100]) < .05 and all(misses[100][i] < .2 * misses[10][i] and misses[10][i] < .5 * misses[1][i] for i in range(len(starts))) and np.allclose(held.sum(1), 12) and np.ptp(held) > .01,
      "ring of 12, 300 ticks, seven starts: the largest angle between a hand and its clock in the net is " + ", ".join(f"{max(misses[r]):.3f}" for r in rates) + " of a radian when a full cell turns its hand by " + ", ".join(map(str, rates)) + " radians a tick. The strength is worked out and not fitted")

# S5: the two turns have to go the same way round
apart = [float(np.abs(level(ring_run(s, .1, 100, 60, -1)[0])).max()) for s in starts]; together = [float(np.abs(level(ring_run(s, .1, 100, 60)[0])).max()) for s in starts]
check("S5 turned the other way the clocks push each other off", min(apart) > np.pi and max(together) < 1.2, f"the same runs over 60 ticks: no hand gets further than {max(together):.2f} from the middle one way round, and in every run some hand gets further than half a turn the other way")


# Many strands in two cells. A page says how many stand in the second cell; every strand takes the same exchange, and each two strands in a cell add one fixed turn
def many_run(strands, pull, rate, ticks, angle):
    stay, go = weights(pull, rate); n = np.arange(strands + 1); each = 2 * rate / strands
    share = np.exp(.5 * np.array([lgamma(strands + 1) - lgamma(k + 1) - lgamma(strands - k + 1) - strands * np.log(2) for k in n]))
    hop = np.sqrt((n[:-1] + 1) * (strands - n[:-1])); values, vectors = np.linalg.eigh(np.diag(hop, 1) + np.diag(hop, -1)); step = (vectors * np.exp(1j * np.arcsin(go) * values)) @ vectors.T
    turn = np.exp(-1j * each * (n * (n - 1) + (strands - n) * (strands - n - 1)) / 2); record = share * np.exp(1j * angle * n); run = []
    for tick in range(ticks + 1):
        hand = (record[:-1].conj() * record[1:] * hop).sum() / (strands / 2); run.append((np.angle(hand), abs(hand), (np.abs(record) ** 2 * n).sum(), hand.imag, (np.abs(record) ** 2).sum())); record = turn * (step @ record)
    return np.array(run), (stay, go)
def pendulum(pull, ticks, angle):
    turn, run = 0, [angle]
    for _ in range(ticks): turn -= 2 * pull * np.sin(run[-1]); run.append(run[-1] + turn)
    return np.array(run)

# S6: for many strands the average count moves by the same rule, exactly, however the record is spread. The count is the second cell's and the hand is the gap from the first to the second, so the sine has the other sign than in S2
run, (stay, go) = many_run(40, .02, 1, 60, 1.); count = run[:, 2]; by_rule = 2 * stay * go * run[:-1, 3] * 20 + go ** 2 * (40 - 2 * count[:-1])
check("S6 the average count moves by the sine too", np.allclose(np.diff(count), by_rule, atol=1e-9) and np.ptp(count) > .5 and np.allclose(run[:, 4], 1) and run[-1, 1] < .6, f"40 strands in two cells, 60 ticks: the average count changes by the strength times the sideways part of the average hand, and the spread, at every tick, though that hand has shrunk to {run[-1, 1]:.2f}")

# S7: the average hand follows the clock net only while it holds, and longer with more strands
sizes = [20, 80, 320, 800]; follow = {}
for strands in sizes:
    run, _ = many_run(strands, .02, 1, 60, 1.); off = np.abs(np.angle(np.exp(1j * (run[:, 0] - pendulum(.02, 60, 1.))))); follow[strands] = (float(off[:21].max()), float(off.max()), float(run[-1, 1]))
column = lambda i: [follow[s][i] for s in sizes]
check("S7 with more strands the average hand follows longer", column(0) == sorted(column(0), reverse=True) and column(1) == sorted(column(1), reverse=True) and column(2) == sorted(column(2)) and column(1)[-1] < .2 and column(1)[0] > 1,
      "two cells, 60 ticks, with 20, 80, 320 and 800 strands: the average hand is off the clock net by at most " + ", ".join(f"{x:.2f}" for x in column(1)) + " of a radian, and its length ends at " + ", ".join(f"{x:.2f}" for x in column(2)))

# S8: a page with one sharp count has a rate and no direction
sharp = np.zeros(41); sharp[20] = 1; hop = np.sqrt((np.arange(40) + 1) * (40 - np.arange(40)))
check("S8 a sharp count has no direction", abs((sharp[:-1] * sharp[1:] * hop).sum()) == 0 and abs(many_run(40, .02, 1, 0, 1.)[0][0, 1] - 1) < 1e-9, "with exactly 20 of 40 strands in each cell the average hand between the cells is nought; it takes many counts side by side to point one way")

# S9: at a fixed number of strands, a full cell that turns faster makes the average hand lose the clock net sooner
def off_by(strands, rate): run, _ = many_run(strands, .02, rate, 60, 1.); return float(np.abs(np.angle(np.exp(1j * (run[:, 0] - pendulum(.02, 60, 1.))))).max()), float(run[-1, 1]), float(run[2, 1])
faster = {rate: off_by(800, rate) for rate in (1, 3, 10)}; fewer = off_by(200, 10)
check("S9 a faster full cell needs more strands", faster[1][0] < faster[3][0] < faster[10][0] and faster[1][1] > faster[3][1] > faster[10][1] and fewer[2] < .1 < faster[10][2], "800 strands, 60 ticks: when a full cell turns by 1, 3 or 10 radians a tick the average hand is off the clock net by " + ", ".join(f"{x[0]:.2f}" for x in faster.values()) + " of a radian, and its length ends at " + ", ".join(f"{x[1]:.2f}" for x in faster.values()) + f". At ten, the hand of 200 strands is down to {fewer[2]:.2f} of its length after two ticks, and that of 800 to {faster[10][2]:.2f}")

data = {"passes": sum(results.values()), "checks": results, "S4 misses": {str(r): [round(x, 4) for x in v] for r, v in misses.items()}, "S7 many strands": {str(s): [round(x, 3) for x in v] for s, v in follow.items()}}
if __name__ == "__main__":
    json.dump(data, open(os.path.join(here, "results.json"), "w"), indent=1)
    print(f"{sum(results.values())} of {len(results)} pass"); raise SystemExit(0 if all(results.values()) else 1)
