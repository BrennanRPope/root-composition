"""3.3.3.4.22: a hidden order on tables against averages over runs. Whole numbers and fractions only."""
import itertools, json, os, random
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
random.seed(2)
out, results = [], {}


def check(name, ok, note):
    results[name] = bool(ok)
    out.append(f"{'PASS' if ok else 'MISS'}  {name}: {note}")


def tick(pull): return lambda b, x, l, r: 2 * x - b + pull(l - x, r - x)
def table(n, high, step=1): return [[step * random.randrange(-high, high + 1) for _ in range(n)] for _ in range(n)]
def hides(rule, tables): return all(rule(*[rule(*near) for near in t]) == rule(*[rule(*far) for far in zip(*t)]) for t in tables)


# What this side holds: an arrow for each of the four joint values of the two neighbours. A far reading leaves one state per run.
SIGNS = [(1, 1), (1, -1), (-1, 1), (-1, -1)]
FLAT = [[int(i == j) for j in range(4)] for i in range(4)]
JOINED = [[1, 0, 0, 1], [1, 0, 0, -1], [0, 1, 0, 0], [0, 0, 1, 0]]
def average(weights, state): return sum(F(w) * v * v for w, v in zip(weights, state)) / sum(F(v) * v for v in state)
def gaps(c, e, a, b): return [(c + a * s, e + b * t) for s, t in SIGNS]
def pull_of_average(pull, places, frame): return sum(pull(average([p[0] for p in places], s), average([p[1] for p in places], s)) for s in frame)
def average_of_pulls(pull, places, frame): return sum(average([pull(*p) for p in places], s) for s in frame)


LINES = [lambda d, e: 4 + 3 * d - 2 * e, lambda d, e: d + e, lambda d, e: F(5)]
BENT = {"cube": lambda d, e: d ** 3 + e, "product of the gaps": lambda d, e: d * e, "square": lambda d, e: d * d, "size": lambda d, e: abs(d)}
places = [gaps(*[random.randrange(-4, 5) for _ in range(4)]) for _ in range(60)] + [gaps(0, 0, 1, 1)]
tables = [table(4, 2) for _ in range(300)]

same = lambda way, pull, frames: all(way(pull, p, f) == way(pull, p, FLAT) for p in places for f in frames)
check("G1 same pulls", all(same(pull_of_average, q, [JOINED]) and hides(tick(q), tables) for q in LINES) and all(not same(pull_of_average, q, [JOINED]) and not hides(tick(q), tables) for q in BENT.values()),
      "three straight pulls add up the same for both far readings and hide the order; " + ", ".join(BENT) + " do neither")

# Every own-zero pull counting by threes, a copy of the condition on other values: 2.11's own frames, against the straight lines (3.3.3.4.21 finds the same set by the hidden order).
half = pow(2, -1, 3)
def average3(weights, state): return sum(w * v * v for w, v in zip(weights, state)) * (half if sum(v * v for v in state) == 2 else 1) % 3
quads = list(itertools.product(range(3), repeat=4))
seen = [[[tuple(average3([p[i] for p in gaps(*q)], s) for i in (0, 1)) for s in f] for f in (FLAT, JOINED)] for q in quads]
adds = [q for q in itertools.product(range(3), repeat=9) if all((sum(q[3 * d + e] for d, e in one) - sum(q[3 * d + e] for d, e in two)) % 3 == 0 for one, two in seen)]
lines = {tuple((k + n * d + m * e) % 3 for d in range(3) for e in range(3)) for k, n, m in itertools.product(range(3), repeat=3)}
check("G2 every pull by threes", set(adds) == lines, f"on a copy counted by threes: of 19683 pulls, 2.11's condition holds for {len(adds)}, the {len(lines)} straight lines")

runs_list = []
for size in (2, 3, 5):
    for _ in range(60):
        runs = [[random.randrange(-6, 7) for _ in range(4)] for _ in range(size - 1)]
        runs_list.append(runs + [[-sum(r[i] for r in runs) + size * random.randrange(-3, 4) for i in range(4)]])
def trades(rule, lists): return all(rule(*[F(sum(r[i] for r in runs), len(runs)) for i in range(len(runs[0]))]) == F(sum(rule(*r) for r in runs), len(runs)) for runs in lists)
check("H1 averages", all(trades(tick(q), runs_list) for q in LINES) and all(not trades(tick(q), runs_list) for q in BENT.values()),
      f"{len(runs_list)} lists of 2, 3 or 5 runs whose averages land on a step: for the straight pulls the tick of the average is the average of the ticks; for every bent one it isn't")

between = lambda d, e: d + d % 2
check("I1 between steps", hides(tick(between), [table(4, 9, 2) for _ in range(400)]) and not hides(tick(between), tables) and between(1, 0) != F(between(0, 0) + between(2, 0), 2),
      "one step too many on odd gaps: hidden on 400 tables of even readings, shown on tables with odd averages in them")

def spread(places, state): return average([p[0] ** 2 for p in places], state) - average([p[0] for p in places], state) ** 2
check("I2 spread", all(sum(spread(p, s) for s in FLAT) == 0 and sum(spread(p, s) for s in JOINED) == 2 * F(p[0][0] - p[2][0], 2) ** 2 for p in places),
      "the spread totals 0 when every run has definite neighbours, and twice the square of the step when the far reading ties them")


def turned():
    """A random frame of four arrows at right angles, in fractions (Cayley's formula)."""
    s = [[F(0)] * 4 for _ in range(4)]
    for i, j in itertools.combinations(range(4), 2): s[i][j] = F(random.randrange(-3, 4), 2); s[j][i] = -s[i][j]
    m = [[(i == j) - s[i][j] for j in range(4)] + [(i == j) + s[i][j] for j in range(4)] for i in range(4)]
    for i in range(4):
        p = next(k for k in range(i, 4) if m[k][i] != 0); m[i], m[p] = m[p], m[i]; m[i] = [x / m[i][i] for x in m[i]]
        for k in range(4):
            if k != i: m[k] = [x - m[k][i] * y for x, y in zip(m[k], m[i])]
    return [row[4:] for row in m]


FRAMES = [turned() for _ in range(8)]
assert all(sum(x * y for x, y in zip(f[i], f[j])) == (i == j) for f in FRAMES for i in range(4) for j in range(4))
check("I3 average of the pulls", all(same(average_of_pulls, q, [JOINED] + FRAMES) for q in BENT.values()) and all(not same(pull_of_average, q, FRAMES) for q in BENT.values()) and all(same(pull_of_average, q, FRAMES) for q in LINES),
      "averaging the pulls, all four bent pulls total the same in the joined frame and 8 random ones; pulling on the average, each of them shows the frame, and no straight one does")

larger = lambda x, l: max(x, l)
check("J1 larger clock", hides(larger, [table(2, 9) for _ in range(500)]) and larger(1, 1) != F(larger(0, 2) + larger(2, 0), 2),
      "take the larger clock: hidden on 500 tables; the rule gives 1 on the average of two runs, and 2 in each run")
odd = lambda x, l: (l - x) % 2
check("J2 odd or even", hides(lambda l, r: l % 2, [table(2, 9) for _ in range(500)]) and odd(0, 1) != F(odd(0, 0) + odd(0, 2), 2),
      "odd or even as a bare pull: hidden on 500 tables; the rule gives 1 on the average of the gaps 0 and 2, and 0 in each run")

out.append(f"{sum(results.values())}/{len(results)} pass")
print("\n".join(out))
if __name__ == "__main__":
    json.dump(results, open(os.path.join(HERE, "results.json"), "w"), indent=1)
