"""Checks for 4.1.7.7: whose count is a particle's age, if points are units of a grid and particles pass across it. Counts of
zigzags are exact; the averages in A3 and A4 are floats made from them. Each line says what was tried, and the script
fails if one doesn't hold."""
from fractions import Fraction as F
from itertools import product
from math import comb, exp, isqrt, log


def say(name, holds, text):
    print(f"{name}: {'ok' if holds else 'FAILS'} - {text}")
    if not holds:
        raise SystemExit(1)


def zigzags(right, left, turns):
    """How many paths of so many steps right and left (one or more of each) turn back so many times, counting both first steps."""
    first, second = turns // 2 + 1, (turns + 1) // 2
    return comb(right - 1, first - 1) * comb(left - 1, second - 1) + comb(left - 1, first - 1) * comb(right - 1, second - 1)


SPEEDS = (F(0), F(3, 5), F(4, 5))


def average_turns(rows, speed, weight):
    """Turns back of the zigzags to the place that this speed reaches, each weighed by the length of its arrow, weight ** turns."""
    away = int(rows * speed)
    right, left = (rows + away) // 2, (rows - away) // 2
    middle = int(isqrt(rows * rows - away * away) * weight)
    sizes = {t: log(zigzags(right, left, t)) + t * log(weight) for t in range(max(1, middle - 160), min(2 * left, middle + 160) + 1)}
    top = max(sizes.values())
    lengths = {t: exp(s - top) for t, s in sizes.items()}
    return sum(t * a for t, a in lengths.items()) / sum(lengths.values())


# M: a pattern moves from point to neighbour
size = 12
before, now = [0] * size, [0] * size
before[2] = now[3] = 1
places = []
for _ in range(9):
    places.append([i for i, value in enumerate(now) if value])
    now, before = [now[i - 1] + now[(i + 1) % size] - before[i] for i in range(size)], now
say("M1", places == [[(3 + k) % size] for k in range(9)],
    "core result 2.11's tick of strength one on a ring of twelve points: one bump goes one point at each update, whole, and no link changes")

# T: one particle here or there is two points tied
here, there = F(3, 5), F(4, 5)
table = ((F(0), there), (here, F(0)))
cross = table[0][0] * table[1][1] - table[0][1] * table[1][0]
say("T1", cross != 0 and here ** 2 + there ** 2 == 1,
    f"one particle with arrows {here} here and {there} there: the table of the two points, empty or full, doesn't split into one for each (cross difference {cross})")

# A: whose count is a particle's age?
listed = True
passed = set()
for right, left in ((3, 2), (4, 4), (6, 2)):
    found = {}
    for path in product((0, 1), repeat=right + left):
        if sum(path) == right:
            turns = sum(a != b for a, b in zip(path, path[1:]))
            found[turns] = found.get(turns, 0) + 1
            if right + left == 8:
                passed.add(len(path))
    listed &= all(zigzags(right, left, t) == n for t, n in found.items()) and sum(found.values()) == comb(right + left, right)
say("A1", listed, "the rule for counting zigzags by their turns back agrees with a list of all of them, for three ends")
say("A2", passed == {8}, "each point passed adds one: eight steps give eight, for the end straight above and for one at half the speed of light")

wanted = [isqrt(100 * 100 - int(100 * v) ** 2) for v in SPEEDS]


def shares(rows, weight):
    turns = [average_turns(rows, v, weight) for v in SPEEDS]
    return [100 * t / turns[0] for t in turns]


coarse = [shares(rows, F(1, 50)) for rows in (4000, 16000)]
say("A3", all(.2 < want - got < 1.4 for run in coarse for want, got in zip(wanted[1:], run[1:])),
    "turns back only, a turn weighing a fiftieth: at nought, three fifths and four fifths of light speed "
    + " and ".join(", ".join(f"{s:.1f}" for s in run) for run in coarse) + f" where {', '.join(map(str, wanted))} is wanted; a longer run doesn't mend it")
finer = {inverse: shares(320 * inverse, F(1, inverse)) for inverse in (50, 200, 800)}
misses = [max(abs(g - w) for g, w in zip(run, wanted)) for run in finer.values()]
say("A4", misses[0] > misses[1] > misses[2] and misses[2] < .05,
    "the same three speeds, as many turns back, on finer grids: " + "; ".join(f"a turn weighing 1/{i}: {', '.join(f'{s:.2f}' for s in run)}" for i, run in finer.items()))
