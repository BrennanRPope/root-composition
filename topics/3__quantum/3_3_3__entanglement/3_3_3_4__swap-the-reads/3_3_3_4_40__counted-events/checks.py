"""Checks for 3.3.3.4.40: what a clock can do if its time is a count of shared events. Exact: whole numbers and
fractions, but for N1. Each line says what was tried, and the script fails if one doesn't hold."""
import random
from fractions import Fraction as F
from itertools import product

random.seed(1)


def say(name, holds, text):
    print(f"{name}: {'ok' if holds else 'FAILS'} - {text}")
    if not holds:
        raise SystemExit(1)


def straight_pull(links, counts):
    """What core result 2.11's pull of strength one asks of each clock."""
    asked = [0] * len(counts)
    for a, b in links:
        asked[a] += counts[b] - counts[a]
        asked[b] += counts[a] - counts[b]
    return asked


def ring(n):
    return [(i, (i + 1) % n) for i in range(n)]


def square_grid(n):
    at = lambda x, y: (x % n) * n + y % n
    return [(at(x, y), at(x + dx, y + dy)) for x in range(n) for y in range(n) for dx, dy in ((1, 0), (0, 1))]


def triangle_net(n):
    at = lambda x, y: (x % n) * n + y % n
    return [(at(x, y), at(x + dx, y + dy)) for x in range(n) for y in range(n) for dx, dy in ((1, 0), (0, 1), (1, -1))]


# T: two clocks, and nets with two colors
gaps = set()
for k in range(5):
    for amounts in product(range(-2, 4), repeat=k):
        counts = [3, 0]
        for amount in amounts:
            for clock in (0, 1):
                counts[clock] += amount
        gaps.add(counts[0] - counts[1])
say("T1", gaps == {3}, "two clocks alone, up to four shared events of any amounts from -2 to 3: the gap of 3 never changes")
kept = True
for links, color in ((ring(6), [i % 2 for i in range(6)]), (square_grid(4), [(i // 4 + i % 4) % 2 for i in range(16)])):
    for _ in range(300):
        counts = [0] * len(color)
        for _ in range(40):
            a, b = random.choice(links)
            amount = random.randint(-3, 5)
            counts[a] += amount
            counts[b] += amount
        kept &= sum(v if c else -v for v, c in zip(counts, color)) == 0
say("T2", kept, "events between pairs on a ring of six and a square grid of 16, 600 random logs: black total less white total stays")
changed = sum(p[0] - p[1] + p[2] - p[3] != 0 for p in (straight_pull(ring(4), x) for x in product(range(3), repeat=4)))
say("T3", changed == 62, f"the straight pull on a ring of four changes that total from {changed} of 81 starts")

# C: three clocks, each linked to each. An event is named by its pair.
ADDS = {"ab": (1, 1, 0), "ac": (1, 0, 1), "bc": (0, 1, 1)}
PAIRS = sorted(ADDS)
TRIANGLE = [(0, 1), (0, 2), (1, 2)]


def counts_along(log, start=(0, 0, 0)):
    counts = [tuple(start)]
    for event in log:
        counts.append(tuple(u + v for u, v in zip(counts[-1], ADDS[event])))
    return counts


def pulled_straight(counts, k, apart):
    pull = straight_pull(TRIANGLE, counts[k])
    return all(counts[k + apart][i] == 2 * counts[k][i] - counts[k - apart][i] + pull[i] for i in range(3))


holds = all((2 * c - a - b + 2 * b - a - c, 2 * c - a - b + 2 * a - b - c, 2 * b - a - c + 2 * a - b - c)
            == tuple(straight_pull(TRIANGLE, (a, b, c))) for a, b, c in product(range(-4, 5), repeat=3))
say("C1", holds, "a and b meet more often by 2c - a - b, the others likewise: the straight pull, in all 729 states tried")

heard_all = True
for n in range(1, 7):
    for log in product(PAIRS, repeat=n):
        heard = {c: frozenset() for c in "abc"}
        for i, event in enumerate(log):
            both = heard[event[0]] | heard[event[1]]
            heard_all &= both == frozenset(range(i))
            heard[event[0]] = heard[event[1]] = both | {i}
shares = all(set(p) & set(q) for p in PAIRS for q in PAIRS)
say("C2", shares and heard_all, "any two events have a clock in common, and the two in an event have together heard of every earlier one")

agree = True
for apart, length in ((1, 4), (2, 6), (3, 7)):
    for log in product(PAIRS, repeat=length):
        x = counts_along(log)
        for k in range(apart, length - apart):
            tick_goes_on = all((x[k + apart + 1][i] - x[k + apart][i]) - 2 * (x[k + 1][i] - x[k][i]) + (x[k - apart + 1][i] - x[k - apart][i])
                               == 2 - 3 * (x[k + 1][i] - x[k][i]) for i in range(3))
            agree &= tick_goes_on == ({log[k - apart], log[k], log[k + apart]} == set(PAIRS))
say("C3", agree, "if the straight pull holds at one event, it holds at the next exactly when three events equally far apart are ab, ac, bc in some order")


def patterns(apart):
    """Logs in which any three events `apart` from each other are ab, ac and bc."""
    for first in product(PAIRS, repeat=apart):
        for second in product(PAIRS, repeat=apart):
            if all(p != q for p, q in zip(first, second)):
                log = list(first + second)
                while len(log) < 9 * apart:
                    log.append((set(PAIRS) - {log[-apart], log[-2 * apart]}).pop())
                yield log


def fitting_start(log, apart):
    """The starting counts, up to one shared number, from which the pull is straight; None if they aren't whole."""
    x = counts_along(log)
    total = [x[0][i] + x[apart][i] + x[2 * apart][i] for i in range(3)]
    if (total[0] - total[1]) % 3 or (total[0] - total[2]) % 3:
        return None
    return (0, (total[0] - total[1]) // 3, (total[0] - total[2]) // 3)


fits, all_hold, others_fail, compared, changing = {}, True, True, 0, 0
for apart in range(1, 5):
    tried = whole = 0
    for log in patterns(apart):
        tried += 1
        start = fitting_start(log, apart)
        if start is None:
            continue
        whole += 1
        x = counts_along(log, start)
        all_hold &= all(pulled_straight(x, k, apart) for k in range(apart, len(log) - apart + 1))
        off = counts_along(log, (start[0], start[1] + 1, start[2]))
        others_fail &= not pulled_straight(off, apart, apart)
        stretches, own = [], [0, 0]              # what a and b each share with c between two events they share
        for event in log:
            if event == "ab":
                stretches.append(tuple(own))
                own = [0, 0]
            else:
                own[event == "bc"] += 1
        compared += 1
        changing += len({p - q for p, q in stretches[1:]}) > 1
    fits[apart] = (whole, tried)
say("C4", all_hold and others_fail and fits[1] == (0, 6) and fits[2] == (18, 36) and fits[3] == (54, 216),
    f"patterns with whole starting gaps that fit, by how far apart: {fits}; there the pull is straight at every event, and one more for b breaks it")
say("C5", changing > compared / 2, f"in {changing} of those {compared} runs the comparison of a with b, between two events they share, changes along the way")

# N: against one neighbor's count only
clash = False
for apart in (2, 3):
    for log in patterns(apart):
        first_at = {}
        for p in counts_along(log):
            first_at.setdefault(p[1], p)
        seen = {}
        for shown in range(2, max(first_at) - 1):
            was, now, then = first_at[shown - 2], first_at[shown], first_at[shown + 2]
            state = (now[0] - now[1], now[2] - now[1], now[0] - was[0], now[2] - was[2])
            clash |= seen.setdefault(state, (then[0] - now[0], then[2] - now[2])) != (then[0] - now[0], then[2] - now[2])
say("N0", clash, "measured by b's count alone, the same gaps and last steps can be followed by different steps")
misses = []
for many in (30, 300, 3000):
    x, step, run = [0, 0, 0], [many + 2, many - 3, many + 1], [(0, 0, 0)]
    for _ in range(12):
        x = [u + v for u, v in zip(x, step)]
        run.append(tuple(x))
        step = [s + p for s, p in zip(step, straight_pull(TRIANGLE, x))]

    def a_when_b(shows):
        for p, q in zip(run, run[1:]):
            if p[1] <= shows <= q[1]:
                return p[0] + F((q[0] - p[0]) * (shows - p[1]), q[1] - p[1])

    misses.append(float(max(abs(a_when_b(run[k][1] + many) - 2 * run[k][0] + a_when_b(run[k][1] - many) + 3 * (run[k][0] - run[k][1]))
                            for k in range(2, 11))))
say("N1", misses[0] > misses[1] > misses[2], "with 30, 300, 3000 events in a stretch, a run in shared updates read by b's count: the farthest the gap between a and b misses a pull of three times itself is "
    + ", ".join(f"{m:.3f}" for m in misses))

# G: bigger nets, and the floor
links = triangle_net(6)
near = [set() for _ in range(36)]
for a, b in links:
    near[a].add(b)
    near[b].add(a)
twice = True
for _ in range(50):
    x = [random.randint(-9, 9) for _ in range(36)]
    got = [0] * 36
    for a, b in links:
        more = sum(2 * x[c] - x[a] - x[b] for c in near[a] & near[b])
        got[a] += more
        got[b] += more
    twice &= got == [2 * p for p in straight_pull(links, x)]
say("G1", twice, "the rule of C1 added over common neighbors, on a flat net of triangles: the straight pull of strength two, from 50 random starts")
wave = [(i // 6 - i % 6) % 3 for i in range(36)]           # three classes, every triangle has one of each
x = [1 if c == 0 else -1 if c == 1 else 0 for c in wave]
stretch = -sum(p * v for p, v in zip(straight_pull(links, x), x))
size = sum(v * v for v in x)
say("G2", stretch == 9 * size, "on that net a pattern in three classes is stretched 9 times its size, so 3c, which asks strength times this to be at most 4, allows at most four ninths")
say("G3", min(straight_pull(TRIANGLE, (9, 0, 0))) < 0, f"three clocks at 9, 0, 0 and at rest: the straight pull asks for steps of {straight_pull(TRIANGLE, (9, 0, 0))}, and a count can't fall")


def kept(n, before, now):
    return sum((u - v) ** 2 for u, v in zip(now, before)) + n * sum((now[b] - now[a]) * (before[b] - before[a]) for a, b in TRIANGLE)


below = {}
for n in (F(4, 3), F(3, 2), F(2), F(5, 2)):
    any_step = never_fall = False
    for before in product(range(5), repeat=3):
        for step in product(range(-5, 6), repeat=3):
            if min(before) == 0 and kept(n, before, [u + s for u, s in zip(before, step)]) < 0:
                any_step = True
                never_fall |= min(step) >= 0
    below[str(n)] = (any_step, never_fall)
say("G4", below == {"4/3": (False, False), "3/2": (True, False), "2": (True, False), "5/2": (True, True)},
    f"three clocks, does 3c's kept quantity go below nought, with any steps and with counts that never fall: {below}")

# B: both sides
log = [(0, 1)] + [(0, 2)] * 5 + [(1, 3)] * 2 + [(2, 3)] + [(0, 1)]
own = lambda events, clock: sum(clock in e for e in events)
same = True
for _ in range(500):
    order = log[1:-1]
    for _ in range(30):
        i = random.randrange(len(order) - 1)
        if not set(order[i]) & set(order[i + 1]):
            order[i], order[i + 1] = order[i + 1], order[i]
    same &= (own(order, 0), own(order, 1)) == (5, 2)
say("B1", same, "two clocks part and meet again, with 5 and 2 events of their own between: the same in 500 orders of the far events")


def odds(ways):
    """Ways to one end, each with an arrow and what is on record; ways with the same record add before squaring."""
    record = {}
    for arrow, shown in ways:
        record[shown] = record.get(shown, 0) + arrow
    return sum(v * v for v in record.values())


h = F(1, 2)
in_step = [odds([(h, r), (h, s)]) for r, s in (("same", "same"), ("6 and 7", "7 and 6"))]
out_of_step = [odds([(h, r), (-h, s)]) for r, s in (("same", "same"), ("6 and 7", "7 and 6"))]
say("B2", in_step == [1, h] and out_of_step == [0, h], "two ways to one end: they add and cancel if what is on record is the same, and don't if a count tells them apart")
