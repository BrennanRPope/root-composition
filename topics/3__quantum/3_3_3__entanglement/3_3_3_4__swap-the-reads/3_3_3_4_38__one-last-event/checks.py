"""3.3.3.4.38: every path has one last event. W1 to W6 on whole numbers modulo a prime or in fractions; N1 to N3 in ordinary numbers."""
import bisect, itertools, json, math, os, random
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__)); P = 1_000_003
rng, out, results = random.Random(28), [], {}
def check(name, ok, note): results[name] = bool(ok); out.append(f"{'PASS' if ok else 'MISS'}  {name}: {note}")

def scattered(n):
    """n events on a line at light readings with no two alike; e before f when both of e's are smaller."""
    return list(zip(rng.sample(range(100 * n), n), rng.sample(range(100 * n), n)))
def paths(log, behind, w):
    """The arrows of all paths through the events behind, listed one by one from the last event back. Also: how many, and the total if a path counted at every event it passes."""
    below = {e: [f for f in behind if f[0] < e[0] and f[1] < e[1]] for e in behind}
    total, count, touched = 1, 1, 1
    stack = [(e, w[e], 1) for e in behind]
    while stack:
        e, arrow, length = stack.pop(); total += arrow; count += 1; touched += arrow * length
        stack += [(f, arrow * w[f], length + 1) for f in below[e]]
    return total % P, count, touched % P
def arriving(log, w):
    """The arrow that comes in at each event, worked out from the arrows that came in behind it."""
    come = {}
    for e in sorted(log): come[e] = (1 + sum(w[f] * come[f] for f in come if f[0] < e[0] and f[1] < e[1])) % P
    return come

# W1. Every path has one last event, so the arrow at a reading is a total over the events behind it, each once.
ok = wrong = tried = most = 0
for _ in range(40):
    log = scattered(9); w = {e: rng.randrange(1, P) for e in log}; come = arriving(log, w)
    for r in log:
        behind = [e for e in log if e[0] <= r[0] and e[1] <= r[1]]
        listed, count, touched = paths(log, behind, w)
        ok += listed == (1 + sum(w[e] * come[e] for e in behind)) % P; tried += 1; most = max(most, count)
        wrong += len(behind) > 1 and touched == listed
check("W1 sorted by the last event", ok == tried and wrong < tried // 5, f"{ok} of {tried} readings: all paths listed one by one (up to {most} of them), against each event behind counted once with what it sends on; counting a path at every event it passes gives something else")

# W2. So the rule of 3.3.3.4.37 holds for arrows in any log and on every page: own is what the new event sends on.
ok = tried = with_extra = 0
def by_last_event(past, w):
    """Every path through the log listed one by one, and its arrow put under its last event."""
    sums = dict.fromkeys(past, 0)
    for last in past:
        stack = [(last, w[last])]
        while stack:
            e, arrow = stack.pop(); sums[last] += arrow; stack += [(f, arrow * w[f] % P) for f in past[e]]
    return sums
for _ in range(300):
    past = {}                                               # a grown log: each event has two earlier ones as parents, no places at all
    for e in range(9):
        par = rng.sample(range(e), 2) if e > 1 else list(range(e))
        past[e] = set().union(*({q} | past[q] for q in par)) if par else set()
    w = {e: rng.randrange(1, P) for e in past}; listed = by_last_event(past, w)
    total = lambda cut: (1 + sum(listed[e] for e in cut)) % P
    down = lambda e: past[e] | {e}
    new = max(past); a, b = [q for q in past[new] if not any(q in past[x] for x in past[new])][:2] if len([q for q in past[new] if not any(q in past[x] for x in past[new])]) > 1 else (None, None)
    if a is None or not (past[a] & past[b]): continue
    before = rng.choice(sorted(past[a] & past[b]))
    for far in past:
        extra = (down(a) & down(b)) - down(before) - down(far); own = 0 if new in down(far) else w[new] * total(past[new])
        T = lambda r: total(down(r) | down(far))
        ok += T(new) == (T(a) + T(b) - T(before) + own - sum(w[e] * total(past[e]) for e in extra)) % P; tried += 1; with_extra += bool(extra)
check("W2 the same rule for arrows, on every page", ok == tried and with_extra, f"{ok} of {tried} pages of grown logs without places, every path listed; {with_extra} of them have something extra")

# W3. An even log: the rule of 4.1.7.4 is that rule. Squares are events, corners are readings.
w0 = F(-1, 9); size = 9
arrow = {(u, v): sum(math.comb(u, k) * math.comb(v, k) * w0 ** k for k in range(size + 1)) for u in range(size + 1) for v in range(size + 1)}
words = lambda u, v: [[i in at for i in range(u + v)] for at in itertools.combinations(range(u + v), u)]
listed = all(arrow[u, v] == sum(w0 ** sum(a and not b for a, b in zip(z, z[1:])) for z in words(u, v)) for u in range(6) for v in range(6))
last = all(arrow[u, v] == 1 + sum(w0 * arrow[a, b] for a in range(u) for b in range(v)) for u, v in arrow)
square = all(arrow[u + 1, v + 1] + arrow[u, v] == arrow[u, v + 1] + arrow[u + 1, v] + w0 * arrow[u, v] for u in range(size) for v in range(size))
one = all(sum(sum(a and not b for a, b in zip(z, z[1:])) == 1 for z in words(u, v)) == len([(a, b) for a in range(u) for b in range(v)]) for u in range(6) for v in range(6))
check("W3 zigzags are such a total", listed and last and square and one, "every zigzag listed, up to five steps each way; arrow = 1 + weight x arrow at the near corner of every little square behind; the zigzags with one turn back are u x v, the straight path's ticks squared")

# W4. Two even logs on a line, and two ways to keep time: count the events behind, or take the longest run of them (the latest number heard, plus one). Both worked out from the events.
S = 7
def keep_time(events, behind, before):
    """At each corner: how many events are behind, and the longest run of them."""
    run = {}
    for e in sorted(events, key=sum): run[e] = 1 + max((run[f] for f in run if before(f, e)), default=0)
    corners = [(u, v) for u in range(S + 1) for v in range(S + 1)]
    return {c: sum(behind(e, c) for e in events) for c in corners}, {c: max((run[e] for e in events if behind(e, c)), default=0) for c in corners}
grid = [(a, b) for a in range(S + 1) for b in range(S + 1)]
at_crossings = keep_time(grid, lambda e, c: e[0] <= c[0] and e[1] <= c[1], lambda f, e: f != e and f[0] <= e[0] and f[1] <= e[1])
in_squares = keep_time(grid, lambda e, c: e[0] < c[0] and e[1] < c[1], lambda f, e: f[0] < e[0] and f[1] < e[1])
squares = [(u, v) for u in range(S) for v in range(S)]
def misses(t, own, far=0):
    """Little squares round which the amount behind either of two readings, one of them a far one, doesn't tick."""
    t = {c: max(x, far) for c, x in t.items()}
    return sum(t[u + 1, v + 1] + t[u, v] != t[u, v + 1] + t[u + 1, v] + own for u, v in squares)
counts = misses(at_crossings[0], 1) == 0 == misses(in_squares[0], 1) and all(x == u * v for (u, v), x in in_squares[0].items())
fars = sorted(set(at_crossings[1].values())); far_misses = sum(misses(at_crossings[1], 0, far) > 0 for far in fars)
home = misses(in_squares[1], 0); ticks = {c: math.sqrt(c[0] * c[1]) for c in in_squares[1]}
left_over = [ticks[u + 1, v + 1] + ticks[u, v] - ticks[u, v + 1] - ticks[u + 1, v] for u, v in squares if u and v]
check("W4 a clock that ticks alone and not on every page", counts and misses(at_crossings[1], 0) == 0 and far_misses > len(fars) // 2 and home > 0 and max(left_over) - min(left_over) > .05, f"with an event at every crossing, the longest run ticks on its own page and fails on {far_misses} of {len(fars)} pages of a far clock; with one event in each little square it fails on its own page already, at {home} of {len(squares)} squares. The count ticks on both. The straight path's own ticks don't ({min(left_over):.2f} to {max(left_over):.2f} left over)")

# W5. One write at a time. An amount for each state of the log; each event changes it by the same whatever else is written out of its reach. How many such amounts are there?
def rank(rows):
    rows = [r[:] for r in rows]; k = 0
    for c in range(len(rows[0]) if rows else 0):
        p = next((i for i in range(k, len(rows)) if rows[i][c] % P), None)
        if p is None: continue
        rows[k], rows[p] = rows[p], rows[k]; inv = pow(rows[k][c], -1, P); rows[k] = [x * inv % P for x in rows[k]]
        for i in range(len(rows)):
            if i != k and rows[i][c]: f = rows[i][c]; rows[i] = [(a - f * b) % P for a, b in zip(rows[i], rows[k])]
        k += 1
    return k
fits, free, squares_ok, longest_ok = [], [], 0, 0
for _ in range(12):
    log = scattered(6); past = {e: frozenset(f for f in log if f[0] < e[0] and f[1] < e[1]) for e in log}
    cuts = [c for c in (frozenset(s) for r in range(7) for s in itertools.combinations(log, r)) if all(past[e] <= c for e in c)]
    at = {c: i for i, c in enumerate(cuts)}; rows = []
    for e in log:
        steps = [(at[c], at[c | {e}]) for c in cuts if e not in c and past[e] <= c]
        for s in steps[1:]:
            row = [0] * len(cuts); row[steps[0][1]] += 1; row[steps[0][0]] -= 1; row[s[1]] -= 1; row[s[0]] += 1; rows.append(row)
    fits.append(len(cuts) - (rank(rows) if rows else 0) == len(log) + 1); free.append(len(cuts))
    apply = lambda f: all(sum(x * f(c) for x, c in zip(row, cuts)) == 0 for row in rows)
    def longest(c):
        h = {}
        for e in sorted(c): h[e] = 1 + max((h[f] for f in past[e]), default=0)
        return max(h.values(), default=0)
    squares_ok += apply(lambda c: len(c) ** 2); longest_ok += apply(longest); assert apply(len)
check("W5 if an event can't know what it hasn't heard", all(fits) and squares_ok < 12 and longest_ok < 12, f"12 logs of 6 events, {min(free)} to {max(free)} states: only the totals fit, a start and one amount for each event. The count squared fits {squares_ok} of 12 and the longest run {longest_ok}, though both are the same in every order")

# W6. More directions: one event's news. What a tick with equal strengths brings to each place from a single event.
def news(dim, p, T=9):
    unit = [tuple(s * (i == k) for i in range(dim)) for k in range(dim) for s in (-1, 1)]
    old, now, seen = {}, {(0,) * dim: F(1)}, []
    for _ in range(T):
        new = {}
        for x, a in now.items():
            for st in unit: y = tuple(q + s for q, s in zip(x, st)); new[y] = new.get(y, 0) + p * a
            new[x] = new.get(x, 0) + (2 - 2 * dim * p) * a
        for x, a in old.items(): new[x] = new.get(x, 0) - a
        old, now = now, new; seen.append(now)
    return seen
line = {a for s in news(1, F(1)) for a in s.values()}
other = {p: sorted({a for s in news(1, p) for a in s.values() if a}) for p in (F(1, 2), F(3, 4), F(1, 4))}
plane = {a for s in news(2, F(1, 2)) for a in s.values()}; space = {a for s in news(3, F(1, 3)) for a in s.values()}
check("W6 whole news only on a line", line - {0} == {1} and all(set(v) != {1} for v in other.values()) and plane - {0} != {1} and space - {0} != {1}, f"line, strength one: every place reached gets 1. Line at other strengths, plane and space: many values (plane from {min(plane)} to {max(plane)}, space from {min(space)} to {max(space)})")

# N1. A long wait in the even log: the arrow turns by the same for each tick, while the paths with one event grow as ticks squared.
m = .1; A = [1.0, 1 - m * m]
for n in range(1, 4000): A.append(((2 * n + 1) * (1 - m * m) * A[n] - n * (1 + m * m) ** 2 * A[n - 1]) / (n + 1))
exact = all(abs(A[n] - float(sum(math.comb(n, k) ** 2 * F(-1, 100) ** k for k in range(n + 1)))) < 1e-9 for n in (3, 10, 25))
size_of = [a / (1 + m * m) ** n for n, a in enumerate(A)]
zero = [n + size_of[n] / (size_of[n] - size_of[n + 1]) for n in range(4000) if size_of[n] * size_of[n + 1] < 0]
turn = math.pi * (len(zero) - 1) / (zero[-1] - zero[0])
check("N1 the arrow turns with the ticks", exact and abs(turn - 2 * math.atan(m)) < 1e-4, f"turn for each tick {turn:.5f}, twice the angle whose slope is the weight's root: {2 * math.atan(m):.5f}")

# N2. A log scattered at random: the longest run of events goes as the root of the count, for every observer.
ratios = {}
for n in (100, 1000, 10000):
    r = []
    for _ in range(20):
        tails = []
        for x in rng.sample(range(n), n):
            i = bisect.bisect_left(tails, x); tails[i:i + 1] = [x]
        r.append(len(tails) / math.sqrt(n))
    ratios[n] = sum(r) / len(r)
check("N2 most ticks = twice the root of the count, nearly", 1.6 < ratios[100] < ratios[1000] < ratios[10000] < 2, ", ".join(f"{n} events: {v:.2f}" for n, v in ratios.items()) + "; known to close in on 2")

# N3. Scattered logs: the arrow, averaged, goes by weight x events. Four times as dense turns twice as fast.
def mean_arrow(mean_events, weight, runs=1500):
    tot = 0
    for _ in range(runs):
        n = 0; t = rng.expovariate(1)
        while t < mean_events: n += 1; t += rng.expovariate(1)
        pts = sorted((rng.random(), rng.random()) for _ in range(n)); come = []
        for i, (x, y) in enumerate(pts): come.append(1 + weight * sum(come[j] for j in range(i) if pts[j][1] < y))
        tot += 1 + weight * sum(come)
    return tot / runs
bessel = lambda z: sum((-1) ** k * z ** k / math.factorial(k) ** 2 for k in range(60))
rows = [(N, mean_arrow(N, -.1), bessel(.1 * N)) for N in (10, 30, 50)]
check("N3 scattered at random, on average", all(abs(a - b) < .06 for _, a, b in rows), "; ".join(f"{N} events: {a:+.2f} against {b:+.2f}" for N, a, b in rows))

out.append(f"{sum(results.values())}/{len(results)} pass")
if __name__ == "__main__":
    print("\n".join(out)); json.dump(results, open(os.path.join(HERE, "results.json"), "w"), indent=1)
    raise SystemExit(not all(results.values()))
