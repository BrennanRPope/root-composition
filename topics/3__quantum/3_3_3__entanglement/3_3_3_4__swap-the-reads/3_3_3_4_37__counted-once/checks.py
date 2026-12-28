"""3.3.3.4.37: each event counted once, and the tick on every page. Exact trials on whole numbers and fractions."""
import itertools, json, os, random
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__))
rng, out, results = random.Random(28), [], {}
def check(name, ok, note):
    results[name] = bool(ok)
    out.append(f"{'PASS' if ok else 'MISS'}  {name}: {note}")

# A log on a line. Every event has two parents, one step left and one step right, one row earlier.
ROWS, WIDE = 9, 26
grid = [(x, t) for t in range(ROWS) for x in range(-WIDE, WIDE + 1) if (x + t) % 2 == 0]
def pasts(events, parents):
    behind = {}
    for e in events: behind[e] = frozenset({e}).union(*(behind[p] for p in parents(e) if p in behind))
    return behind
line = pasts(grid, lambda e: [(e[0] - 1, e[1] - 1), (e[0] + 1, e[1] - 1)])
def total(act, events): return sum(act[e] for e in events)
def drawn(): return {e: rng.randrange(-9, 10) for e in grid}
T0 = 5  # a reading at row T0 + 1 from its neighbours at T0 and the reading before at T0 - 1
def four(x): return (x, T0 - 1), (x - 1, T0), (x + 1, T0), (x, T0 + 1)  # before, left, right, next
def here(): return 0
def far(): return [(x, t) for t in (T0 - 1, T0, T0 + 1) for x in range(9, 17) if (x + t) % 2 == 0]

# C1. What stands behind: next = left or right, or itself; before = left and right.
ok = all(line[n] == line[l] | line[r] | {n} and line[b] == line[l] & line[r] for x in range(-8, 9) if (x + T0) % 2 for b, l, r, n in [four(x)])
check("C1 the four pasts", ok, "on a line, what is behind the next reading is what is behind either neighbour, and itself; what is behind both neighbours is what is behind the reading before")

# C2. Counted once, the tick holds on the clock's own page and on every page of a far reading, with the same rest.
own_ok = page_ok = one_event = True; twice_shares = once_shares = 0
for _ in range(60):
    act = drawn(); x = here(); b, l, r, n = four(x)
    own = {i: total(act, line[i]) for i in (b, l, r, n)}
    own_ok &= own[n] == own[l] + own[r] - own[b] + act[n]
    for j in far():
        both = {i: total(act, line[i] | line[j]) for i in (b, l, r, n)}
        page_ok &= both[n] == both[l] + both[r] - both[b] + act[n]
    B, L = (10, T0 - 1), (9, T0)  # a far clock's reading before and the one to its left
    once = lambda i, j: total(act, line[i] | line[j]); twice = lambda i, j: total(act, line[i]) + total(act, line[j])
    step = lambda T: T(r, L) - T(b, L) - T(r, B) + T(b, B)
    one_event &= step(once) == -act[(5, 1)]; once_shares += step(once) != 0; twice_shares += step(twice) != 0
check("C2 the tick on every page", own_ok and page_ok, "next = left + right - before + the new event's own action, on the clock's own count and on what it holds together with each of 12 far readings; 60 logs with actions drawn at random")
check("C3 a shared step is one event", one_event and once_shares > 40 and twice_shares == 0, f"between a reading's right edge here and a reading's left edge there one event lies behind both, and the shared step is its action, taken off; not nought in {once_shares} of 60 logs. Counted twice, nothing is shared")

# C4. Which clock ticks first never shows, and one number for all pages fails.
order_ok, one_number = True, 0
for _ in range(60):
    act = drawn(); b, l, r, n = four(here()); B, L, R, N = four(10)
    T = lambda i, j: total(act, line[i] | line[j])
    near = lambda j: T(l, j) + T(r, j) - T(b, j) + act[n]
    farther = lambda i: T(i, L) + T(i, R) - T(i, B) + act[N]
    first_near = near(L) + near(R) - near(B) + act[N]; first_far = farther(l) + farther(r) - farther(b) + act[n]
    order_ok &= first_near == first_far == T(n, N)
    gains = {T(n, j) - T(l, j) for j in far()}; one_number += len(gains) > 1  # what the tick adds to the left neighbour's entry, page by page
check("C4 no order, and not one number", order_ok and one_number > 40, f"both orders write what is behind either new event; what the tick adds isn't one number for all pages in {one_number} of 60 logs")

# C5. Which straight ticks can count events once? next = (2-p-q) now - before + p left + q right would have to hold event by event.
def fits(p, q, patterns): return all(N == (2 - p - q) * now - b + p * l + q * r for now, b, l, r, N in patterns)
wide = pasts([(x, t) for t in range(ROWS) for x in range(-WIDE, WIDE + 1)], lambda e: [(e[0] + d, e[1] - 1) for d in (-1, 0, 1)])  # three parents, so that "now" is an event as well
b, m, l, r, n = (0, 4), (0, 5), (-1, 5), (1, 5), (0, 6)
patterns = {tuple(int(e in wide[i]) for i in (m, b, l, r, n)) for e in wide[n] if e not in (n, m) and abs(e[0]) < WIDE - ROWS}
strengths = [F(a, 6) for a in range(-12, 19)]
found = [(p, q) for p in strengths for q in strengths if fits(p, q, patterns)]
check("C5 counting once fixes the strength", found == [(1, 1)], f"of {len(strengths)**2} pairs of pulls from -2 to 3 in sixths only one to the left and one to the right fits; with three parents the rest is the actions of the new event and of the reading now")

# C6. A log that isn't regular: what the tick misses, for any log at all.
def random_log(size):
    events = list(range(size)); par = {e: rng.sample(range(e), min(e, 2)) for e in events}
    return events, par, pasts(events, lambda e: par[e])
miss_ok, off, tried = True, 0, 0
for _ in range(300):
    events, par, past = random_log(40); act = {e: rng.randrange(-9, 10) for e in events}
    n = rng.randrange(20, 40); l, r = par[n]
    common = past[l] & past[r]; b = rng.choice(sorted(common)) if common else None
    if b is None: continue
    tried += 1; j = rng.randrange(40)
    page = past[j] if n not in past[j] else frozenset()
    A = lambda i: total(act, past[i] | page)
    missed = A(n) - (A(l) + A(r) - A(b) + act[n])
    extra = common - past[b] - page
    miss_ok &= missed == -total(act, extra); off += missed != 0
check("C6 what is missed when the log isn't regular", miss_ok and 30 < off < tried, f"{tried} random logs: on every page the tick misses exactly the action of the events that stand behind both neighbours and not behind the reading before (here any event behind both); not nought in {off}")

# C7. More directions: is "behind the next reading" any whole or broken combination of "behind" the readings around it?
def rank(rows):
    rows = [list(map(F, r)) for r in rows]; k = 0
    for c in range(len(rows[0])):
        p = next((i for i in range(k, len(rows)) if rows[i][c]), None)
        if p is None: continue
        rows[k], rows[p] = rows[p], rows[k]
        for i in range(k + 1, len(rows)):
            if rows[i][c]:
                f = rows[i][c] / rows[k][c]; rows[i] = [a - f * b for a, b in zip(rows[i], rows[k])]
        k += 1
    return k
def solvable(dim, steps):
    depth, reach = 5, 7
    box = [p + (t,) for t in range(depth + 1) for p in itertools.product(range(-reach, reach + 1), repeat=dim)]
    past = pasts(box, lambda e: [tuple(a + s for a, s in zip(e[:-1], st)) + (e[-1] - 1,) for st in steps])
    zero = (0,) * dim; n = zero + (depth,)
    around = [zero + (depth - 2,), zero + (depth - 1,)] + [st + (depth - 1,) for st in steps if st != zero]
    pats = {tuple(int(e in past[i]) for i in around + [n]) for e in past[n] if e[-1] < depth - 1}
    return rank([p[:-1] for p in pats]) == rank(pats)
unit = lambda d: [tuple(s * (i == k) for i in range(d)) for k in range(d) for s in (-1, 1)]
corner = lambda d: list(itertools.product((-1, 1), repeat=d))
found = {"line": solvable(1, unit(1)), "plane, four neighbours": solvable(2, unit(2)), "plane, four corners": solvable(2, corner(2)), "space, six neighbours": solvable(3, unit(3)), "space, eight corners": solvable(3, corner(3))}
check("C7 of five neighborhoods, only the line has a tick", found == {k: k == "line" for k in found}, "; ".join(f"{k}: {'a tick' if v else 'no tick at any strengths'}" for k, v in found.items()))

# A1. The same table for arrows: an event reaches each party in its own way. Whole complex numbers as pairs.
mul = lambda u, v: (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0]); add = lambda *u: (sum(a for a, _ in u), sum(b for _, b in u))
def reach(e, last, straight, turn):  # sum over paths from e: each straight step times `straight`, each corner times `turn`; keeps the last direction
    now = {(e[0], +1): (1, 0), (e[0], -1): (1, 0)}
    for _ in range(e[1], last):
        new = {}
        for (x, d), a in now.items():
            for d2 in (-1, 1): k = (x + d2, d2); new[k] = add(new.get(k, (0, 0)), mul(a, straight if d2 == d else turn))
        now = new
    return now
S, W = (2, 1), (-1, 2)
births = [((rng.randrange(-3, 4), t), (rng.randrange(-5, 6), rng.randrange(-5, 6))) for t in (0, 1, 1, 2)]
pair = lambda s, t: {k: v for k, v in _pair(s, t).items() if v != (0, 0)}
def _pair(s, t):
    tab = {}
    for e, a in births:
        for i, u in reach(e, s, S, W).items():
            for j, v in reach(e, t, S, W).items(): tab[i, j] = add(tab.get((i, j), (0, 0)), mul(a, mul(u, v)))
    return tab
def step_first(tab):
    new = {}
    for ((x, d), j), a in tab.items():
        for d2 in (-1, 1): k = ((x + d2, d2), j); new[k] = add(new.get(k, (0, 0)), mul(a, S if d2 == d else W))
    return {k: v for k, v in new.items() if v != (0, 0)}
flip = lambda tab: {(j, i): a for (i, j), a in tab.items()}
start = pair(4, 4)
ok = step_first(start) == pair(5, 4) and flip(step_first(flip(step_first(start)))) == step_first(flip(step_first(flip(start)))) == pair(5, 5)
rows = {}
for (i, j), a in start.items(): rows.setdefault(i, {})[j] = a
tied = any(mul(rows[i].get(j, (0, 0)), rows[k].get(m, (0, 0))) != mul(rows[i].get(m, (0, 0)), rows[k].get(j, (0, 0))) for i, k in itertools.combinations(rows, 2) for j, m in itertools.combinations(rows[i], 2))
check("A1 arrows page by page", ok and tied, "pairs born at four events, each going its own way with turns at corners: one side's step on each page of the other gives the sum over all paths of the longer log, in either order, and the pair is tied")
act = drawn(); b, l, r, n = four(here())
check("A2 one table for both", all(total(act, line[i] | line[j]) == total(act, line[i]) + total(act, line[j]) - sum((e in line[i]) * act[e] * (e in line[j]) for e in grid) for i in (b, l, r, n) for j in far()),
      "for clocks the shared part is (is it behind here) x action x (is it behind there), added over events; for arrows (paths to here) x arrow x (paths to there)")

# B1. Balance in total isn't balance on each page.
ends, before = {"a": (3, 1), "b": (5, -2)}, {"a": 0, "b": 4}
right = {j: sum(ends[j]) - before[j] for j in ends}; wrong = {"a": right["a"] + 2, "b": right["b"] - 2}
def cost(new, d=0, only=None): return sum((new[j] + (d if only in (None, j) else 0) - right[j]) ** 2 for j in new)
check("B1 total isn't page by page", cost(wrong, 1) == cost(wrong, -1) and cost(wrong, 1, "a") != cost(wrong, -1, "a"), "two pages missed by +2 and -2: moving the reading on all pages at once is balanced, moving it on one page isn't")

# C8. A clock at rest that counts only its own events shares nothing with a far one and feels no pull. One that counts what it has heard of keeps steady time.
x = 1 - T0 % 2
mine = {i: frozenset(e for e in line[i] if e[0] in (x, x - 1)) for i in grid if i[0] in (x, x - 1)}
other = {j: frozenset(e for e in line[j] if e[0] in (13, 14)) for j in grid if j[0] in (13, 14)}
apart = all(not (mine[i] & other[j]) for i in mine for j in other)
first = {e: int(e[1] == 0) for e in grid}; heard = [total(first, line[(t % 2, t)]) for t in range(ROWS)]
check("C8 what a resting clock counts", apart and heard == list(range(1, ROWS + 1)), f"its own events only: nothing shared. The first row only: it reads {heard}, one more each row")

out.append(f"{sum(results.values())}/{len(results)} pass")
if __name__ == "__main__":
    print("\n".join(out))
    json.dump(results, open(os.path.join(HERE, "results.json"), "w"), indent=1)
    raise SystemExit(not all(results.values()))
