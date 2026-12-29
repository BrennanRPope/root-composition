"""3.3.3.4.34: what a growing log hides by itself, and what one tied step adds. Whole numbers only; O4 to O6, and the count in O8, go through every case, counting by threes."""
import itertools, json, os, random

HERE = os.path.dirname(os.path.abspath(__file__))
out, results = [], {}


def check(name, ok, note):
    results[name] = bool(ok)
    out.append(f"{'PASS' if ok else 'MISS'}  {name}: {note}")


def tick(pull): return lambda w: 2 * w[1] - w[0] + pull(w[2] - w[1], w[3] - w[1])
def here_first(step, table): return step([step([table[i][j] for i in range(4)]) for j in range(4)])
def there_first(step, table): return step([step(table[i]) for i in range(4)])


STRAIGHT = {f"{q} and {n}, {m}": (lambda d, e, q=q, n=n, m=m: q + n * d + m * e) for q in (0, 5) for n in (-1, 2) for m in (0, 3)}
BENT = {"square": lambda d, e: d * d, "cube": lambda d, e: d ** 3 + e, "product": lambda d, e: d * e, "odd or even": lambda d, e: d % 2, "size": lambda d, e: abs(d) - abs(e)}
CLOCKS = [list(c) for c in itertools.product((-2, 0, 1, 3), repeat=4)][::7]


# O1: grow the log of two clocks birth by birth, in many legal orders.
def grow(f, g, x, y, order):
    log = {}
    for place, reading in order:
        own = x if place == "here" else y
        log[place, reading] = own[reading] if reading < 4 else (f if place == "here" else g)([log[place, i] for i in range(4)])
    return log


def orders(seed, many=40):
    pick, events = random.Random(seed), [(p, r) for p in ("here", "there") for r in range(5)]
    for _ in range(many):
        waiting, order = events[:], []
        while waiting:
            ready = [e for e in waiting if e[1] < 4 or all((e[0], i) in order for i in range(4))]
            order.append(pick.choice(ready)); waiting.remove(order[-1])
        yield order


def one_history(seed):
    both = set()
    for f in BENT.values():
        for x, y in zip(CLOCKS, CLOCKS[5:]):
            step, table = tick(f), [[a + b for b in y] for a in x]
            for order in orders(seed, 12):
                log = grow(step, step, x, y, order); both.add(order.index(("here", 4)) < order.index(("there", 4)))
                if not log["here", 4] + log["there", 4] == here_first(step, table) == there_first(step, table): return False
    return both == {True, False}


check("O1 the log hides the order by itself", all(one_history(seed) for seed in range(3)), f"{len(BENT)} bent pulls, grown with either clock ticking first: the two ticks put together are the table's last entry by both routes")

# O2: own readings let every pull with its own zero through; other tables stop the bent ones.
own = [[[a + b for b in y] for a in x] for x in CLOCKS[::3] for y in CLOCKS[::3]]
some = [[[(3 * i * i + 5 * i * j + s * j) % 11 - 5 for j in range(4)] for i in range(4)] for s in range(60)]
hides = lambda f, tables: all(here_first(tick(f), t) == there_first(tick(f), t) for t in tables)
check("O2 bent pulls pass on own readings", all(hides(f, own) for f in [*BENT.values(), *STRAIGHT.values()]) and all(hides(f, some) for f in STRAIGHT.values()) and not any(hides(f, some) for f in BENT.values()),
      f"on {len(own)} tables of own readings all {len(BENT)} bent and {len(STRAIGHT)} straight pulls hide their order; on {len(some)} other tables only the straight ones do")

# O3: own readings are the tables whose little squares close, among all 3 by 2 tables of 0, 1, 2 (counting by threes).
N = 3
small = list(itertools.product(range(N), repeat=6))
sums = {tuple((x[i] + y[j]) % N for i in range(3) for j in range(2)) for x in itertools.product(range(N), repeat=3) for y in itertools.product(range(N), repeat=2)}
level = {t for t in small if len({(t[2 * i] - t[2 * i + 1]) % N for i in range(3)}) == 1}
check("O3 which tables these are", sums == level and len(level) < len(small), f"of {len(small)} tables, {len(level)} come from own readings, and they are the ones on which a gap here is the same on every far page")

# O4: every pull on two gaps, counting by threes. Which hide their order with one tied step?
GAPS = [(d, e) for d in range(N) for e in range(N)]
PULLS = list(itertools.product(range(N), repeat=9))
FLAT = {tuple((q + n * d + m * e) % N for d, e in GAPS) for q in range(N) for n in range(N) for m in range(N)}
def ticks(p): return lambda w: (2 * w[1] - w[0] + p[(w[2] - w[1]) % N * N + (w[3] - w[1]) % N]) % N
def tied(x, y, near, far): return [[x[i] + y[j] + (i == near and j == far) for j in range(4)] for i in range(4)]
FEW = [tied((0, 0, d, e), (0, 0, 0, 0), near, 0) for d, e in GAPS for near in (1, 2, 3)]
passed = [p for p in PULLS if all(here_first(ticks(p), t) == there_first(ticks(p), t) for t in FEW)]
MORE = [tied(x, y, near, far) for x in list(itertools.product(range(N), repeat=4))[::4] for y in list(itertools.product(range(N), repeat=4))[::5] for near in range(4) for far in range(4)]
check("O4 one tied step is enough", set(passed) == FLAT and all(here_first(ticks(p), t) == there_first(ticks(p), t) for p in passed for t in MORE),
      f"of all {len(PULLS)} pulls, {len(passed)} hide their order with one tied step, and they are the {len(FLAT)} straight ones")

# O8: two of the three places aren't enough. A bent pull for each pair of places, on whole numbers, against four far clocks; and the count over every pull, by threes.
PLACES = {1: "now", 2: "left", 3: "right"}
TWO = {(2, 3): lambda a, b: a * b, (1, 2): lambda a, b: b * (a - b), (1, 3): lambda a, b: a * (b - a)}
FAR = [lambda a, b: 0, lambda a, b: 2 * a - b, lambda a, b: a * a * b]
ROWS = [list(c) for c in itertools.product((-2, 0, 1, 3), repeat=4)]
def hides_at(near, pull, there):
    here, far = tick(pull), tick(there)
    for x, y in itertools.product(ROWS[::5], ROWS[::9]):
        t = tied(x, y, near, 0)
        if here([far(t[i]) for i in range(4)]) != far([here([t[i][j] for i in range(4)]) for j in range(4)]): return False
    return True
slips = all([near for near in (1, 2, 3) if hides_at(near, pull, there)] == list(two) for two, pull in TWO.items() for there in FAR + [pull])
count = {two: sum(all(here_first(ticks(p), t) == there_first(ticks(p), t) for t in [tied((0, 0, d, e), (0, 0, 0, 0), near, 0) for d, e in GAPS for near in two]) for p in PULLS) for two in TWO}
check("O8 two places are not enough", slips and all(n > len(FLAT) for n in count.values()),
      "with the step at only two of the three places a bent pull passes and fails at the third, against a coasting, a straight and a bent far clock and against its own copy; by threes, "
      + ", ".join(f"{' and '.join(PLACES[i] for i in two)} let {n} pulls through" for two, n in sorted(count.items())) + f", not {len(FLAT)}")

# O5: the same for steps on arrows with two parts.
ARROWS = GAPS
STEPS = PULLS
at = lambda f, w: f[w[0] % N * N + w[1] % N]
def trades(f, tables): return all(at(f, (a[0] + b[0], a[1] + b[1])) == (at(f, a) + at(f, b)) % N for a, b in tables)
own_arrows = [([u * s for u in x], [u * t for u in x]) for x in ARROWS for s in range(N) for t in range(N)]
one_tie = [([u * s + (i == near and far == 0) for i, u in enumerate(x)], [u * t + (i == near and far == 1) for i, u in enumerate(x)]) for x in ARROWS for s in range(N) for t in range(N) for near in (0, 1) for far in (0, 1)]
scale = [f for f in STEPS if all(at(f, (c * u, c * v)) == c * at(f, (u, v)) % N for c in range(N) for u, v in ARROWS)]
LINES = {tuple((n * u + m * v) % N for u, v in ARROWS) for n in range(N) for m in range(N)}
adding = {f for f in STEPS if trades(f, one_tie)}
check("O5 arrows", all(trades(f, own_arrows) for f in scale) and len(scale) > len(LINES) and adding == LINES,
      f"{len(scale)} steps don't care how long the arrow is, and all of them hide their order on own arrows, {len(scale) - len(LINES)} bent ones too; with one tied step {len(adding)} of all {len(STEPS)} are left, the {len(LINES)} that add")

# O6: many runs. Each run holds its own readings, matched between the clocks as you like. Counts hide the order for any pull; the pull of the average is another matter.
runs = [((0, 0, 0, 0), (0, 0, 1, 1)), ((0, 0, 2, 0), (0, 1, 0, 2)), ((0, 0, 4, 3), (1, 0, 2, 0))]
square, line = tick(BENT["square"]), tick(lambda d, e: 3 * d - e)
def counts(step, order): return sorted((log["here", 4], log["there", 4]) for x, y in runs for log in [grow(step, step, x, y, order)])
either = [[(p, r) for p in ("here", "there") for r in range(4)] + last for last in ([("here", 4), ("there", 4)], [("there", 4), ("here", 4)])]
total = [sum(x[i] for x, _ in runs) for i in range(4)]
average = [t // 3 for t in total]
check("O6 counting over runs", counts(square, either[0]) == counts(square, either[1]) and all(t % 3 == 0 for t in total) and 3 * square(average) != sum(square(x) for x, _ in runs)
      and 3 * line(average) == sum(line(x) for x, _ in runs), "run by run the bent pull hides its order, matched clocks or not; but its pull on the average reading isn't the average of its pulls, and a straight one's is")

# O7: the circle. Write the shared table's own last entry as one event, from whichever row is finished.
crossed = [[0, 0, 0, 0], [0, 0, 0, 0], [0, 1, 1, 1], [0, 0, 0, 0]]
s = tick(BENT["square"])
check("O7 the joint last entry", here_first(s, crossed) != there_first(s, crossed) and here_first(line, crossed) == there_first(line, crossed),
      f"written along the rows it is {here_first(s, crossed)}, along the columns {there_first(s, crossed)}, for the bent pull; calling it one number is what was to be shown")

out.append(f"{sum(results.values())}/{len(results)} pass")
if __name__ == "__main__":
    print("\n".join(out))
    json.dump(results, open(os.path.join(HERE, "results.json"), "w"), indent=1)
