"""3.4.2.2: the tick is a balance of pushes. The refraction test, the two misses, and the Lean statements tried from their plain words.
Whole numbers and fractions; the comparison with least time uses 60 digits, and the arrows over a whole surface ordinary computer numbers."""
import cmath, json, math, os, random
from fractions import Fraction as F
from itertools import product
from mpmath import mp, mpf, sqrt as root

HERE = os.path.dirname(os.path.abspath(__file__))
mp.dps = 60
rng = random.Random(342)
out, results = [], {}


def check(name, ok, note):
    results[name] = bool(ok)
    out.append(f"{'PASS' if ok else 'MISS'}  {name}: {note}")


# B1. Light from (0, 3) in air to (7, -4) in water, a step costs 3 and 4. Crossing at x: legs 3*sqrt(9 + x^2), 4*sqrt(16 + (7 - x)^2). Compared exactly.
def costs_more_than(limit, x):
    a, b = 9 * (9 + x * x), 16 * (16 + (7 - x) ** 2)
    rest = limit * limit - a - b
    return rest < 0 or 4 * a * b > rest * rest
others = [F(n, 20) for n in range(-200, 341) if n != 80]
def push_along(price, deep, along):
    leg = math.isqrt(deep * deep + along * along)
    assert leg * leg == deep * deep + along * along
    return F(price * along, leg)
before, after = push_along(3, 3, 4), push_along(4, 4, 7 - 4)
check("B1 the angle of refracted light", before == after and all(costs_more_than(35, x) for x in others),
      f"crossing at 4: push along the surface {before} before and {after} after, cost 35; {len(others)} other crossings all cost more")


# B2. The crossing where the pushes match, and the crossing of least cost, worked out separately.
def halve(f, lo, hi):
    for _ in range(190):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(mid) < 0 else (lo, mid)
    return lo
def least(f, lo, hi):
    g = (root(5) - 1) / 2
    for _ in range(140):
        u, v = hi - g * (hi - lo), lo + g * (hi - lo)
        lo, hi = (lo, v) if f(u) < f(v) else (u, hi)
    return lo
apart = mpf(0)
for _ in range(60):
    n1, a, n2, b, way = (mpf(rng.randint(1, 40)) for _ in range(5))
    push = lambda x: n1 * x / root(a * a + x * x) - n2 * (way - x) / root(b * b + (way - x) ** 2)
    cost = lambda x: n1 * root(a * a + x * x) + n2 * root(b * b + (way - x) ** 2)
    apart = max(apart, abs(halve(push, mpf(0), way) - least(cost, mpf(0), way)))
check("B2 matching pushes and least cost", apart < mpf(10) ** -25, "60 surfaces drawn at random: the same crossing, to 25 digits")


# B3. Three mirrors through (0, 3), lamps at (-4, 0) and (4, 0). Is the way round longer, equal or shorter than 10? Exactly.
def longer(x, y):
    a, b = (x + 4) ** 2 + y * y, (x - 4) ** 2 + y * y
    rest = 100 - a - b
    return 1 if rest < 0 else (4 * a * b > rest * rest) - (4 * a * b < rest * rest)
ts = [F(n, 40) for n in range(-12, 13) if n]
flat = {longer(8 * t, F(3)) for t in ts}
oval = {longer(10 * t / (1 + t * t), 3 * (1 - t * t) / (1 + t * t)) for t in ts}
tight = {longer(8 * t / (1 + t * t), -1 + 4 * (1 - t * t) / (1 + t * t)) for t in ts}
check("B3 three mirrors, one balance", (flat, oval, tight) == ({1}, {0}, {-1}), "one flat, one oval, one tight, each level where they touch and the same on both sides, so the angles are equal; the route is the shortest nearby on the flat one, one of many equal ones on the oval, the longest nearby on the tight one")

# B4, B5. The two misses.
square = lambda g: g * g
def felt(cost, x, e):  # what the cost says about event e: a step up against a step down
    step = lambda by: cost([v + by * (k == e) for k, v in enumerate(x)])
    return step(1) - step(-1)
first, second = lambda x: square(x[1] - x[0]), lambda x: square(x[2] - x[1])
path = [0, 1, 4]
left_over = felt(lambda x: first(x) + second(x), path, 1)
check("B4 miss: balance on each leg", felt(first, path, 0) + felt(first, path, 1) == 0 == felt(second, path, 1) + felt(second, path, 2) and left_over != 0,
      f"legs of 1 and 3, gap squared, a step up against a step down: each leg's two ends cancel, and {abs(left_over)} is left over at the event between them, toward the longer leg")
total = lambda gaps: sum(map(square, gaps))
near = [(0 + by, 1 - by, 2) for by in (1, -1)] + [(0, 1 + by, 2 - by) for by in (1, -1)]
check("B5 miss: no single event can do better", all(total(g) >= total((0, 1, 2)) for g in near) and total((1, 1, 1)) < total((0, 1, 2)), "gaps 0, 1, 2: moving one event by a step never costs less, yet 1, 1, 1 costs 3 and not 5")


# B6. The tick on nets drawn at random, with the action written out as in the text: steps squared less stretches squared, or both counted in halves.
CLOCKS, MOMENTS = 4, 5
half = lambda d: d * (d + 1) // 2
def action(x, links, count):
    steps = sum(count(x[t + 1][j] - x[t][j]) for t in range(MOMENTS - 1) for j in range(CLOCKS))
    return steps - sum(w * count(x[t][j] - x[t][i]) for t in range(MOMENTS) for i, j, w in links)
def pull(x, links, j): return sum(w * ((x[b] - x[a]) if j == a else (x[a] - x[b]) if j == b else 0) for a, b, w in links)
def grid(f): return [[f(t, j) for j in range(CLOCKS)] for t in range(MOMENTS)]
def draw(links, keep):
    x = grid(lambda t, j: rng.randint(-5, 5))
    if keep:
        for t in range(1, MOMENTS - 1):
            x[t + 1] = [2 * x[t][j] - x[t - 1][j] + pull(x[t], links, j) for j in range(CLOCKS)]
    return x
def moved(x, h, by): return grid(lambda t, j: x[t][j] + by * h[t][j])
mirror = own = apart = told = 0
ROUNDS = 300
for _ in range(ROUNDS):
    links = [(i, j, rng.randint(-2, 3)) if rng.random() < .5 else (j, i, rng.randint(-2, 3)) for i in range(CLOCKS) for j in range(i)]
    h = grid(lambda t, j: rng.randint(-4, 4) if 0 < t < MOMENTS - 1 else 0)
    x = draw(links, True)
    mirror += action(moved(x, h, 1), links, square) == action(moved(x, h, -1), links, square)
    own += action(moved(x, h, 1), links, half) == action(x, links, half) + action(h, links, half)
    y = draw(links, False)
    t, j = rng.randint(1, MOMENTS - 2), rng.randrange(CLOCKS)
    unit = grid(lambda s, i: int((s, i) == (t, j)))
    miss = y[t + 1][j] - 2 * y[t][j] + y[t - 1][j] - pull(y[t], links, j)
    told += action(moved(y, unit, 1), links, square) - action(moved(y, unit, -1), links, square) == -4 * miss
    apart += action(moved(y, unit, 1), links, half) - action(y, links, half) - action(unit, links, half) == -miss
check("B6 the tick on nets drawn at random", mirror == own == apart == told == ROUNDS,
      f"{ROUNDS} nets of four clocks over five moments: with the tick kept, any change and its opposite cost the same in squares, and any change costs its own action in halves, each link listed in either direction; "
      "with a miss, the difference is minus four times the miss, or minus the miss")


# B7. Can one number stand behind the pushes? The push on a clock is counted from its tick. Two inner events are each moved by a step, in both orders. One number has to give the same whichever goes first.
# Apart from that: where mass times pull is equal at both ends, an action written out as in the text has to change by those pushes.
def pushed(x, w, mass, t, j):  # mass times what the tick misses at clock j, moment t
    return mass[j] * (x[t + 1][j] - 2 * x[t][j] + x[t - 1][j] - sum(w[j][i] * (x[t][i] - x[t][j]) for i in range(CLOCKS)))
def step(x, e): return grid(lambda t, j: x[t][j] + ((t, j) == e))
inner = [(t, j) for t in range(1, MOMENTS - 1) for j in range(CLOCKS)]
def order_shows(x, w, mass):  # what a step costs by itself is the same in both orders, so only the pushes are compared
    here = {e: pushed(x, w, mass, *e) for e in inner}
    after_step = {e: step(x, e) for e in inner}
    return any(here[e] + pushed(after_step[e], w, mass, *f) != here[f] + pushed(after_step[f], w, mass, *e) for e in inner for f in inner if e < f)
def weighed(x, w, mass):
    steps = sum(mass[j] * square(x[t + 1][j] - x[t][j]) for t in range(MOMENTS - 1) for j in range(CLOCKS))
    return steps - sum(mass[i] * w[i][j] * square(x[t][j] - x[t][i]) for t in range(MOMENTS) for i in range(CLOCKS) for j in range(i))
agree = written = 0
seen = {True: 0, False: 0}
for n in range(ROUNDS):
    mass = [rng.randint(1, 3) for _ in range(CLOCKS)]
    tie = [[rng.randint(-2, 2) for _ in range(CLOCKS)] for _ in range(CLOCKS)]
    w = [[0 if i == j else tie[max(i, j)][min(i, j)] * mass[j] for j in range(CLOCKS)] for i in range(CLOCKS)]
    if n % 2:  # half of the nets: one pull is changed at one end only
        i, j = rng.sample(range(CLOCKS), 2)
        w[i][j] += rng.choice((-2, -1, 1, 2))
    equal = all(mass[i] * w[i][j] == mass[j] * w[j][i] for i in range(CLOCKS) for j in range(CLOCKS))
    seen[equal] += 1
    x = draw([], False)
    agree += equal != order_shows(x, w, mass)
    if equal:
        nothing = grid(lambda t, j: 0)
        written += all(weighed(step(x, e), w, mass) - weighed(x, w, mass) == weighed(step(nothing, e), w, mass) - 2 * pushed(x, w, mass, *e) for e in inner)
check("B7 an action only for returned pushes", agree == ROUNDS and written == seen[True] and min(seen.values()) > ROUNDS // 4,
      f"{ROUNDS} nets of four clocks with masses, drawn at random, {seen[False]} with a pull that isn't returned: moving two events in both orders gives the same exactly on the other {seen[True]}, where mass times pull is equal at both ends, "
      "and there the action written out changes by the pushes of the ticks")


# B8. When balanced is least: a clock tied to a still partner with strength one, its ends held.
def costs(legs):
    return {(q > 0) - (q < 0) for h in product(range(-3, 4), repeat=legs - 1) if any(h) for y in [(0, *h, 0)] for q in [sum((y[k + 1] - y[k]) ** 2 for k in range(legs)) - sum(v * v for v in h)]}
y = [0, 1]
while len(y) < 14: y.append(2 * y[-1] - y[-2] + (0 - y[-1]))
comes_round = next(n for n in range(1, 13) if y[n:n + 2] == y[:2])
check("B8 balanced, and when least", comes_round == 6 and (costs(2), costs(3), costs(4)) == ({1}, {0, 1}, {-1, 0, 1}), "a clock that swings against a still partner comes round after 6 ticks; with changes of up to 3 tried, over 2 ticks the balanced run is least, over 3 it ties, over 4 some changes cost less")

# B9. Arrows, counted in whole numbers modulo a prime, where a number u goes round after N turns.
def rounds():
    for places, p in ((12, 13), (30, 31), (28, 29), (40, 41)):
        root_of_one = next(g for g in range(2, p) if len({pow(g, k, p) for k in range(p - 1)}) == p - 1)
        yield places, p, pow(root_of_one, (p - 1) // places, p)
on_the_whole = matched = True
for places, p, u in rounds():
    for _ in range(100):
        A = [rng.randint(0, 10 ** 6) for _ in range(places)]
        on_the_whole &= sum(pow(u, A[b] % places, p) * (pow(u, (A[(b + 1) % places] - A[b]) % places, p) - 1) for b in range(places)) % p == 0
    for push in range(-places, places + 1):
        s = sum(pow(u, push * b % places, p) for b in range(places)) % p
        matched &= s == (places % p if push % places == 0 else 0)
# The same with the action of a net, in halves, each leg listed in any direction. One event is moved round the places, and its push is added up from its legs. The sum has to close:
# after all the places, and after a triangle of them. For an odd number of places the first gives the second.
def on_a_net(places, p, u, both_ways=False):
    legs = [(a, b, rng.randint(-3, 3)) for a in range(5) for b in range(5) if a != b and rng.random() < .5]
    if both_ways: legs += [(b, a, w) for a, b, w in legs]
    x = [rng.randint(-6, 6) for _ in range(5)]
    costs_of = lambda x: sum(w * half(x[b] - x[a]) for a, b, w in legs)
    e = rng.randrange(5)
    alone = costs_of([int(k == e) for k in range(5)])
    turn, all_in = (lambda a: pow(u, a % (p - 1), p)), 0
    for b in range(places):
        y = [v + b * (k == e) for k, v in enumerate(x)]
        push = sum(w * (y[q] - y[a]) for a, q, w in legs if a == e) + sum(w * (y[a] - y[q]) for a, q, w in legs if q == e)
        all_in += turn(costs_of(y)) * (turn(alone - push) - 1)
    return all_in % p == 0
closing = [(15, 31, 1), (21, 43, 1), (12, 13, 2), (28, 29, 2)]  # places, prime, and by how much the turn is quickened so that a triangle of places closes too
def turn_of(places, p): return pow(next(g for g in range(2, p) if len({pow(g, k, p) for k in range(p - 1)}) == p - 1), (p - 1) // places, p)
on_nets = all(on_a_net(places, p, pow(turn_of(places, p), quick, p)) for places, p, quick in closing for _ in range(100))
needed = not all(on_a_net(12, 13, turn_of(12, 13)) for _ in range(100))
enough = all(on_a_net(places, p, turn_of(places, p), True) for places, p, _ in closing for _ in range(100))  # with every leg counted both ways the first is enough
check("B9 arrows, on the whole sum", on_the_whole and matched and on_nets and needed and enough,
      "on a ring of places, for any action and for that of nets drawn at random: arrow times (turn by the push left over, less one) adds to nought; on a net with legs listed one way and an even number of places it can fail if a triangle of places doesn't close, and with every leg counted both ways it never does; "
      "a steady push along a surface leaves nothing of the arrows unless it is a whole number of turns")

# B10. All crossings of B1 at once, k turns for each unit of cost, faded out far away.
cost = lambda x: 3 * math.hypot(3, x) + 4 * math.hypot(4, 7 - x)
shares = []
for k in (10, 40, 160):
    n = 60000 if k < 100 else 200000
    xs = [-20 + 50 * (j + .5) / n for j in range(n)]
    arrows = [cmath.exp(2j * math.pi * k * (cost(x) - 35)) for x in xs]
    band = 3 / math.sqrt(k * .728)  # .728 is how much the cost bends at the crossing: 3*9/125 + 4*16/125
    whole = sum(z * math.exp(-((x - 4) / 8) ** 4) for z, x in zip(arrows, xs))
    core = sum(z * math.exp(-((x - 4) / band) ** 4) for z, x in zip(arrows, xs))
    shares.append((k, band, abs(core - whole) / abs(whole)))
check("B10 arrows over all crossings", all(s < .02 for _, _, s in shares), "the crossings near the balanced one carry the sum: " + ", ".join(f"at {k} turns a unit those within {b:.2f}" for k, b, _ in shares))

text = "\n".join(out) + f"\n{sum(results.values())}/{len(results)} pass\n"
print(text, end="")
open(os.path.join(HERE, "checks_output.txt"), "w").write(text)
json.dump(results, open(os.path.join(HERE, "results.json"), "w"), indent=1)
raise SystemExit(not all(results.values()))
