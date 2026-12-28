"""3.3.3.4.36: one shared action, and which pulls hide their order on it. Whole numbers only."""
import json, math, os, random

HERE = os.path.dirname(os.path.abspath(__file__))
out, results = [], {}


def check(name, ok, note):
    results[name] = bool(ok)
    out.append(f"{'PASS' if ok else 'MISS'}  {name}: {note}")


def tick(pull): return lambda w: 2 * w[1] - w[0] + pull(w[2] - w[1], w[3] - w[1])
def here_first(step, table): return step([step([table[i][j] for i in range(4)]) for j in range(4)])
def there_first(step, table): return step([step(table[i]) for i in range(4)])
def shared(S, a, a2, b, b2): return S(a2, b2) - S(a, b2) - S(a2, b) + S(a, b)


rng = random.Random(36)
SPAN = range(-6, 7)
walk = [0]  # A curve whose push changes by 2, 3, 2, 3, ... from step to step, so that no two neighbouring steps share a single one.
push = 0
for step in range(60):
    push += 2 + step % 2
    walk.append(walk[-1] + push)
ACTIONS = {
    "straight": lambda x, y: 3 * (x - y) + 1,
    "square of the gap": lambda x, y: (x - y) ** 2,
    "cube of the gap": lambda x, y: (x - y) ** 3,
    "triangle numbers of the gap": lambda x, y: (x - y) * (x - y + 1) // 2,
    "only when level": lambda x, y: int(x == y),
    "push changing by 2 and by 3": lambda x, y: walk[x - y + 20],
    "product, not by the gap": lambda x, y: 4 * x * y,
}
PULLS = {
    "straight": lambda d, e: 5 - 2 * d + 3 * e,
    "odd or even": lambda d, e: d % 2,
    "straight and odd or even": lambda d, e: 2 * d - e + (d + e) % 2,
    "in threes": lambda d, e: (d - e) % 3,
    "in fours": lambda d, e: e % 4,
    "in sixes": lambda d, e: d % 6,
    "half, rounded down": lambda d, e: d // 2,
    "square": lambda d, e: d * d,
    "product": lambda d, e: d * e,
    "size": lambda d, e: abs(d) - abs(e),
}
# Every shared step is a sum of those between neighbouring places, so their common measure is the measure of all.
measure = {name: math.gcd(*(shared(S, a, a + 1, b, b + 1) for a in SPAN for b in SPAN)) for name, S in ACTIONS.items()}

# A1: one action is a part for each side and one shared step.
anyhow = {(x, y): rng.randrange(-50, 51) for x in range(6) for y in range(6)}
squares = [tuple(rng.randrange(6) for _ in range(4)) for _ in range(400)]
S = lambda x, y: anyhow[x, y]
four = lambda a, a2, b, b2, gone: all(S(a2 if p else a, b2 if q else b) == S(a, b) + p * (S(a2, b) - S(a, b)) + q * (S(a, b2) - S(a, b)) + p * q * shared(S, a, a2, b, b2) * gone for p in (0, 1) for q in (0, 1))
check("A1 a part for each side and one shared step", all(four(*s, 1) for s in squares) and not all(four(*s, 0) for s in squares), f"{len(squares)} squares of an action drawn at random; without the shared step it fails")

# A2: by the gap the pushes are equal and opposite.
def opposite(S): return all(S(x + s, y) - S(x, y) + S(x + s, y + s) - S(x + s, y) == 0 for x in SPAN for y in SPAN for s in (1, 2))
by_gap = [n for n in ACTIONS if "not by the gap" not in n]
check("A2 equal and opposite", all(opposite(ACTIONS[n]) for n in by_gap) and not opposite(ACTIONS["product, not by the gap"]), f"{len(by_gap)} actions by the gap have equal and opposite pushes; the one that isn't by the gap doesn't")


# A3: which pulls hide their order on which action.
def tables(S, many=400):
    draw = lambda: [rng.choice(SPAN) for _ in range(4)]
    for _ in range(many):
        x, y, a, b = [rng.randrange(-9, 10) for _ in range(4)], [rng.randrange(-9, 10) for _ in range(4)], draw(), draw()
        yield [[x[i] + y[j] + S(a[i], b[j]) for j in range(4)] for i in range(4)]


passes = {}
for name, S in ACTIONS.items():
    drawn = list(tables(S))
    passes[name] = [p for p, pull in PULLS.items() if all(here_first(tick(pull), t) == there_first(tick(pull), t) for t in drawn)]
straight_only, everything = ["straight"], list(PULLS)
expected = {
    "straight": everything,
    "square of the gap": ["straight", "odd or even", "straight and odd or even"],
    "cube of the gap": ["straight", "odd or even", "straight and odd or even", "in threes", "in sixes"],
    "triangle numbers of the gap": straight_only, "only when level": straight_only, "push changing by 2 and by 3": straight_only,
    "product, not by the gap": ["straight", "odd or even", "straight and odd or even", "in fours", "half, rounded down"],
}
check("A3 the common measure of the shared steps decides", passes == expected and [measure[n] for n in ACTIONS] == [0, 2, 6, 1, 1, 1, 4],
      "; ".join(f"{n} (measure {measure[n]}): {'all pulls' if len(p) == len(PULLS) else ', '.join(p)}" for n, p in passes.items()))
check("A4 straight in strides isn't enough", "half, rounded down" not in passes["square of the gap"] and all(PULLS["half, rounded down"](d + 2 * k, 0) == d // 2 + k for d in SPAN for k in SPAN),
      "half the gap, rounded down, is straight in strides of two, and still shows its order on the square of the gap")

# A5: the same shared step ties arrows. Whole complex numbers as pairs; e(n) = turn^n.
mul = lambda u, v: (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0])
minus = lambda u, v: (u[0] - v[0], u[1] - v[1])
def prod(*us):
    p = (1, 0)
    for u in us: p = mul(p, u)
    return p


HALF, QUARTER = [(1, 0), (-1, 0)], [(1, 0), (0, 1), (-1, 0), (0, -1)]
def tied(S, turns, square, f, g):
    a, a2, b, b2 = square
    e = lambda n: turns[n % len(turns)]
    M = lambda p, q: prod(f[p], g[q], e(S(a2 if p else a, b2 if q else b)))
    tie = minus(mul(M(0, 0), M(1, 1)), mul(M(0, 1), M(1, 0)))
    formula = prod(f[0], f[1], g[0], g[1], e(S(a2, b)), e(S(a, b2)), minus(e(shared(S, a, a2, b, b2)), (1, 0)))
    return tie, tie == formula


arrows = lambda: [(rng.randrange(1, 6), rng.randrange(-5, 6)) for _ in range(2)]
ok, ties = True, {}
for name, S in ACTIONS.items():
    for label, turns in (("half", HALF), ("quarter", QUARTER)):
        found = [tied(S, turns, [rng.choice(SPAN) for _ in range(4)], arrows(), arrows()) for _ in range(300)]
        ok &= all(right for _, right in found)
        ties[name, label] = any(t != (0, 0) for t, _ in found)
check("A5 the shared step ties arrows", ok and all(ties[n, "half"] == (measure[n] % 2 != 0) and ties[n, "quarter"] == (measure[n] % 4 != 0) for n in ACTIONS),
      "300 squares for each action, with a half and a quarter turn for each step of action: the tie is the formula's, and there is none anywhere exactly when every shared step is a whole number of turns")

# A6: a line of clocks that pull on their neighbours, as a balance of pushes. A step in time counts for, a stretch between neighbours against.
def total(count, x, left=1, right=1):
    steps = sum(count(x[t + 1][i] - x[t][i]) for t in range(2) for i in range(5))
    return steps - sum((left if i == 1 else right if i == 2 else 1) * count(x[t][i + 1] - x[t][i]) for t in range(3) for i in range(4))


def push(count, x, **strengths):  # Twice the push on the middle reading: a step up less a step down.
    moved = lambda by: [[v + by * (t == 1 and i == 2) for i, v in enumerate(row)] for t, row in enumerate(x)]
    return total(count, moved(1), **strengths) - total(count, moved(-1), **strengths)


def missed(x, left=1, right=1):  # By how much the middle reading misses its tick.
    return x[2][2] - (2 * x[1][2] - x[0][2] + left * (x[1][1] - x[1][2]) + right * (x[1][3] - x[1][2]))


half, whole = (lambda d: d * (d + 1) // 2), (lambda d: d * d)
runs = [[[rng.randrange(-9, 10) for _ in range(5)] for _ in range(3)] for _ in range(500)]
fits = all(push(half, x) == -2 * missed(x) and push(whole, x) == -4 * missed(x) for x in runs)
uneven = all(push(half, x, left=1, right=2) == -2 * missed(x, 1, 2) for x in runs)
check("A6 the tick as a balance of pushes", fits and not uneven and shared(lambda x, y: -half(x - y), 0, 1, 0, 1) == 1 and shared(lambda x, y: -whole(x - y), 0, 1, 0, 1) == 2,
      f"{len(runs)} runs of five clocks in a line, each link of strength one: squares and triangle numbers give the same balance, which is the tick; neighbours share two steps with the one, a single step with the other; with links of two strengths the triangle numbers no longer fit")

# A7: the condition of step 6, tried before its proof. Every shared step is a multiple of g; then a one-gap pull has to be straight in strides of g, by amounts that are strides too.
def hides(pull, g, many=200):
    for _ in range(many):
        x, y = [rng.randrange(-9, 10) for _ in range(4)], [rng.randrange(-9, 10) for _ in range(4)]
        table = [[x[i] + y[j] + g * rng.randrange(-3, 4) for j in range(4)] for i in range(4)]
        if here_first(tick(pull), table) != there_first(tick(pull), table): return False
    return True


def straight_in_strides(pull, c): return all(pull(d + c, 0) + pull(d - c, 0) == 2 * pull(d, 0) for d in range(-24, 25))
def strides_too(pull, g): return all(straight_in_strides(pull, pull(d + g, 0) - pull(d, 0)) for d in range(g))
def drawn_pull(g):  # Straight in strides of g: from each place within g it changes by its own amount for each stride.
    amounts = [rng.randrange(-6, 7) for _ in range(g)] if rng.random() < 0.5 else [g * rng.randrange(-2, 3) for _ in range(g)]
    level = [0] + [rng.randrange(-5, 6) for _ in range(g - 1)]
    return lambda d, e: amounts[d % g] * (d // g) + level[d % g]


agree, said = True, {}
for g in (2, 3, 4, 6):
    drawn = [drawn_pull(g) for _ in range(300)]
    agree &= all(straight_in_strides(p, g) for p in drawn) and all(hides(p, g) == strides_too(p, g) for p in drawn)
    said[g] = sum(strides_too(p, g) for p in drawn)
thrice_where_odd, rounded = (lambda d, e: d if d % 2 == 0 else 3 * d), PULLS["half, rounded down"]
check("A7 the strides and the amounts", agree and all(30 < n < 270 for n in said.values()) and hides(thrice_where_odd, 2) and strides_too(thrice_where_odd, 2)
      and (hides(rounded, 2), strides_too(rounded, 2), hides(rounded, 4), strides_too(rounded, 4)) == (False, False, True, True),
      "300 pulls straight in strides, drawn at random for each of the measures 2, 3, 4 and 6: the ones that hide their order are the ones that change by strides in which they are straight; some do and some don't")

out.append(f"{sum(results.values())}/{len(results)} pass")
if __name__ == "__main__":
    print("\n".join(out))
    json.dump(results, open(os.path.join(HERE, "results.json"), "w"), indent=1)
    raise SystemExit(not all(results.values()))
