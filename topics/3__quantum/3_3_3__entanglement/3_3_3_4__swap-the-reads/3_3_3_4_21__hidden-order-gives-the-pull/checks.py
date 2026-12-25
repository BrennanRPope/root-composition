"""3.3.3.4.21: which steps hide the order from themselves. Whole numbers and fractions only."""
import itertools, json, os, random
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
random.seed(1)
out, results = [], {}


def check(name, ok, note):
    results[name] = bool(ok)
    out.append(f"{'PASS' if ok else 'MISS'}  {name}: {note}")


def table(n, high, low=0):
    return [[random.randrange(low, high) for _ in range(n)] for _ in range(n)]


def hides(step, tables, same=lambda a, b: a == b):
    """The step here, then there, against there, then here."""
    return all(same(step(*[step(*near) for near in t]), step(*[step(*far) for far in zip(*t)])) for t in tables)


# Every pull that keeps its own zero, on the numbers 0, 1, 2: a value for each pair of gaps.
PULLS = list(itertools.product(range(3), repeat=9))
def gaps(q, x, l, r): return q[(l - x) % 3 * 3 + (r - x) % 3]
LINES = {q for q in PULLS if all(q[3 * d + e] == (q[0] + d * (q[3] - q[0]) + e * (q[1] - q[0])) % 3 for d in range(3) for e in range(3))}
small4, small3 = [table(4, 3) for _ in range(400)], [table(3, 3) for _ in range(400)]

tick = [q for q in PULLS if hides(lambda b, x, l, r: (2 * x - b + gaps(q, x, l, r)) % 3, small4)]
check("B1 whole step", set(tick) == LINES, f"of {len(PULLS)} pulls, the step 2*now - before + pull hides the order from itself for {len(tick)}, and they are the {len(LINES)} straight lines")

alone = [q for q in PULLS if hides(lambda x, l, r: gaps(q, x, l, r), small3)]
feels = [q for q in alone if len({q[0], q[3], q[6]}) == 3 or len({q[0], q[1], q[2]}) == 3]
check("B2 pull alone", len(alone) > len(LINES) and set(feels) <= LINES, f"with the pull alone as the step {len(alone)} hide; {len(feels)} of those tell a neighbour's gaps apart, all straight lines; {len(set(alone) - LINES)} of the others are not lines")

two = [table(2, 10, -9) for _ in range(500)]
larger = lambda x, l: max(x, l)
check("B3 own motion", hides(larger, two) and larger(0, 1) - larger(0, 0) != larger(0, 0) - larger(0, -1), "a step that forgets how the cell was moving, 'take the larger of my clock and my neighbour's', hides the order on 500 tables and is bent")

pages = list(itertools.product(range(3), repeat=6))
adding = [q for q in PULLS if all((gaps(q, *[(u + v) % 3 for u, v in zip(t[:3], t[3:])]) ** 2 - (gaps(q, *t[:3]) + gaps(q, *t[3:])) ** 2) % 3 == 0 and (gaps(q, *[(u - v) % 3 for u, v in zip(t[:3], t[3:])]) ** 2 - (gaps(q, *t[:3]) - gaps(q, *t[3:])) ** 2) % 3 == 0 for t in pages)]
check("A1 far sum", set(adding) == {q for q in LINES if q[0] == 0}, f"against a far step that adds, sizes only: {len(adding)} hide, the straight lines with nothing at rest")

big = [table(4, 10, -9) for _ in range(300)]
def step(pull): return lambda b, x, l, r: 2 * x - b + pull(l - x, r - x)
lines = [(random.randrange(-9, 10), random.randrange(-9, 10), random.randrange(-9, 10)) for _ in range(40)]
check("B4 lines hide", all(hides(step(lambda d, e: q + n * d + m * e), big) for q, n, m in lines), "40 straight lines on whole numbers, any rest and strengths: the order never shows on 300 tables")

bent = {"cube": lambda d, e: d ** 3 + e ** 3, "product of the gaps": lambda d, e: d + e + d * e, "odd or even": lambda d, e: (d + e) % 2, "size": lambda d, e: abs(d) + abs(e)}
coasting = [[[0] * 4, [0] * 4, [u, z, z, z], [v, y, y, y]] for u, z, v, y in itertools.product(range(-1, 2), repeat=4)]
check("B5 bent ones show", all(not hides(step(p), coasting) for p in bent.values()), "every bent pull tried (" + ", ".join(bent) + ") shows the order on a table where the far cell only coasts")


def dial(k, g):
    """A dial by its own operation a + b + k*a*b: the value after n steps of g, the composition and the undo."""
    comp, undo = lambda a, b: a + b + k * a * b, lambda a: -a / (1 + k * a)
    def times(a, n): return Fraction(0) if n == 0 else comp(times(a, n - 1), a) if n > 0 else times(undo(a), -n)
    return comp, undo, times


DIALS = [(Fraction(k), Fraction(g)) for k, g in ((0, 1), (1, 1), (2, 3), (-1, 3), (-3, 1), (Fraction(1, 2), -1))]
hide = show = True
for k, g in DIALS:
    comp, undo, times = dial(k, g)
    count = {times(g, n): n for n in range(-9, 10)}
    assert len(count) == 19 and all(times(g, m + n) == comp(times(g, m), times(g, n)) for m in range(-4, 5) for n in range(-4, 5))
    def ticks(pull): return lambda b, x, l, r: comp(comp(x, comp(x, undo(b))), pull(comp(undo(x), l), comp(undo(x), r)))
    built = lambda d, e: comp(times(g, 2), comp(times(d, 3), undo(e)))
    cross = lambda d, e: times(d, count[e])
    here = [[[times(g, n) for n in row] for row in t] for t in ([[0] * 4, [0] * 4, [u, z, z, z], [v, y, y, y]] for u, z, v, y in itertools.product(range(-1, 2), repeat=4))]
    mixed = [[[times(g, n) for n in row] for row in t] for t in (table(4, 3, -2) for _ in range(25))]
    hide &= hides(ticks(built), here + mixed)
    show &= not hides(ticks(cross), here)
names = ", ".join(str(k) for k, _ in DIALS)
check("D1 every dial", hide and show, f"on dials {names}, worked with the dial's own operation: a pull built from the two gaps hides the order, and the product of their counts shows it")

out.append(f"{sum(results.values())}/{len(results)} pass")
print("\n".join(out))
if __name__ == "__main__":
    json.dump(results, open(os.path.join(HERE, "results.json"), "w"), indent=1)
