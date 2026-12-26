"""3.3.3.4.24: what one far step leaves of a rule: fixed shares, and a rest only where the weights make one whole. Whole numbers only."""
import itertools, json, os, random

HERE = os.path.dirname(os.path.abspath(__file__))
random.seed(1)
out, results = [], {}


def check(name, ok, note):
    results[name] = bool(ok)
    out.append(f"{'PASS' if ok else 'MISS'}  {name}: {note}")


# Every rule that reads one number, on the numbers 0 to 4, counting by fives.
N = 5
RULES = list(itertools.product(range(N), repeat=N))
LINES = {f for f in RULES if all(f[x] == (f[0] + x * (f[1] - f[0])) % N for x in range(N))}


def trades(f, weights):
    pages = itertools.product(range(N), repeat=len(weights))
    return all(f[sum(w * p for w, p in zip(weights, page)) % N] == sum(w * f[p] for w, p in zip(weights, page)) % N for page in pages)


def left(weights): return {f for f in RULES if trades(f, weights)}


coast, add, three = left((2, -1)), left((1, 1)), left((1, 1, -1))
check("W1 the far clock coasts", coast == LINES, f"weights 2 and -1, total 1: of {len(RULES)} rules, {len(coast)} trade places, and they are the {len(LINES)} straight lines, any rest")
check("W2 two pages added", add == {f for f in LINES if f[0] == 0}, f"weights 1 and 1, total 2: {len(add)} trade places, the straight lines with no rest")
check("W3 three pages", three == LINES, f"weights 1, 1 and -1, total 1: {len(three)} trade places, the straight lines with any rest again")
one, flip = left((1,)), left((-1,))
check("W4 one page is not enough", len(one) == len(RULES) and flip - LINES, f"with one far page of weight 1 every rule trades places; with weight -1, {len(flip)} do and {len(flip - LINES)} of them are bent; so two weights have to count")

# The far strand takes the mirror inside its cell: page 0 becomes c*u + s*v, page 1 becomes s*u - c*v. Counting by primes.
bad = []
for p in (3, 5, 7):
    rules = list(itertools.product(range(p), repeat=p)) if p < 7 else [tuple((q + n * x) % p for x in range(p)) for q in range(p) for n in range(p)]
    for c, s in itertools.product(range(1, p), repeat=2):
        hides = [f for f in rules if all(f[(c * u + s * v) % p] == (c * f[u] + s * f[v]) % p and f[(s * u - c * v) % p] == (s * f[u] - c * f[v]) % p for u in range(p) for v in range(p))]
        bad += [(p, c, s, f) for f in hides if f[0] or any(f[x] != x * f[1] % p for x in range(p))]
check("W5 a far mirror", not bad, "a far strand that keeps some and passes some on leaves shares and no rest, for every strength counting by 3 and 5 (all rules) and by 7 (straight lines)")

# The clock, whole numbers: rest plus shares hides; the same clock with a bent pull shows.
def clock(pull): return lambda b, x, l, r: 2 * x - b + pull(l - x, r - x)
def hides(step, tables): return all(step(*[step(*row) for row in t]) == step(*[step(*col) for col in zip(*t)]) for t in tables)
tables = [[[random.randrange(-9, 10) for _ in range(4)] for _ in range(4)] for _ in range(300)]
flat = all(hides(clock(lambda d, e, q=q, n=n, m=m: q + n * d + m * e), tables) for q in (-3, 0, 5) for n in (-1, 0, 2) for m in (0, 1, 3))
bent = [hides(clock(f), tables) for f in (lambda d, e: d ** 3, lambda d, e: d * e, lambda d, e: d % 2, lambda d, e: abs(d))]
check("W6 the whole clock", flat and not any(bent), "27 pulls of a rest plus shares hide the order on 300 tables; cube, product of the gaps, odd or even and size don't")

out.append(f"{sum(results.values())}/{len(results)} pass")
print("\n".join(out))
json.dump(results, open(os.path.join(HERE, "results.json"), "w"), indent=1)
