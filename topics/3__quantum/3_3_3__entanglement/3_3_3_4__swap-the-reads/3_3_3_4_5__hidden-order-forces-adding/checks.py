"""3.3.3.4.5: rules tried one by one. Two events on a table of far branches, written in both orders, and only the sizes looked at. Whole numbers only."""
import json, os, random
from fractions import Fraction as F
from itertools import product

here = os.path.dirname(os.path.abspath(__file__)); n_pass = total = 0
def check(name, ok, info=""):
    global n_pass, total
    total += 1; n_pass += bool(ok); print(("PASS " if ok else "FAIL ") + name + ("  " + info if info else ""), flush=True)

HAD = ((1, 1), (1, -1))
def far(M, T): return [tuple(sum(m * x[i] for m, x in zip(row, T)) for i in range(len(T[0]))) for row in M]
def near(f, T): return [f(x) for x in T]
def sizes(T): return [abs(c) for x in T for c in x]
def hides(f, tables, M=HAD, read=sizes): return all(read(near(f, far(M, T))) == read(far(M, near(f, T))) for T in tables)

R = range(-5, 6); LINE = [((u,), (v,)) for u in R for v in R]
n = hidden = miss = 0                                                       # a rule is a list of values from -2 to 2, and a times x (plus a bend) beyond
for a, bend in product(range(-2, 3), (0, 1)):
    for vals in product(range(-2, 3), repeat=5):
        f = lambda x: (vals[x[0] + 2] if -2 <= x[0] <= 2 else a * x[0] + bend * (x[0] % 2),)
        h = hides(f, LINE); adds = all(f((u[0] + v[0],))[0] == f(u)[0] + f(v)[0] for u, v in LINE); n += 1; hidden += h; miss += h != adds
check("A1 of all these rules on whole numbers, the ones that hide the order are exactly the ones that add", miss == 0 and hidden, f"{n} rules, {hidden} hide")

random.seed(5); bad = 0; G = [(i, j) for i in range(-3, 4) for j in range(-3, 4)]
for _ in range(200):
    L = [[random.randint(-3, 3) for _ in range(2)] for _ in range(3)]; p = random.choice(G[:24]); d = random.randrange(3)
    good = lambda x: tuple(r[0] * x[0] + r[1] * x[1] for r in L)
    bent = lambda x: tuple(c + (x == p and i == d) for i, c in enumerate(good(x)))
    some = [(u, v) for u in G[::4] for v in G[::3]]; close = [(u, v) for u in G for v in (p, (1, 0), (0, 1))]
    M = [[random.randint(-4, 4) for _ in range(5)] for _ in range(4)]; T = [random.choice(G) for _ in range(5)]
    bad += (not hides(good, some)) + hides(bent, close) + (near(good, far(M, T)) != far(M, near(good, T)))
check("A2 arrows of two numbers into three: a rule that adds hides, and trades places with a far 4 by 5 matrix; change it at one arrow and it shows", bad == 0, "200 rules of each kind")

square = lambda x: (x[0] ** 2,); cube = lambda x: (x[0] ** 3,)
check("A3 times itself shows with a far sum, and hides if far steps only move branches about", not hides(square, LINE) and hides(square, LINE, ((0, 1), (1, 0))))
check("A4 a reading that tells only zero from not zero is too weak: the cube hides from it, and from sizes it doesn't", hides(cube, LINE, read=lambda T: [c != 0 for x in T for c in x]) and not hides(cube, LINE))
three = lambda x: ((x[0] + 1) % 3 - 1,)
def shares(T): t = sum(c * c for x in T for c in x); return [F(c * c, t) if t else 0 for x in T for c in x]
wide = [T + ((w,), (0,)) for T in LINE for w in (1, 2)]; TWICE = ((1, 1, 0, 0), (1, -1, 0, 0), (0, 0, 1, 1), (0, 0, 1, -1))
check("A5 shares instead of sizes: the rest on dividing by 3, read as 0, 1, -1, slips past two branches, and two more branches catch it",
      hides(three, LINE, read=shares) and not hides(three, wide, TWICE, shares) and not hides(three, LINE))
print(f"\n{n_pass}/{total} pass")
json.dump({"rules": n, "hide": hidden, "misses": miss, "pair_rules": 200, "bad": bad}, open(os.path.join(here, "results.json"), "w"), indent=1)
raise SystemExit(n_pass != total)
