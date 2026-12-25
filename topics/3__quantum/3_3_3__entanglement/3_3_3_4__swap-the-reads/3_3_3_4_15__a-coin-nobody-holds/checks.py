"""3.3.3.4.15: random growing logs with nothing put in but one record and shares that hang on it. Exact."""
import json, os, random, sys
from fractions import Fraction as F
from itertools import product
at = os.path.dirname(os.path.abspath(__file__)); sys.path.append(os.path.join(at, "..", "3_3_3_4_13__one-record-nothing-reaches"))
from weaving import *
n_pass = total = 0; rng = random.Random(15)
def check(name, ok, info=""):
    global n_pass, total
    total += 1; n_pass += bool(ok); print(("PASS " if ok else "FAIL ") + name + ("  " + info if info else ""), flush=True)
def scale(w): return sum(x * x for x in w[1][0] + w[1][1]) if w[0] == "meet" else w[1][0] ** 2 + w[1][1] ** 2 if w[0] == "turn" else 2 if w[1] is SLANT else 1
def share(h, v):
    s = 1
    for w in h.values(): s *= scale(w)
    return F(sum(n * n for n in v.values()), s)
def table(rule, pick):
    """Every way a log can go, births taken in the order that `pick` picks, with the share of each finished log."""
    out = {}
    def go(h, v):
        ready = [e for e in rule.on if e not in h and all(p in h for p in rule.parents[e]) and rule.word(e, h, dict.fromkeys(rule.on, 0))]
        if not ready: k = tuple(sorted(h.items())); out[k] = out.get(k, 0) + share(h, v); return
        e = pick(ready, h); seen = set()
        for a in (0, 1):
            w = rule.word(e, h, dict.fromkeys(rule.on, a))
            if w in seen: continue
            seen.add(w); nv = act(v, rule.on[e], rule.matrix(w))
            if nv: go({**h, e: w}, nv)
    go({}, {(0,) * rule.n: 1}); return out
same = whole = logs = moved = 0
for k in range(120):
    rule = Rule(rng, 4, 9); salt = rng.random()
    T = [table(rule, lambda r, h: r[0]), table(rule, lambda r, h: r[-1]), table(rule, lambda r, h: random.Random(repr((salt, sorted(h.items())))).choice(r))]
    same += T[0] == T[1] == T[2]; whole += sum(T[0].values()) == 1; logs += len(T[0]); moved += len({frozenset(e for e, _ in l) for l in T[0]}) > 1
check("C1 every finished log has the same share for three ways to pick the next birth, one of which looks at the log so far", same == 120, f"120 random rules, {logs} finished logs; which events exist is an outcome in {moved} rules")
check("C2 the shares add up to the whole", whole == 120)
tosses = right = 0; worth = F(0); base = F(0)
while tosses < 300:
    rule = Rule(rng, 4, 8); h, v, o = grow(rule, [rng.randrange(2) for _ in range(8)], rng)
    if not v: continue
    i = rng.randrange(4); side = [sum(n * n for x, n in v.items() if x[i] == b) for b in (0, 1)]
    if side[0] != side[1]: continue
    tosses += 1; guess = random.Random(repr(sorted(h.items()))).randrange(2); s = share(h, v); base += s; worth += share(h, {x: n for x, n in v.items() if x[i] == guess})
check("C3 a guess from all that is written is right in exactly half of the runs", 2 * worth == base, f"{tosses} logs with an even question")
even = 0
for _ in range(200):
    g = turn(rng.randint(-4, 4), rng.randint(1, 4)); v = act({(0, 0): 3, (0, 1): -2, (1, 0): 2, (1, 1): 3}, (0,), g); side = [sum(n * n for x, n in v.items() if x[0] == b) for b in (0, 1)]; even += side[0] == side[1]
check("C4 the first reading of an evenly tied pair is a fair toss at any setting", even == 200, "200 settings")
def agree(a, b):
    v = act(act({(0, 0): 1, (1, 1): 1}, (0,), turn(*a)), (1,), turn(*b)); q = {x: n * n for x, n in v.items()}; t = sum(q.values()); return F(sum(n * (1 if x[0] == x[1] else -1) for x, n in q.items()), t)
A, B = ((1, 0), (1, 1)), ((5, 2), (5, -2)); E = [[agree(a, b) for b in B] for a in A]; score = max(abs(sum((-1 if (i, j) == m else 1) * E[i][j] for i in (0, 1) for j in (0, 1))) for m in product((0, 1), repeat=2))
check("C5 past Bell's 2, with no odds put in", score > 2, f"a score of {score}, about {float(score):.4f}; the cap is about 2.8284")
print(f"\n{n_pass}/{total} pass")
json.dump({"rules": 120, "logs": logs, "tosses": tosses, "score": str(score)}, open(os.path.join(at, "results.json"), "w"), indent=1)
