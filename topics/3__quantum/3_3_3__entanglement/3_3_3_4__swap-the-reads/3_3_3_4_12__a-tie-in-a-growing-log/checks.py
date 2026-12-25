"""3.3.3.4.12: random growth rules with a tie, grown in random orders. Exact."""
import json, os, random
from collections import Counter
from fractions import Fraction as F
from itertools import product
from growing import *
at = os.path.dirname(os.path.abspath(__file__)); n_pass = total = 0
def check(name, ok, info=""):
    global n_pass, total
    total += 1; n_pass += bool(ok); print(("PASS " if ok else "FAIL ") + name + ("  " + info if info else ""), flush=True)
def behind(parents, e):
    out = set(parents[e])
    for p in parents[e]: out |= behind(parents, p)
    return out
def random_rule(rng, size, ties):
    """Later births have earlier parents. Two births in five may fail to happen. Each tie joins two births, neither behind the other."""
    while True:
        parents = {e: tuple(sorted(rng.sample(range(e), min(e, rng.randint(1, 2))))) if e > 1 else () for e in range(size)}
        ends = rng.sample(range(2, size), 2 * ties); pairs = [(ends[2 * i], ends[2 * i + 1]) for i in range(ties)]
        if all(a not in behind(parents, b) and b not in behind(parents, a) for a, b in pairs): break
    seed = rng.random(); f = lambda *k: random.Random(repr((seed, k)))
    rest = lambda e, r: None if e > 1 and f("no", e, r).random() < .4 else f("rec", e, r).randrange(3)
    def rule(u): return Rule(parents, [(a, b, lambda x, y, i=i: f("k", i, x, y).randrange(4) > (u >> 2 * i) % 4) for i, (a, b) in enumerate(pairs)], rest, lambda e, r: f("set", e, r).randrange(2))
    return rule, pairs
rng = random.Random(12); key = lambda h: tuple(sorted(h.items()))
runs = turned = moved = events = disagree = rules = 0; same = True
while rules < 150:
    rule, [(a, b)] = random_rule(rng, 9, 1); logs = {}
    for u, d, c in product(range(4), (0, 1), (0, 1)): logs[u, d, c] = {key(grow(rule(u), (d,), (c,), rng)[0]) for _ in range(3)}
    if not all(a in dict(k) and b in dict(k) for s in logs.values() for k in s): continue
    rules += 1; same &= all(len(s) == 1 for s in logs.values()); L = {k: next(iter(s)) for k, s in logs.items()}
    for u, c in product(range(4), (0, 1)):
        x, y = dict(L[u, 0, c])[a][1], dict(L[u, 0, c])[b][1]; runs += 1; turned += L[u, 0, c] == L[u, 1, c ^ (x != y)]; disagree += x != y; moved += L[u, 0, c] != L[u, 1, c]; events += [e for e, _ in L[u, 0, c]] != [e for e, _ in L[u, 1, c]]
    for u in range(4): same &= Counter(L[u, 0, c] for c in (0, 1)) == Counter(L[u, 1, c] for c in (0, 1))
check("G1 a finished log with one end first is one with the other end first, the coin turned over when the ends disagree", turned == runs, f"{rules} random growth rules, {runs} runs")
check("G2 over an even coin the two orders give the same finished logs, so every question has one count", same)
check("G3 a single run differs exactly when the ends disagree", moved == disagree > 0, f"in {moved} of {runs}; in {events} of them other events exist")
two = done = 0
while done < 60:
    rule, pairs = random_rule(rng, 10, 2); T = {}
    for d in product((0, 1), repeat=2): T[d] = Counter(key(grow(rule(u), d, c, rng)[0]) for u in range(0, 16, 5) for c in product((0, 1), repeat=2))
    if not all(e in dict(k) for t in T.values() for k in t for p in pairs for e in p): continue
    done += 1; two += len({frozenset(t.items()) for t in T.values()}) == 1
check("G4 two ties at once, each free to steer the other's settings: still one table for all four orders", two == done, f"{done} random growth rules")
K = {(0, 0): 8, (0, 1): 8, (1, 0): 9, (1, 1): 1}
P = {0: (), 1: (), 2: (), 3: (0, 1), 4: (0, 2), 5: (3,), 6: (4,), **{7 + i: (1,) for i in range(3)}, **{10 + i: (2,) for i in range(3)}}
def lab(a, b, u): return Rule(P, [(3, 4, lambda x, y: u < K[x, y])], lambda e, r: {0: 0, 1: a, 2: b}[e] if e < 3 else (0 if (r[0][1] if e < 7 else r[0]) else None), lambda e, r: r[1])
size = {(d, a, b, u, c): grow(lab(a, b, u), (d,), (c,), rng)[0] for d, a, b, u, c in product((0, 1), (0, 1), (0, 1), range(10), (0, 1))}
fixed = all(len(size[(0, *s)]) == len(size[(1, *s)]) for s in product((0, 1), (0, 1), range(10), (0, 1))); other = sum(set(size[(0, *s)]) != set(size[(1, *s)]) for s in product((0, 1), (0, 1), range(10), (0, 1)))
def score(d):
    t = F(0)
    for (dd, a, b, u, c), h in size.items():
        if dd == d: n = len(h) - 5; ab, xy = divmod(n, 3); t += (-1 if ab == 2 else 1) * (1 if xy != 1 else -1)
    return t / 20
check("G5 quantum shares: the bare number of births scores 14/5, and is the same in both orders in every run, while which births happen isn't", fixed and score(0) == score(1) == F(14, 5), f"other births in {other} of 80 runs")
bent = lambda d: Counter(key(size[(d, *s)]) for s in product((0, 1), (0, 1), range(10), (0, 1)) for _ in range(1 + 2 * s[3]))
peek = Rule(P, [(3, 4, lambda x, y: False)], lambda e, r: 1, lambda e, r: 0); spy = lambda d: Counter(((c, key(grow(peek, (d,), (c,), rng)[0]))) for c in (0, 1))
check("G6 it can fail: with a bent coin, or a coin that something else has read, the order shows", bent(0) != bent(1) and spy(0) != spy(1))
print(f"\n{n_pass}/{total} pass")
json.dump({"rules": rules, "runs": runs, "disagree": disagree, "events_differ": events}, open(os.path.join(at, "results.json"), "w"), indent=1)
raise SystemExit(n_pass != total)
