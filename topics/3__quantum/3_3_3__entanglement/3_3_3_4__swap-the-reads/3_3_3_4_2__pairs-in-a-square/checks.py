"""3.3.3.4.2: two pairs in a square, wired. One entry for a pair, then the hidden order with one fixed start. Exact."""
import json, os
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from itertools import product
from square import BIT, T, WIRES, a_leads, alike, answers, b_leads, half_turn, legal, run, starts, table

here = os.path.dirname(os.path.abspath(__file__)); n_pass = n = 0
def check(name, ok, info=""):
    global n_pass, n
    n += 1; n_pass += bool(ok); print(("PASS " if ok else "FAIL ") + name + ("  " + info if info else ""), flush=True)

def census(r1, r2, S):
    return Counter(answers(r1, r2, s1, s2, a, b, f, g) for s1 in S for s2 in S for a in BIT for b in BIT for f in WIRES for g in WIRES)
S2, S3 = list(product(BIT, range(T))), list(product(BIT, range(T), BIT))
sgn = lambda v: 1 - 2 * v
def score(r, S): e = [[sum(sgn(x) * sgn(y) for s in S for x, y in [r(s, a, b)]) / len(S) for b in BIT] for a in BIT]; return abs(sum(map(sum, e)) - 2 * e[1][1])
c1, c2, c3 = census(a_leads, b_leads, S2), census(b_leads, a_leads, S2), census(alike, alike, S3)
check("Q1 one entry, A leads in pair 1: exactly one answer in every wiring", set(c1) == {1}, f"{sum(c1.values())} squares")
check("Q2 one entry, pair 1 led by B and pair 2 by A: some wirings have no answer and some have two", c2[0] > 0 and c2[2] > 0,
      f"none {c2[0]}, one {c2[1]}, two {c2[2]}")
check("Q3 one entry with its ends alike, at score 2.8: the same trouble", abs(score(alike, S3) - 2.8) < 1e-12 and c3[0] > 0 and c3[2] > 0,
      f"none {c3[0] / sum(c3.values()):.1%}, two {c3[2] / sum(c3.values()):.1%}")

# events (pair, end): end 0 is read at the first place, end 1 at the second
A1, B1, A2, B2 = (0, 0), (0, 1), (1, 0), (1, 1); before = {(A1, A2), (B2, B1)}; orders = legal([A1, A2, B1, B2], before)
bad = moved = total = 0
for f, g in product(WIRES, WIRES):
    def setting(e, rec): return {A1: 0, B2: 1}.get(e, f[rec[A1][0]] if e == A2 else g[rec[B2][0]] if e == B1 else 0)
    t = [table(o, setting, 2) for o in orders]; N = (2 * T) ** 2
    bad += any(x != t[0] for x in t) or any(half_turn(k, 2) * N != v for k, v in t[0].items()) or sum(t[0].values()) != N
    for s in starts(2):
        R = [run(s, o, setting) for o in orders]; total += 1; moved += any(r != R[0] for r in R)
check("Q4 the hidden order with one fixed start: 6 legal orders of the wired square give one table, the half-turn rule's, in all 16 wirings", len(orders) == 6 and bad == 0)
check("Q5 while the values do depend on the order", moved > 0, f"in {moved / total:.0%} of the runs some value differs between two of the orders")

# three pairs round a triangle of places, wired the whole way round
E = [(p, i) for p in range(3) for i in BIT]                 # pair p joins place p (end 0) to place p + 1 (end 1); each place reads end 0 first
order_at = {((p, 0), ((p - 1) % 3, 1)) for p in range(3)}
def ring(e, rec): p, i = e; return 0 if i == 0 else rec[((p + 1) % 3, 0)][0]
O = legal(E, order_at)
def way(o): return tuple(o.index((p, 0)) < o.index((p, 1)) for p in range(max(q for q, _ in o) + 1))      # which end of each strand goes first
def job(o): return [tuple(sorted(run(s, o, ring).items())) for s in starts(3)]
with ProcessPoolExecutor(4) as ex: R = list(ex.map(job, O, chunksize=4))
t0 = Counter(R[0]); N3 = (2 * T) ** 3
check("Q6 three pairs round a triangle, wired: every legal order gives one table, the half-turn rule's", all(Counter(r) == t0 for r in R) and
      all(half_turn([v for _, v in k], 3) * N3 == v for k, v in t0.items()), f"{len(O)} orders, {N3} starts each")
by = {}
for o, r in zip(O, R): by.setdefault(way(o), []).append(r)
def setting2(e, rec): return {A1: 0, B2: 1}.get(e, rec[A1][0] if e == A2 else 1 - rec[B2][0] if e == B1 else 0)
sq = {}
for o in orders: sq.setdefault(way(o), []).append([run(s, o, setting2) for s in starts(2)])
check("Q7 the order lives only on strands: orders that send every strand the same way write the same values, run by run", all(r == rs[0] for g in (by, sq) for rs in g.values() for r in rs)
      and all(x[0] != y[0] for g in (by, sq) for i, x in enumerate(g.values()) for y in list(g.values())[:i]), f"square: {len(orders)} orders, {len(sq)} patterns of directions; triangle: {len(O)} orders, {len(by)} patterns")
loops = [w for g, k in ((sq, 2), (by, 3)) for w in product((True, False), repeat=k) if w not in g]
check("Q8 the one pattern never written is the one that closes a loop, and the table is the same whichever strand gives way", len(loops) == 2, f"missing: {loops}")
# a lead: starts that count as undos
runs = list(product(BIT, repeat=4)); val = lambda r, a, b: sgn(r[a]) * sgn(r[2 + b]); S1 = lambda r: val(r, 0, 0) + val(r, 0, 1) + val(r, 1, 0) - val(r, 1, 1)
def signed(s):
    m = (s - 2) / 4; w = {r: (1 + m) / 8 if S1(r) == 2 else -m / 8 for r in runs}
    chance = lambda a, b, x, y: sum(w[r] for r in runs if (r[a], r[2 + b]) == (x, y))
    return all(chance(a, b, x, y) == (1 + (-1 if a and b else 1) * sgn(x) * sgn(y) * s / 4) / 4 for a, b, x, y in product(BIT, repeat=4)), -sum(v for v in w.values() if v < 0)
got = {s: signed(s) for s in (F(2), F(12, 5), F(14, 5), F(478, 169), F(4))}
check("Q9 a lead: runs with fixed local answers, some counted as undos, give an even table at every score tried, with undo weight (s - 2)/4", all(ok and m == (s - 2) / 4 for s, (ok, m) in got.items()), f"{float(got[F(478, 169)][1]):.4f} at 478/169")
print(f"\n{n_pass}/{n} pass")
json.dump(dict(leads=[c1[k] for k in range(3)], crossed=[c2[k] for k in range(3)], alike=[c3[k] for k in range(3)]), open(os.path.join(here, "results.json"), "w"))
