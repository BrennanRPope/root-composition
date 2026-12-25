"""3.3.3.4.1: can the write order come from the log itself? The answers are checked in exact fractions."""
import json, os, sys
from fractions import Fraction as F
from itertools import permutations, product
import numpy as np
sys.path.append(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from two_targets import D, HIDDEN, PAIRS, Step, dot_ab, hidden_order, judge
from write_order import boosted, clocks, golden, golden_count, light, pairs, scatter, table

here = os.path.dirname(os.path.abspath(__file__)); n_pass = n = 0
def check(name, ok, info=""):
    global n_pass, n
    n += 1; n_pass += bool(ok); print(("PASS " if ok else "FAIL ") + name + ("  " + info if info else ""), flush=True)

rng = np.random.default_rng(1); res = {}
# 1, 2, 4: legal, ties, and the two clocks
rows, broken = [], 0
for kind in ("golden", "scatter", "clump"):
    for size in (250, 500, 1000, 2000, 4000):
        ties, far_n, oppose, N = 0, 0, 0, 0
        for rep in range(1 if kind == "golden" else 3):
            u, v = light(golden((size * 5 ** .5) ** .5, (size * 5 ** .5) ** .5)) if kind == "golden" else scatter(size, .3 if kind == "clump" else 0, rng)
            count, chain = clocks(u, v); far = pairs(u, v); N += len(u)
            dc, dl = count[:, None] - count[None], chain[:, None] - chain[None]
            before = (u[:, None] < u[None] - 1e-9) & (v[:, None] < v[None] - 1e-9)
            broken += int((before & ((dc >= 0) | (dl >= 0))).sum())
            ties += int((far & (dc == 0)).sum()); far_n += int(far.sum()); oppose += int((far & (dc * dl < 0)).sum())
        rows.append(dict(kind=kind, N=N // (1 if kind == "golden" else 3), ties=ties / far_n, oppose=oppose / far_n))
res["rows"] = rows; get = lambda k, f: [r[f] for r in rows if r["kind"] == k]
check("O1 past count and longest chain both respect happened before, in every pair of 15 sizes and kinds of history", broken == 0)
check("O2 far-apart pairs with equal counts thin out as the log grows, about like 1/N", all(get(k, "ties")[-1] < get(k, "ties")[0] / 8 for k in ("golden", "scatter", "clump")),
      "; ".join(f"{k} {get(k, 'ties')[0]:.2%} at {get(k, 'N')[0]} events, {get(k, 'ties')[-1]:.3%} at {get(k, 'N')[-1]}" for k in ("golden", "scatter", "clump")))
check("O4 a miss: the two clocks order some far-apart pairs in opposite ways, and a clump makes it worse",
      0 < get("scatter", "oppose")[-1] < get("clump", "oppose")[-1], "share of far pairs at the largest size: " + ", ".join(f"{k} {get(k, 'oppose')[-1]:.1%}" for k in ("golden", "scatter", "clump")))
# 3: the golden history
G = golden(60, 60); pick = G[rng.choice(len(G), 200, replace=False)]; moved = pick; same = True; base = [golden_count(p) for p in pick]
for _ in range(3): moved = boosted(moved); same &= [golden_count(p) for p in moved] == base
check("O3a the golden boost leaves the count exactly as it was (200 events, boosted 1, 2 and 3 times)", same)
big = golden(400, 400); far_out = big[rng.choice(len(big), 1500, replace=False)]; c = np.array([golden_count(p) for p in far_out]); u, v = light(far_out)
off = abs(np.sqrt(c * 5 ** .5 / (u * v)) - 1)[c > 1000]
check("O3b events of equal count lie at equal age: age read from the count is within 2% of the true age past a count of 1000", off.max() < .02, f"{len(off)} events, worst {off.max():.2%}")
# 5: the answers don't notice
P, Q = F(3, 5), F(4, 5); s5, s13 = (P, Q), (F(5, 13), F(12, 13)); ang = [(F(1), F(0)), s5, s13]
two = {"0101": 1, "0110": -1, "1001": -1, "1010": 1}                                   # two singlets: cells 0-1 and 2-3
web = {"0000": 1, "0011": 1, "1100": 1, "1111": -1}                                    # four cells tied in a chain
lop = {"000": 2, "011": 1, "101": 3, "110": -1}                                        # three cells, lopsided on purpose
bad = 0; runs = 0
for st in (two, web, lop):
    m = len(next(iter(st)))
    for sets in ([ang[i % 3] for i in range(m)], [ang[(2 * i + 1) % 3] for i in range(m)]):
        t0 = table(st, sets, tuple(range(m)))
        for order in permutations(range(m)): runs += 1; bad += table(st, sets, order) != t0
check("O5a answers for two pairs, a chain of four and a lopsided three: every write order gives the same exact table", bad == 0, f"{runs} runs of the log")
j = judge(hidden_order())
check("O5b the pair passes both columns of the two-target check in either order, so in the one the past count gives", j["relativity"] and j["quantum"], f"score {float(j['score']):.4f}, values changed by the swap {float(max(j['changed'].values())):.1%}")
# 6: what must stay unread
def second_b(starts, a, b): r = hidden_order().rule["AB"]; return F(sum(r(s, a, b)[1] == 1 for s in starts), len(starts))
def signal(starts): return max(abs(second_b(starts, 0, b) - second_b(starts, 1, b)) for b in (0, 1))
coin = max(signal([s for s in HIDDEN if s[0] == c]) for c in (1, -1)); number = max(signal([s for s in HIDDEN if s[1] == k]) for k in range(D))
check("O6a one readable bit is enough to signal: the pair's coin, up or down", coin > F(1, 2), f"B's odds move by {float(coin):.3f} when A changes setting")
check("O6b a surprise: the rest of the start gives no signal even when read in full, though it tells whether the two answers will agree", number == 0, f"{D} values of the hidden number, no signal from any")
turned = Step("turned", [(-c, k) for c, k in HIDDEN], hidden_order().rule["AB"], hidden_order().rule["BA"]); r = hidden_order().rule
groups = [judge(Step("k", [s for s in HIDDEN if s[1] == k], hidden_order().rule["AB"], hidden_order().rule["BA"])) for k in range(D)]; four = sum(g["score"] == 4 for g in groups)
check("O6d but reading it breaks the quantum column: runs that share a value of the number score 4 or 2, and no such group has the half-turn odds",
      four + sum(g["score"] == 2 for g in groups) == D and not any(g["half turn"] for g in groups) and all(g["silent"] for g in groups), f"{four} values score 4, {D - four} score 2, none signals")
check("O6c turning the pair's own zero by half a turn flips both answers and gives back the same collection of starts",
      sorted(turned.starts) == sorted(HIDDEN) and all(tuple(-x for x in r[o](s, a, b)) == r[o]((-s[0], s[1]), a, b) for o in r for s in HIDDEN for a, b in PAIRS))
res["signal"] = [float(coin), float(number)]; res["groups"] = [four, D - four]
print(f"\n{n_pass}/{n} pass"); json.dump(res, open(os.path.join(here, "results.json"), "w"), indent=0)
