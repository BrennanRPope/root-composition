"""3.3.3.4.10: pasts apart give a product table; meetings must keep squares; one meeting makes any tie; swapped ties show only in sorted runs."""
import json, os, random
from itertools import combinations, product
from strands import *
random.seed(10); at = os.path.dirname(os.path.abspath(__file__)); n_pass = total = 0; N = 5
def check(name, ok, info=""):
    global n_pass, total
    total += 1; n_pass += bool(ok); print(("PASS " if ok else "FAIL ") + name + ("  " + info if info else ""), flush=True)
def whole(k): return {x: random.randint(-3, 3) or 1 for x in product((0, 1), repeat=k)}
def keep(): P = [[0] * 4 for _ in range(4)]; s = random.sample(range(4), 4); [P[i].__setitem__(j, random.choice((1, -1))) for i, j in enumerate(s)]; return times(tie_rule(*(random.randint(-2, 2) or 1 for _ in range(4))), P)
def loose(): return [[random.randint(-2, 2) for _ in range(4)] for _ in range(4)]
def nets(rule, tries):
    c = dict(apart=0, apart_product=0, shared=0, shared_product=0)
    for _ in range(tries):
        near = set(random.sample(range(N), random.randint(1, N - 1))); far = set(range(N)) - near
        net = [(*random.sample(range(N), 2), rule()) for _ in range(random.randint(1, 5))]
        v = run(start(N, [(sorted(g), whole(len(g))) for g in (near, far)]), net)
        for e, f in combinations(range(N), 2):
            P, Q = past(net, e), past(net, f); side = "apart" if (P <= near and Q <= far) or (P <= far and Q <= near) else "shared"
            c[side] += 1; c[side + "_product"] += is_product(table(v, e, f))
    return c
good, bad = nets(keep, 500), nets(loose, 500)
check("N1 pasts in different groups give a product table, with starts tied inside each group", good["apart"] == good["apart_product"] > 300, f"{good['apart']} pairs of ends in 500 random nets")
check("N2 pasts that share strands usually don't", good["shared_product"] < good["shared"] // 2, f"a product in {good['shared_product']} of {good['shared']}")
check("N3 meetings that don't keep squares break it", bad["apart_product"] < bad["apart"], f"{bad['apart'] - bad['apart_product']} of {bad['apart']} are no product")
ties = made = 0
for t in product(range(-2, 3), repeat=4):
    if any(t): ties += 1; M = tie_rule(*t); T = table(run(start(2, [((0,), {(0,): 1, (1,): 0}), ((1,), {(0,): 1, (1,): 0})]), [(0, 1, M)]), 0, 1); made += keeps_squares(M) and T == [[t[0] ** 2, t[1] ** 2], [t[2] ** 2, t[3] ** 2]]
check("N4 one meeting of two untied strands makes any two-by-two table", made == ties, f"{ties} tables with entries up to 2")
even = tie_rule(1, 0, 0, 1); one = {(0,): 1, (1,): 0}; v = run(start(4, [((s,), one) for s in range(4)]), [(0, 1, even), (2, 3, even), (1, 2, even)])
T = table(v, 0, 3); S = [table(v, 0, 3, lambda x, m=m: (x[1], x[2]) == m) for m in PAIRS]
check("N5 ties swapped onto ends that never met: a product over all runs, a tie in the runs sorted by the middle", is_product(T) and not past([(0, 1), (2, 3), (1, 2)], 0) & past([(0, 1), (2, 3), (1, 2)], 3) and not any(map(is_product, S)), f"all runs {T}, one middle result {S[0]}")
print(f"\n{n_pass}/{total} pass")
json.dump({"apart": good["apart"], "shared": good["shared"], "ties": ties}, open(os.path.join(at, "results.json"), "w"), indent=1)
raise SystemExit(n_pass != total)
