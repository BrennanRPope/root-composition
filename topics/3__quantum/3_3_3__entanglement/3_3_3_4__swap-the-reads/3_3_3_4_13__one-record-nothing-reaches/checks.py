"""3.3.3.4.13: random growing logs with one record, grown in random orders. Exact."""
import json, os, random
from itertools import product
from weaving import *
at = os.path.dirname(os.path.abspath(__file__)); n_pass = total = 0
def check(name, ok, info=""):
    global n_pass, total
    total += 1; n_pass += bool(ok); print(("PASS " if ok else "FAIL ") + name + ("  " + info if info else ""), flush=True)
rng = random.Random(13); same = orders = moved = logs = dead = 0; far = shifts = 0
for _ in range(300):
    rule = Rule(rng, 5, 14); events = set()
    for _ in range(3):
        tape = [rng.randrange(2) for _ in range(14)]; g = [grow(rule, tape, rng) for _ in range(4)]
        logs += 1; same += all((h, v) == g[0][:2] for h, v, _ in g); orders += len({tuple(o) for *_, o in g}); events.add(frozenset(g[0][0])); dead += not g[0][1]
    moved += len(events) > 1
check("R1 every order of births leaves the same events, the same words and the same record", same == logs, f"{logs} logs of 300 random rules on 5 strands, {orders} orders")
check("R2 which events exist is an outcome", moved > 0, f"it changes with the answers in {moved} of 300 rules; {dead} of the {logs} logs have no live arrow, so they can't happen")
while far < 400:
    rule = Rule(rng, 5, 14); tape = [rng.randrange(2) for _ in range(14)]; h, v, o = grow(rule, tape, rng); L = [e for e in h if h[e][0] == "look"]
    pairs = [(a, b) for a in L for b in L if a < b and a not in rule.behind(b)]
    if not v or not pairs: continue
    a, b = rng.choice(pairs); far += 1
    can = lambda x: [q for q in (0, 1) if grow(rule, [x if e == a else q if e == b else t for e, t in enumerate(tape)], rng)[1]]
    shifts += can(0) != can(1)
check("R3 a reading finds something else when a far reading wrote something else, and neither was told", shifts > 0, f"what it can write changes in {shifts} of {far} random pairs of unrelated readings")
three = {(0, 0): 1, (0, 1): 1, (1, 0): 1}; S = (PLAIN, SLANT)
arrow = {(s, t, p, q): sum(S[s][p][r] * S[t][q][c] * n for (r, c), n in three.items()) for s, t, p, q in product((0, 1), repeat=4)}
fit = [(a, b) for a in product((0, 1), repeat=2) for b in product((0, 1), repeat=2) if all(arrow[s, t, a[s], b[t]] for s, t in product((0, 1), repeat=2))]
check("R4 no answers fixed beforehand fit: yes and yes at the turned settings is live, and no list that fits ever says it", arrow[1, 1, 1, 1] and all(not (a[1] and b[1]) for a, b in fit), f"{len(fit)} of 16 lists fit")
bad = 0
for _ in range(200):
    v = {(0, 0): 1, (0, 1): 1, (1, 0): 1}; g, f = turn(rng.randint(1, 3), rng.randint(1, 3)), look(SLANT, rng.randrange(2)); bad += act(act(v, (0,), g), (0,), f) != act(act(v, (0,), f), (0,), g)
check("R5 it can fail: two births on one strand, with neither behind the other, and the order shows", bad > 0, f"in {bad} of 200")
print(f"\n{n_pass}/{total} pass")
json.dump({"logs": logs, "orders": orders, "rules_events_move": moved, "far_pairs": far, "shifts": shifts, "lists_that_fit": len(fit), "arrows": {"".join(map(str, k)): n for k, n in arrow.items()}}, open(os.path.join(at, "results.json"), "w"), indent=1)
