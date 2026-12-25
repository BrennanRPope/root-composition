"""3.3.3.4.6: any number of adding steps on separate strands, every legal write order, one table."""
import json, os, random
from itertools import product
from steps import write, matrix, finish, legal, LOG, BEFORE, START

here = os.path.dirname(os.path.abspath(__file__)); n_pass = total = 0
def check(name, ok, info=""):
    global n_pass, total
    total += 1; n_pass += bool(ok); print(("PASS " if ok else "FAIL ") + name + ("  " + info if info else ""), flush=True)
def tables(T, strands, steps, before): return {tuple(sorted(finish(T, strands, steps, o).items())) for o in legal(len(steps), before)}

random.seed(7); orders = one = bent = own = 0; LOGS = 120
for _ in range(LOGS):
    s = 3; at = [0, 1, 2] + [random.randrange(s) for _ in range(3)]; random.shuffle(at)
    M = [[[random.randint(-3, 3) for _ in range(2)] for _ in range(2)] for _ in at]
    before = {(d, e) for d in range(6) for e in range(d + 1, 6) if at[d] == at[e] or random.random() < .15}
    T = {x: random.randint(-5, 5) for x in product((0, 1), repeat=s)}
    steps = [(p, matrix(m)) for p, m in zip(at, M)]
    orders += sum(1 for _ in legal(6, before)); one += len(tables(T, s, steps, before)) == 1
    steps[0] = (at[0], lambda w: [c * c for c in w]); bent += len(tables(T, s, steps, before)) > 1
    steps[0] = (at[0], matrix(M[0])); own += len(tables(T, s, steps, {(d, e) for d, e in before if at[d] != at[e]})) > 1
check("S1 six random adding steps on three strands: every legal order gives one table, signs and all", one == LOGS, f"{LOGS} logs, {orders} orders")
check("S2 make one step 'times itself', and in most logs the order shows", bent > LOGS / 2, f"{bent} of {LOGS}")
check("S3 leave the steps of one strand without an order, and in most logs it shows too", own > LOGS / 2, f"{own} of {LOGS}")
steps = [(p, matrix(m)) for p, m in LOG]; n = sum(1 for _ in legal(7, BEFORE))
check("S4 the picture's log: seven steps on four strands", len(tables(START, 4, steps, BEFORE)) == 1, f"{n} legal orders of {5040}, one table")
print(f"\n{n_pass}/{total} pass")
json.dump({"logs": LOGS, "orders": orders, "bent_shows": bent, "own_strand_shows": own, "picture_orders": n}, open(os.path.join(here, "results.json"), "w"), indent=1)
raise SystemExit(n_pass != total)
