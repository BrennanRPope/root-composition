"""Checks for page 4.4.38: one hidden order for growth and for writing. Needs numpy for the starts and the long runs; under a minute.
The bars are the numbered list in the README, set before the run."""
import json
import pathlib
import random
import sys
import numpy as np
from births import ONE, Log, far_apart

sys.path.append(str(pathlib.Path(__file__).resolve().parents[1] / "4_4_37__where-events-are-written"))
from accounts import Accounts, bend

results = []


def check(name, ok, detail):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}: {detail}", flush=True)


def first_row(places, per, clump, pull):
    h = Accounts(places, per, [0.1] * places, clump, pull, 0)
    return [tuple(int(v) for v in t) for t in zip(*h.first)]


def middle(places, wide=2):
    return [1.0 * (places // 2 - wide <= i < places // 2 + wide) for i in range(places)]


# ---- 1 and 2: no rows, any order
P, PER, D = 14, 6, 60
by_rows = Accounts(P, PER, [0.1] * P, middle(P), 0.0014, D, carried=True)
start = first_row(P, PER, middle(P), 0.0014)
log = Log(start, D)
per_chain = [0] * (D + 1)
for b in log.births:
    per_chain[b.chain] += len(b.events)
last = sorted((e.room, e.gain, e.toll) for b in log.births if b.chain == D for e in b.events)
check("H1 born one event at a time, with no rows, it is the history of 4.4.37",
      per_chain == by_rows.size and last == sorted(zip(by_rows.room.tolist(), by_rows.wage.tolist(), by_rows.toll.tolist())),
      f"{log.number} events; the same number at every depth and the same accounts at the end")
truth = log.history()
orders = ["longest chain", "deepest first"] + [random.Random(i) for i in range(200)]
same = sum(Log(start, D, o).history() == truth for o in orders)
check("H2 any legal order writes the same history, to the last whole number", same == len(orders), f"{same} of {len(orders)} orders, 200 of them random")

# ---- 3 and 4: the order with least behind first
big = {"empty": Log(first_row(20, 10, [0] * 20, 0), 120), "clump": Log(first_row(20, 10, middle(20), 0.0008), 120)}
behind = {k: [b.count - len(b.events) for b in v.births] for k, v in big.items()}
check("H3 'born next: the ready event with least behind it' never has to go back, so the birth order is the past count, worked out as the log grows",
      all(x <= y for v in behind.values() for x, y in zip(v, v[1:])), ", ".join(f"{len(v)} births {k}" for k, v in behind.items()))


def ticks(b):
    x, y = b.left.birth, b.right.birth
    if x is y:
        return b.count == len(b.events) + x.count
    before = x.right.birth.count if x.right else 0
    return b.count == len(b.events) + x.count + y.count - before


moved = [b for v in big.values() for b in v.births if b.left]
check("H4 the past count is itself a tick: next = left + right − before + what is written here, exactly; so it needs no look at the whole log",
      all(ticks(b) for b in moved), f"{len(moved)} births; it is the tick of 4.4.36 with a push of one for each event")

# ---- 5: where the clocks part
rnd = random.Random(38)


def parting(log, pairs=40000):
    late = [b for b in log.births if b.chain >= 60]
    n = other = level = 0
    while n < pairs:
        p, q = rnd.choice(late), rnd.choice(late)
        if p is q or not far_apart(p, q):
            continue
        n += 1
        other += (p.count - q.count) * (p.chain - q.chain) < 0
        level += p.count == q.count
    return other / n, level / n


part = {k: parting(v) for k, v in big.items()}
check("H5 past count and longest chain order few far-apart pairs in opposite ways, and more of them with a clump", part["clump"][0] > 2 * part["empty"][0] and part["clump"][0] < 0.05,
      "; ".join(f"{k}: {100 * a:.1f}% opposite, {100 * b:.2f}% level by past count" for k, (a, b) in part.items()))

# ---- 6: the bend, with content carried in the accounts
places, rows, saved = 100, 1400, {}


def slope(h, xs, pull):
    o = [bend(h, a, x, 1390)[:2] for x in xs for a in (10, 300)]
    m, e = np.array([v[0] for v in o]), np.array([-2 * pull * v[1] for v in o])
    s = (m * e).sum() / (e * e).sum()
    return s, float(np.sqrt(((m - s * e) ** 2).sum() / (len(m) - 1) / (e * e).sum()))


bends = {}
for name, kw in (("golden", {}), ("silver", {"first": lambda n: np.arange(n) * (2 ** 0.5 - 1) % 1.0})):
    a = Accounts(places, 40, [0.06] * places, [1] * places, 4e-5, rows, carried=True, **kw)
    c = Accounts(places, 40, [0.1] * places, middle(places, 4), 7e-5, rows, carried=True, **kw)
    bends[name] = slope(a, (36.7, 43.3, 50, 57.1, 64), 4e-5), slope(c, (47.2, 48.4, 50, 51.7, 52.9), 7e-5)
check("H6 with content carried in the accounts, and nothing looked up at a place, patches bend by the same rule", all(abs(s - 1) < 0.1 for v in bends.values() for s, _ in v),
      "measured over expected: " + "; ".join(f"{k} start, everywhere {a[0]:.2f} ± {a[1]:.2f}, clump {c[0]:.2f} ± {c[1]:.2f}" for k, (a, c) in bends.items()))

# ---- 7: what breaks it
pots = [(ONE, ONE // 40, i // PER) for i in range(P * PER)]
shapes = [Log(pots, D, o, pots=P) for o in ["least behind", "longest chain", "deepest first"] + [random.Random(i) for i in range(17)]]
check("H7 (a miss, as expected) if a place keeps one pot that its events draw on in turn, the history depends on the birth order", len({tuple(v.history()) for v in shapes}) == len(shapes),
      f"{len(shapes)} orders, {len(shapes)} histories, from {min(v.number for v in shapes)} to {max(v.number for v in shapes)} events")

# ---- 8: strands against light cones
behind_strands, at = {}, 0
for b in big["empty"].births:
    for i, e in enumerate(b.events):
        mask = 1 << at
        at += 1
        if b.left:
            mask |= behind_strands[id(b.left)] if i == 0 else 0
            mask |= behind_strands[id(b.right)] if i == len(b.events) - 1 else 0
        behind_strands[id(e)] = mask


def edge(chain):
    full = [(b.count - len(b.events) + 1, behind_strands[id(e)].bit_count()) for b in big["empty"].births if b.chain == chain for e in b.events]
    return [1 - s / c for c, s in full]


thin = {c: edge(c) for c in (10, 60, 120)}
late = [e for b in big["empty"].births if b.chain >= 60 for e in b.events]
n = other = 0
while n < 40000:
    p, q = rnd.choice(late), rnd.choice(late)
    if p.birth is q.birth or not far_apart(p.birth, q.birth):
        continue
    n += 1
    other += (p.birth.count - q.birth.count) * (behind_strands[id(p)].bit_count() - behind_strands[id(q)].bit_count()) < 0
check("H8 counted along its own strands an event has slightly less behind it than its light cone holds, by a thin edge that shrinks with age", max(thin[120]) < max(thin[60]) < max(thin[10]) and other / n < 0.02,
      "missing at depth 10, 60, 120: " + ", ".join(f"{100 * np.mean(v):.1f}% (at most {100 * max(v):.0f}%)" for v in thin.values()) + f"; the two orders disagree on {100 * other / n:.1f}% of far-apart pairs")

# ---- 9: a reading that decides content
def answers(coin, number, a_first):
    """A pair whose answers agree in three runs of four; the end written first shows the coin."""
    lead, follow = coin, coin if number < 3 else 1 - coin
    return (lead, follow) if a_first else (follow, lead)


shape = {}
for a in (0, 1):
    for b in (0, 1):
        content = [1.0 * (a and 2 <= i < 5) + 1.0 * (b and 9 <= i < 12) for i in range(P)]
        shape[a, b] = tuple(Log(first_row(P, PER, content, 0.0014), D).history())
runs = [(answers(c, k, True), answers(c, k, False)) for c in (0, 1) for k in range(4)]
changed = sum(shape[u] != shape[v] for u, v in runs)
table = [sorted(hash(shape[r[i]]) for r in runs) for i in (0, 1)]
check("H9 if a pair's two readings decide where content goes, single runs end in different geometries when the write order is swapped, but the table of geometries is the same",
      changed == 2 and table[0] == table[1] and len(set(shape.values())) == 4, f"{changed} of {len(runs)} runs change; {len(set(table[0]))} geometries, each as often in both orders")

json.dump({"part": part}, open("results.json", "w"))
print(f"{sum(results)} of {len(results)} checks pass")
raise SystemExit(0 if all(results) else 1)
