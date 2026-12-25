"""Checks for page 4.4.39: one beginning. Needs only numpy; under a minute. The bars are the numbered list in the README, set before the run; B2 and
B3 keep their misses, and the "then" lines are the rule found from them."""
import json
import pathlib
import random
import sys
from math import log
import numpy as np
from loop import ONE, Loop, bend, pay, radar

sys.path.append(str(pathlib.Path(__file__).resolve().parents[1] / "4_4_38__one-hidden-order"))
from births import Log

results, saved = [], {}


def check(name, ok, detail):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}: {detail}", flush=True)


def fill(h, t):
    """Events per unit of room."""
    return h.n[t] * ONE / h.total[t]


def bends(h, t0, t1, places=9):
    o = [bend(h, t0, h.index(t0, k / places), t1, h.index(t1, k / places)) for k in range(places)]
    return np.array([v[0] for v in o]), np.array([-2 * v[1] / (ONE * 4 / 3) for v in o])


late = range(200, 1501)
# ---- 1: halves
halves = Loop(1500, 1, (1, 2))
swing = [fill(halves, t) for t in late]
check("B1 (a miss, as expected) accounts that split in halves from one beginning all split at once, so space grows in steps", max(swing) / min(swing) > 1.9,
      f"events in rows 1 to 12: {halves.n[1:13]}; events per unit of room swing by a factor {max(swing) / min(swing):.2f} for good")

# ---- 2: unequal shares
entropy = -(2 * log(2 / 3) + log(1 / 3)) / 3
alike = Loop(1500, 1, (2, 3), halves=False)
off = [fill(alike, t) * 2 * entropy - 1 for t in late]
check("B2 (a miss) one third to two thirds in room and gain alike, the sizes spread far too slowly", max(map(abs, off)) > 0.03,
      f"still {100 * min(off):+.0f}% to {100 * max(off):+.0f}% off the known value after row 200; the bar was 3%")
even = {g: Loop(1500, g) for g in (0.7, 1, 2, 5)}
worst = {g: max(abs(fill(h, t) * 4 / 3 - 1) for t in late) for g, h in even.items()}
check("B2 then: share the room one third to two thirds and the gain in halves, and space grows evenly by itself", max(worst.values()) < 0.01,
      "events in rows 1 to 12: " + str(even[1].n[1:13]) + "; events per unit of room stay at three quarters within " + ", ".join(f"{100 * v:.1f}% (gain {g})" for g, v in worst.items()))
shares = {(k, k + 1): Loop(1500, 1, (k, k + 1)) for k in range(1, 10)} | {s: Loop(1500, 1, s) for s in ((3, 5), (5, 8), (5, 7), (16, 17))}
other = {s: np.ptp([fill(h, t) for t in late]) / np.mean([fill(h, t) for t in late]) for s, h in shares.items()}
doubling = {(2, 3), (4, 5), (8, 9), (16, 17)}
check("B2 then: which shares do it: the larger part must be 2, 4, 8 … times the smaller, and nothing else tried does", max(other[s] for s in doubling) < 0.025 and min(v for s, v in other.items() if s not in doubling) > 0.035,
      "swing in events per unit of room: " + ", ".join(f"{a}/{b}: {100 * v:.0f}%" for (a, b), v in sorted(other.items(), key=lambda kv: kv[0][0] / kv[0][1])))
splits = []                                                  # when each account of one generation splits, the rows made very short
stack = [(1.0, 1.0, 0.0, 0)]
while stack:
    room, gain, t, k = stack.pop()
    t += (2 - room) / gain
    if k == 12:
        splits.append(t)
        continue
    stack += [(4 / 3, gain / 2, t, k + 1), (2 / 3, gain / 2, t, k + 1)]
gaps = np.diff(sorted(splits))
check("B2 then: the reason, one generation's splits are evenly spaced in time, and the next generation starts where it ends", np.ptp(gaps) < 1e-6 * gaps.mean() and abs(max(splits) / min(splits) - 2) < 0.001,
      f"generation 12: {len(splits)} splits, every gap the same, last over first {max(splits) / min(splits):.4f}")

# ---- 3: flat when empty
long = {g: Loop(2400, g) for g in (1, 3)}
flat = {(g, a): bends(h, a, 2390)[0] for g, h in long.items() for a in (20, 100, 400, 1000)}
check("B3 an empty loop doesn't bend, once some hundred events have been written", all(abs(v.mean()) <= 0.035 and v.std() <= 0.035 for (g, a), v in flat.items() if a >= 100),
      "; ".join(f"gain {g} from row {a}: {v.mean():+.3f}, scatter {v.std():.3f}" for (g, a), v in flat.items()) + ". From row 20 it misses the bar: a corner then holds a few hundred events")

# ---- 4: no row, no frame
h = long[3]
rows4 = {"one event": h, "a row of 200": Loop(2400, 3, start=200)}
far = {}
for name, v in rows4.items():
    for t, away in ((300, 0.1), (300, 0.3), (600, 0.1), (600, 0.3)):
        got = [radar(v, t, v.index(t, k / 8), away) for k in range(8)]
        far[name, t, away] = (float(np.mean(got)), float(np.std(got))) if None not in got else None
one = [v for (n, *_), v in far.items() if n == "one event"]
row = [v for (n, *_), v in far.items() if n != "one event" and v]
check("B4 seen from every place alike, a far event's past count is the geometric mean of the place's own counts when its light left and came back", all(abs(m - 1) < 0.03 for m, _ in one) and min(m for m, _ in row) < 0.6,
      "from one event " + ", ".join(f"{m:.3f} ± {s:.3f}" for m, s in one) + "; from a row of 200 " + ", ".join(f"{m:.2f}" for m, _ in row))

# ---- 5: every place alike
counts = [h.past(1000, h.index(1000, k / 24)) for k in range(24)]
check("B5 at one depth every place has the same past count", np.ptp(counts) / np.mean(counts) < 0.02, f"row 1000: {min(counts)} to {max(counts)}, {100 * np.ptp(counts) / np.mean(counts):.1f}% apart")

# ---- 6: any legal order
D = 60
first = [(ONE, ONE, ONE // 400)]
rowed = Loop(D, 1, since=1, toll=lambda r, w: np.array([ONE // 400]))
orders = ["least behind", "longest chain", "deepest first"] + [random.Random(i) for i in range(100)]
grown = [Log(first, D, o, pay=pay, loop=True) for o in orders]
per = [0] * (D + 1)
for b in grown[0].births:
    per[b.chain] += len(b.events)
ends = sorted((e.room, e.gain, e.toll) for b in grown[0].births if b.chain == D for e in b.events)
same = sum(g.history() == grown[0].history() for g in grown)
behind = [b.count - len(b.events) for b in grown[0].births]
check("B6 born one event at a time from one event, in any legal order, the history is the same, and it is the one grown by rows",
      same == len(orders) and per == rowed.n and sorted(r for r, _, _ in ends) == sorted(rowed.rooms[-1].tolist()) and behind == sorted(behind),
      f"{same} of {len(orders)} orders, {grown[0].number} events; least behind it first never goes back")

# ---- 7: content
part = 1 / 3000
full = Loop(2400, 3, since=300, toll=lambda r, w: np.round(w * part).astype(np.int64))


def stretch(r, w):
    x = np.arange(len(r)) / len(r) + full.drift[299]
    return np.where(abs(x % 1 - 0.5) < 0.2, np.round(w * part), 0).astype(np.int64)


some = Loop(2400, 3, since=300, toll=stretch)
b_all, e_all = (np.concatenate(v) for v in zip(*(bends(full, a, 2390) for a in (100, 300, 600))))
b_some, e_some = bends(some, 300, 2390, 24)
s_all, s_some = (float((b * e).sum() / (e * e).sum()) for b, e in ((b_all, e_all), (b_some, e_some)))
free = abs(e_some) < 0.01
check("B7 content bends patches by the same rule: everywhere, and on one stretch while the rest stays flat", abs(s_all - 1) < 0.1 and abs(s_some - 1) < 0.1 and abs(b_some[free].mean()) < 0.03,
      f"measured over expected: everywhere {s_all:.2f}, one stretch {s_some:.2f}; beside the stretch {b_some[free].mean():+.3f}")

saved = {"halves": halves.n[:400], "even": even[1].n[:400], "alike": alike.n[:400], "swing": [[a / b, 100 * float(v)] for (a, b), v in other.items()],
         "stretch": [[k / 24 for k in range(24)], b_some.tolist(), e_some.tolist()], "radar": {f"{n}, row {t}, {a}": v for (n, t, a), v in far.items()}}
pathlib.Path(__file__).with_name("results.json").write_text(json.dumps(saved) + "\n")
print(f"\n{sum(results)} of {len(results)} pass")
sys.exit(0 if all(results) else 1)
