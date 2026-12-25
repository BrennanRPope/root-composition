"""3.3.3.4: swap the order of two far-apart readings of one entangled pair. Exact arithmetic throughout.

  W1  observers moving at different speeds disagree about which reading came first, and no message could join them.
  W2  the count: over every deterministic writer on four setting pairs (4096), the sum passes 2 by at most twice the
      number of setting pairs where the second value changes under the swap, on either side.
  W3  the count is exact: forty runs at 14/5 change one value in ten.
  W4  the two-target table: each first step judged, exactly.
  W5  reading the earlier log in full would let the first reader signal the second.
  W6  a hidden order picked pair by pair can loop with happened-before; one order for the whole log can't.
  W7  the table in the README is the one this script computes.
"""
import itertools, json, os
from fractions import Fraction as F
import two_targets as T

here = os.path.dirname(os.path.abspath(__file__))
res, ok_all, n_pass, n = {}, True, 0, 0


def check(name, ok, info=""):
    global ok_all, n_pass, n
    n += 1; n_pass += bool(ok); ok_all &= bool(ok)
    print(("PASS " if ok else "FAIL ") + name + ("  " + info if info else ""))


# W1: events as (tick, place), light at one place a tick; a frame stretches t + x by s and t - x by 1/s.
def light(e): return (e[0] + e[1], e[0] - e[1])
def before(e, f): return all(p <= q for p, q in zip(light(e), light(f)))
def clock(e, s): u, v = light(e); return (u * s + v / s) / 2
A, B = (F(10), F(-8)), (F(10), F(8))
ticks = {s: (clock(A, s), clock(B, s)) for s in (F(1, 2), F(1), F(2))}
check("W1 no message joins the two readings, and observers disagree about which came first",
      not before(A, B) and not before(B, A) and ticks[F(1, 2)][0] > ticks[F(1, 2)][1]
      and ticks[F(1)][0] == ticks[F(1)][1] and ticks[F(2)][0] < ticks[F(2)][1],
      "(A's tick, B's tick) in three frames: " + "; ".join(f"({a}, {b})" for a, b in ticks.values()))

# W2: every writer: A alone (2 bits), B alone (2), B second (4), A second (4).
sg = [1, 1, 1, -1]
worst = 0; hits = {}
for F2 in itertools.product((1, -1), repeat=2):
    for S in itertools.product((1, -1), repeat=4):
        for G in itertools.product((1, -1), repeat=2):
            for U in itertools.product((1, -1), repeat=4):
                ab = sum(s * F2[a] * S[i] for i, (s, (a, b)) in enumerate(zip(sg, T.PAIRS)))
                ba = sum(s * U[i] * G[b] for i, (s, (a, b)) in enumerate(zip(sg, T.PAIRS)))
                cb = sum(S[i] != G[b] for i, (a, b) in enumerate(T.PAIRS))
                ca = sum(U[i] != F2[a] for i, (a, b) in enumerate(T.PAIRS))
                worst = max(worst, abs(ab) - 2 - 2 * cb, abs(ba) - 2 - 2 * ca)
                hits[cb] = max(hits.get(cb, 0), abs(ab))
check("W2 for all 4096 writers |S| <= 2 + 2 x (setting pairs where the second value changes), on both sides",
      worst == 0, f"largest |S| by number of changes: {dict(sorted(hits.items()))}")

rows = {s.name: T.judge(s) for s in T.first_steps()}
lc = rows["Fewest changes at score 14/5 (a bound)"]
check("W3 forty runs reach 14/5 with a share (14/5 - 2)/8 = 1/10 changed at each side, same table both ways, no signal",
      lc["score"] == F(14, 5) and set(lc["changed"].values()) == {(F(14, 5) - 2) / 8} and lc["relativity"])

hid, one, shared = (rows[k] for k in ("Fixed log with a write order nobody can read", "One entry for the whole pair",
                                      "Both answers settled at the start"))
check("W4a settled at the start: passes relativity, stops at 2", shared["relativity"] and shared["score"] == 2)
check("W4b fixed log with a hidden order: passes both; nothing readable changes, values do",
      hid["relativity"] and hid["quantum"] and hid["changed"]["A"] == hid["changed"]["B"] > 0,
      f"score {hid['score']} = {float(hid['score']):.6f}; share changed {hid['changed']['A']} = {float(hid['changed']['A']):.4f}"
      f", least possible {float((hid['score'] - 2) / 8):.4f}")
check("W4c one entry for the pair: passes both, no value changes", one["relativity"] and one["quantum"]
      and set(one["changed"].values()) == {0})
sharp = rows["A sharp reading rule on a lopsided pair"]
check("W4d the sharp rule signals, so it fails relativity", not sharp["silent"])
box = rows["A log that always wins (nothing stops it but the half turn)"]
check("W4e order-awareness alone has no cap at 2 sqrt 2: a log can score 4, silent and with equal odds",
      box["score"] == 4 and box["relativity"] and not box["quantum"])

h = T.hidden_order()
moved = [s for s in h.starts if any(h.rule["AB"](s, 0, b)[1] != h.rule["AB"](s, 1, b)[1] for b in (0, 1))]
past2 = [s for s in h.starts if abs(sum(g * x * y for g, (x, y) in
         zip([1, 1, 1, -1], (h.rule["AB"](s, a, b) for a, b in T.PAIRS)))) > 2]
check("W5 in every run past 2 the second value moves with the far setting, so a reader of the whole earlier log could signal",
      past2 and set(past2) <= set(moved), f"{F(len(past2), len(h.starts))} of runs past 2, {F(len(moved), len(h.starts))} movable")

# W6: two pairs. At one place reading A1 then A2, at the other B2 then B1 (happened before). Pick an order for each pair.
def loops(edges):
    seen = {e: {f for x, f in edges if x == e} for e in {x for e in edges for x in e}}
    for k, i, j in itertools.product(seen, repeat=3):
        if k in seen[i] and j in seen[k]: seen[i].add(j)
    return any(e in seen[e] for e in seen)
known = [("A1", "A2"), ("B2", "B1")]
picks = {(p, q): loops(known + [p, q]) for p in (("A1", "B1"), ("B1", "A1")) for q in (("A2", "B2"), ("B2", "A2"))}
check("W6 orders picked pair by pair can loop: 1 of the 4 picks does (B1 before A1, A2 before B2)",
      sum(picks.values()) == 1 and picks[(("B1", "A1"), ("A2", "B2"))])

tab = T.table([rows[s.name] for s in T.first_steps()])
readme = os.path.join(here, "README.md")
check("W7 the README's table is this one", os.path.exists(readme) and tab in open(readme).read())
print(); print(tab); print()
print(f"{n_pass}/{n} pass")
json.dump({"hidden_changed": float(hid["changed"]["A"]), "hidden_score": float(hid["score"])},
          open(os.path.join(here, "results.json"), "w"), indent=1)
