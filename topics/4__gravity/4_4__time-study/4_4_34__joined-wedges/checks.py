"""Checks for page 4.4.34: joined wedges. Plain Python, about half a minute. With an argument (an age, such as 150) it prints the
table of ties for longer histories instead, which takes a quarter of an hour or more."""
import json
import random
import sys
from math import exp, log
import joined as jw

results = []


def check(name, ok, detail):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}: {detail}", flush=True)


GAPS = (0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 4.0)


def table(marks, k, age, centres=(0.0, 0.31)):
    rule = jw.Rule(jw.BASES[marks], k)
    h = jw.History(rule, 3, age, 4.2)
    out = []
    for c in centres:
        row = []
        for g in GAPS:
            lo, hi = c - g / 2, c + g / 2
            row.append((h.tie(lo, hi), jw.expected(rule, lo, hi, age)[0] if k else None))
        out.append(row)
    return rule, h, out


if len(sys.argv) > 1:
    age = float(sys.argv[1])
    for marks in (1, 2, 4):
        _, _, rows = table(marks, 1, age)
        for c, row in zip((0.0, 0.31), rows):
            print(f"{marks} mark(s) a wedge, age {age:.0f}, centre {c}: " + " ".join(f"{t / e:.2f}" for t, e in row), flush=True)
    raise SystemExit

saved = {"gaps": GAPS}
# ---- the rule
for_rule = []
for marks, base in jw.BASES.items():
    for k in (0, 1, 2):
        h = jw.History(jw.Rule(base, k), 3, 30, 3.0)
        for_rule.append(max(h.into.values()))
check("J1 every event sends one strand left and one right, and never receives more than one from each side, joined or not; where none arrives a new strand starts",
      max(for_rule) == 1, "1, 2 or 4 marks a wedge, k = 0, 1, 2; about 3500 events each")
r1 = jw.Rule(jw.BASES[1], 1)
some = jw.events(3, 25, 2.5)
check("J2 the golden boost carries the whole history onto itself, strands included",
      all(jw.mul(f, (1, 1)) == g for m in jw.BASES for rule in [jw.Rule(jw.BASES[m], 1)] for e in some for f, g in zip(rule.outgoing(e), rule.outgoing(jw.mul(e, (1, 1))))),
      f"{len(some)} events, three rules")

p_ = 2 ** 31 - 1
rnd = random.Random(34)
order = sorted(some, key=jw.size)
wire, fresh = {}, {}
for e in order:
    got = []
    for side in (0, 1):
        if (e, side) not in wire:
            fresh[e, side] = wire[e, side] = rnd.randrange(p_)
        got.append(wire[e, side])
    x, y = got
    for side, (f, val) in enumerate(zip(r1.outgoing(e), ((x + 7 * y) % p_, (3 * x + 22 * y) % p_))):
        wire[f, side] = val
for e in reversed(order):
    x, y = (wire[f, side] for side, f in enumerate(r1.outgoing(e)))
    wire[e, 0], wire[e, 1] = (22 * x - 7 * y) % p_, (y - 3 * x) % p_
check("J3 it still undoes exactly", all(wire[key] == v for key, v in fresh.items()), f"{len(order)} events, {len(fresh)} new strands' values back, none wrong")

# ---- signals cross
ratios = {}
for k in (1, 2, 3):
    rule, e, ages = jw.Rule(jw.BASES[1], k), (1, 0), []
    wedge = -99
    while jw.rapidity(e) < 9 * jw.W:
        n = int(jw.rapidity(e) / jw.W + 1e-9)
        if n != wedge:
            wedge = n
            ages.append(jw.size(e) ** 0.5)
        e = jw.add(e, rule.right(e))
    ratios[k] = (ages[-1] / ages[2]) ** (1 / (len(ages) - 3))
fibs = {k: jw.fib(2 * k + 2) / jw.fib(2 * k) for k in (1, 2, 3)}
check("J4 signals now cross every wedge, each in the same ratio of ages: a ratio of Fibonacci numbers, where light takes φ²",
      all(abs(ratios[k] / fibs[k] - 1) < 0.03 for k in fibs), "; ".join(f"k = {k}: {ratios[k]:.3f} against {jw.fib(2*k+2)}/{jw.fib(2*k)} = {fibs[k]:.4f}" for k in fibs) + f"; light {jw.PHI**2:.4f}")
off = max(abs(jw.rapidity(jw.add(rule.left(e), rule.right(e))) - jw.rapidity(e)) for rule in [r1] for e in some)
check("J5 the joining brings back no shared frame: at each event the strands' arrow still points away from the beginning, to within half a wedge",
      off <= jw.W / 2 + 1e-9, f"largest lean {off:.3f} in rapidity, half a wedge {jw.W/2:.3f}")

# ---- ties
_, h0, rows0 = table(1, 0, 60)
top0 = max(t for row in rows0 for t, _ in row)
_, h1, rows1 = table(1, 1, 60)
_, h2, rows2 = table(2, 1, 60)
saved["unjoined"], saved["one"], saved["two"] = rows0, rows1, rows2
near = [t / e for row in rows1 for (t, e), g in zip(row, GAPS) if g <= 1.5]
check("J6 with one mark a wedge the tie follows the gap across wedge edges, at the value worked out from the rule with nothing fitted, up to a gap of 1.5",
      0.93 < min(near) and max(near) < 1.05, "tie over expected at gaps 0.5, 1, 1.5, two places: " + ", ".join(f"{x:.2f}" for x in near))
far = [rows1[i][-1][0] / 57 for i in (0, 1)]
check("J7 (a miss, kept) then it sticks: a cut can run back to the beginning along a wedge edge, where new strands start in step, at 4 strands per unit of age for both ends together",
      all(3.6 < x < 4.6 for x in far), f"at gap 4: {far[0]:.2f} and {far[1]:.2f} per unit of age; the unjoined history never ties more than {top0} strands, at any gap")
at25 = [[row[4][0] / row[4][1] for row in rows] for rows in (rows1, rows2)]
check("J8 two marks a wedge spread the starts more evenly, and the tie follows the gap further", min(at25[1]) > max(at25[0]),
      f"tie over expected at gap 2.5: one mark {at25[0][0]:.2f}, {at25[0][1]:.2f}; two marks {at25[1][0]:.2f}, {at25[1][1]:.2f}")


def lost(marks):
    """Share of the history, from the beginning, in which a first shared past no longer shows in the tie."""
    rule = jw.Rule(jw.BASES[marks], 1)
    ray = min(jw.ray_rate(rule, i * jw.W / 400) for i in range(400))
    lo, hi = -3.0, 3.0
    full = jw.expected(rule, lo, hi, 1.0, 1 / 400)
    leg = full[0] / (1 - exp(-full[1]))
    return 1 - 2 * ray / leg


ls = {m: lost(m) for m in (1, 2, 4)}
saved["lost"] = ls
check("J9 what is lost is only the earliest part of the history, and it shrinks as the marks get closer", ls[1] > ls[2] > ls[4] > 0,
      "; ".join(f"{m} mark(s): the first {100 * x:.0f}% of the age" for m, x in ls.items()))
json.dump(saved, open("results.json", "w"), indent=0)
print(f"{sum(results)} of {len(results)} checks pass")
raise SystemExit(0 if all(results) else 1)
