"""Checks for page 4.4.37: every event keeps an account, and the log writes a new event where an account fills up. Needs only
numpy; about 40 seconds."""
import json
import numpy as np
from accounts import Accounts, bend

results = []


def check(name, ok, detail):
    results.append(bool(ok))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}: {detail}", flush=True)


PLACES, PER, ROWS = 100, 40, 1400
WIDE, ON = (36.7, 43.3, 50, 57.1, 64), (47.2, 48.4, 50, 51.7, 52.9)
none, all_, clump = [0] * PLACES, [1] * PLACES, [1.0 * (46 <= i < 54) for i in range(PLACES)]


def silver(n):
    return np.arange(n) * (2 ** 0.5 - 1) % 1.0


def patches(h, xs):
    return [bend(h, a, x, 1390)[:2] for x in xs for a in (10, 300)]


def slope(pairs, pull):
    m, e = np.array([p[0] for p in pairs]), np.array([-2 * pull * p[1] for p in pairs])
    s = (m * e).sum() / (e * e).sum()
    return s, float(np.sqrt(((m - s * e) ** 2).sum() / (len(m) - 1) / (e * e).sum()))


saved = {}
flat = Accounts(PLACES, PER, [0.06] * PLACES, none, 0, ROWS)
check("W1 the accounts are whole numbers, and splitting neither makes nor loses any room or any gain", flat.exact, f"{ROWS} rows, exactly")
count = [(int(np.searchsorted(x, 65) - np.searchsorted(x, 35)) / 30, PER + 0.06 * t) for t, x in enumerate(flat.rows)]
worst = max(abs(a - b) for a, b in count)
check("W2 the count of events keeps step with the room, though no event knows the count", worst < 0.5, f"over {ROWS} rows a place grows from 40 to {count[-1][0]:.1f} events and is never more than {worst:.2f} off a straight line")
saved["count"] = [count[t][0] for t in range(0, ROWS + 1, 20)]

near = Accounts(20, PER, [0.1] * 20, [0] * 20, 0, 200)
far = Accounts(20, PER, [0.1] * 12 + [0.3] * 8, [0] * 20, 0, 200)
edge = 12 * PER
same, moved = True, False
for t in range(1, 201):
    a, b = near.cum[t], far.cum[t]
    ray = near.follow(0, edge, "L")[t]
    same &= np.array_equal(a[:max(1, ray - 1)], b[:max(1, ray - 1)])
    moved |= not np.array_equal(a[:min(len(a), len(b))], b[:min(len(a), len(b))])
check("W3 it looks only at what arrives: change the accounts on the right, and nothing changes left of the light ray from there", same and moved, "200 rows, event by event")

rows = {}
for name, first in (("golden", None), ("silver", silver)):
    kw = {} if first is None else {"first": first}
    a = flat if first is None else Accounts(PLACES, PER, [0.06] * PLACES, none, 0, ROWS, **kw)
    b = Accounts(PLACES, PER, [0.03 + 0.0006 * i for i in range(PLACES)], none, 0, ROWS, **kw)
    c = Accounts(PLACES, PER, [0.06] * PLACES, all_, 4e-5, ROWS, **kw)
    d = Accounts(PLACES, PER, [0.1] * PLACES, clump, 7e-5, ROWS, **kw)
    rows[name] = (patches(a, WIDE) + patches(b, WIDE), patches(c, WIDE), patches(d, ON), patches(d, (30, 34, 37, 63, 67, 70)))
    if first is None:
        x = d.rows[-1]
        saved["profile"] = [int(v) for v in np.histogram(x, bins=PLACES, range=(0, PLACES))[0][20:80]]
nothing = {k: np.array([m for m, _ in v[0]]) for k, v in rows.items()}
check("W4 with nothing there, space grows and stays flat", all(abs(m.mean()) < 0.02 and m.std() < 0.05 for m in nothing.values()),
      "; ".join(f"{k} start: average bend {m.mean():+.3f}, scatter {m.std():.3f}" for k, m in nothing.items()))
s = {k: slope(v[1], 4e-5) for k, v in rows.items()}
check("W5 content everywhere bends every patch by minus two times the pull times the turns inside, nothing fitted", all(abs(q[0] - 1) < 0.08 for q in s.values()),
      "measured over expected: " + "; ".join(f"{k} {q[0]:.2f} ± {q[1]:.2f}" for k, q in s.items()))
s = {k: slope(v[2], 7e-5) for k, v in rows.items()}
side = {k: np.array([m for m, _ in v[3]]) for k, v in rows.items()}
check("W6 a clump bends space where it is, and not beside it", all(abs(q[0] - 1) < 0.12 for q in s.values()) and all(abs(m.mean()) < 0.03 for m in side.values()),
      "measured over expected: " + "; ".join(f"{k} {q[0]:.2f} ± {q[1]:.2f}" for k, q in s.items()) + "; beside: " + "; ".join(f"{m.mean():+.3f}" for m in side.values()))
saved["dots"] = {n: [[-2 * p * v, m] for r in rows.values() for m, v in r[i]] for n, i, p in (("none", 0, 0), ("even", 1, 4e-5), ("clump", 2, 7e-5))}

# ---- misses, kept
bad = Accounts(PLACES, PER, [0.06] * PLACES, none, 0, ROWS, steady=False)
m = np.array([q for q, _ in patches(bad, WIDE)])
wave = [int(np.searchsorted(x, 65) - np.searchsorted(x, 35)) / 30 for x in bad.rows]
saved["wave"] = [wave[t] for t in range(0, ROWS + 1, 20)]
off = max(abs(w - PER - 0.06 * t) for t, w in enumerate(wave))
check("W7 (a miss, kept) if the first accounts are as often nearly full as nearly empty, events split in waves and empty space looks bent", m.mean() > 0.1 and off > 1.5,
      f"average bend {m.mean():+.2f} with nothing there; the count strays {off:.1f} events a place from a straight line")
run = Accounts(PLACES, PER, [0.1] * PLACES, clump, 7e-5, ROWS, hand="right")
q = slope(patches(run, ON), 7e-5)
check("W8 (a miss, kept) if the account always goes along with the right-hand strand, it leaves at light speed and the clump's pull is smeared", q[0] < 0.9, f"measured over expected {q[0]:.2f} ± {q[1]:.2f}")
json.dump(saved, open("results.json", "w"))
print(f"{sum(results)} of {len(results)} checks pass")
raise SystemExit(0 if all(results) else 1)
