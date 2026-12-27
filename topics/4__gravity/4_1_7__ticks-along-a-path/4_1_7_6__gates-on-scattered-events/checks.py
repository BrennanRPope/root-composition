"""Checks for 4.1.7.6: the page's numbers against the saved runs, and the plain facts on one small scatter. A second or two, numpy only."""
import json, pathlib
import numpy as np
RUNS = pathlib.Path(__file__).resolve().parent / "runs"; got = lambda name: json.loads((RUNS / f"{name}.json").read_text()); TURN = np.arctan2(3, 4); out = []


def check(name, ok, words): out.append(ok); print("PASS" if ok else "FAIL", f" {name}: {words}")


first = {**got("gates_main"), **got("gates_big")}; second = {**got("table_main"), **got("table_dense")}; smooth = got("table_smooth"); mean = lambda y: float(np.mean(y))
rows = {"4,2": (90, 92), "4,8": (82, 83), "4,32": (79, 77), "8,2": (84, 95), "8,8": (73, 74), "8,32": (53, 51)}
strays = {k: (round(100 * mean(first[k]["single"])), round(100 * mean([r["wide"]["stray"] for r in second[k]]))) for k in rows}
check("S1", all(abs(a - b) <= 1 for k in rows for a, b in zip(rows[k], strays[k])), f"the page's table of strays, both tests, in percent: {strays}")
grown = {k: (float(np.exp(np.mean(np.log(v["grown"])))), float(np.exp(.75 * int(k.split(",")[0]) ** 2 * TURN / 4 / int(k.split(",")[1])))) for k, v in first.items()}
check("S2", all(abs(np.log(a) / np.log(b) - 1) < .35 or abs(np.log(a / b)) < .03 for a, b in grown.values()), "the whole, squared, grows by e to the power wait / (4 x events to a square): " + ", ".join(f"{k} grew {a:.3g} (rule {b:.3g})" for k, (a, b) in grown.items()))
extra = got("gates_extra"); points = extra["point"] + [r["point"]["stray"] for v in second.values() for r in v]
check("S3", min(points) > .7, f"a start at one event doesn't go straight: at least {min(points):.0%} strays on each of {len(points)} runs")
pairs = np.array(got("gates_small")["observers"]); gap = pairs[:, 1] - pairs[:, 0]
check("S4", abs(gap.mean()) < 2 * gap.std(ddof=1) / len(gap) ** .5, f"a moving observer: strays differ by {100 * gap.mean():.2f} of a percent on {len(gap)} scatters, with a standard error of {100 * gap.std(ddof=1) / len(gap) ** .5:.2f}")
edge = [r for v in got("table_edge").values() for r in v]; shift = lambda r: max(abs(a - b) for g in ("found", "passed") for a, b in zip(r["later"]["wide"][g][:3], r["snug"]["wide"][g][:3])); moved = [shift(r) for r in edge]
check("S5", .005 < min(moved) and max(moved) < .05, f"second test: later events change the odds of earlier ones by {100 * min(moved):.0f} to {100 * max(moved):.0f} points in a hundred")

rng = np.random.default_rng(6); n = 700; rho = 2.; side = (n / rho) ** .5; t, x = rng.uniform(0, side, n), rng.uniform(-side / 2, side / 2, n); o = np.argsort(t); t, x = t[o], x[o]


def tables(t, x):
    """Hop sums on one scatter: hops from each event (column) to later ones (row), hop 1/2, stop -1/rho; and the positive part of later less earlier."""
    C = (t[:, None] - t[None] > abs(x[:, None] - x[None])).astype(float); R = np.linalg.solve(np.eye(len(t)) + C / (2 * rho), C / 2); val, vec = np.linalg.eigh(-1j * (R - R.T)); return R, (vec * np.maximum(val, 0)) @ vec.conj().T


R, W = tables(t, x); k = int(.8 * n); r, w = tables(t[:k], x[:k]); size = np.sqrt(np.outer(np.diag(W).real, np.diag(W).real)); worst = float((abs(W) / size)[~np.eye(n, dtype=bool)].max())
check("S6", worst <= 1 + 1e-9, f"one scatter of {n} events: in the second test no odds between two events pass one (the most is {worst ** 2:.2f})")
change = lambda A, a: float(abs(A[:k, :k] - a).max() / abs(a).max())
check("S7", change(R, r) < 1e-12 < 1e-3 < change(W, w), f"leave out the last fifth of the events: the hop sums between earlier ones don't change, the second test's table does, by up to {change(W, w):.0%} of its largest entry")
year, planck_time, planck_mass = 3.156e7, 5.391e-44, 2.1764e-8; ages = [4 / (m / planck_mass) ** 3 * planck_time / year for m in (9.109e-31, 1.6726e-27)]
check("S8", ages[0] > 1e16 and ages[1] < 1e8, f"with one event to each Planck square the rule makes the whole, squared, grow by e in {ages[0]:.1e} years for an electron and {ages[1]:.1e} for a proton, in one line of space")
print("all pass" if all(out) else f"{out.count(False)} failed"); print(f"{sum(out)}/{len(out)}")
