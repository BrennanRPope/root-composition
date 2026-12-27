"""Checks for 4.1.7.6: the page's numbers against the saved runs, and the plain facts on one small scatter. A few seconds, numpy only."""
import json, pathlib
from fractions import Fraction as Fr
import numpy as np
RUNS = pathlib.Path(__file__).resolve().parent / "runs"; got = lambda name: json.loads((RUNS / f"{name}.json").read_text()); TURN = np.arctan2(3, 4); out = []


def check(name, ok, words): out.append(ok); print("PASS" if ok else "FAIL", f" {name}: {words}")


first = {**got("gates_main"), **got("gates_big")}; second = {**got("table_main"), **got("table_dense")}; smooth = got("table_smooth"); mean = lambda y: float(np.mean(y))
rows = {"4,2": (90, 92), "4,8": (82, 83), "4,32": (79, 77), "8,2": (84, 95), "8,8": (73, 74), "8,32": (53, 51)}
strays = {k: (round(100 * mean(first[k]["single"])), round(100 * mean([r["wide"]["stray"] for r in second[k]]))) for k in rows}
check("S1", all(abs(a - b) <= 1 for k in rows for a, b in zip(rows[k], strays[k])), f"the page's table of strays, both tests, in percent: {strays}")
grown = {k: (float(np.exp(np.mean(np.log(v["grown"])))), float(np.exp(.75 * int(k.split(",")[0]) ** 2 * TURN / 4 / int(k.split(",")[1])))) for k, v in first.items()}
check("S2", all(abs(np.log(a / b)) < .03 if k.endswith(",128") else abs(np.log(a) / np.log(b) - 1) < .1 for k, (a, b) in grown.items()), "the whole, squared, grows by e to the power wait / (4 x events to a square), within a tenth of the exponent (at 128 to a square, where it hardly grows, within 3 percent of the whole): " + ", ".join(f"{k} grew {a:.3g} (rule {b:.3g})" for k, (a, b) in grown.items()))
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


R, W = tables(t, x); k = int(.8 * n); r, w = tables(t[:k], x[:k]); pair = got("table_exact")["4,2"]; miss = max(abs(p["quick"] - p["exact"]) for p in pair)
check("S6", miss < .002, f"second test: on {len(pair)} scatters of about a thousand events the quick way to the positive part gives the same strays as all the eigenvalues, to {100 * miss:.2f} of a percent")
change = lambda A, a: float(abs(A[:k, :k] - a).max() / abs(a).max())
check("S7", change(R, r) < 1e-12 < 1e-3 < change(W, w), f"leave out the last fifth of the events: the hop sums between earlier ones don't change, the second test's table does, by up to {change(W, w):.0%} of its largest entry")
year, planck_time, planck_mass = 3.156e7, 5.391e-44, 2.1764e-8; ages = [4 / (m / planck_mass) ** 3 * planck_time / year for m in (9.109e-31, 1.6726e-27)]
check("S8", ages[0] > 1e16 and ages[1] < 1e8, f"with one event to each Planck length and Planck time the rule makes the whole, squared, grow by e in {ages[0]:.1e} years for an electron and {ages[1]:.1e} for a proton, in one line of space")
dense = second["8,32"]; found = [mean([r["wide"]["found"][q] for r in dense]) for q in (0, 3)]; sides = [abs(r[a]["wide"]["stray"] - r["snug"]["wide"]["stray"]) for v in got("table_edge").values() for a in ("larger", "diamond") for r in v]
box = max(abs(mean([r[a]["wide"]["stray"] - r["snug"]["wide"]["stray"] for r in v])) for v in got("table_edge").values() for a in ("larger", "diamond")); moving = [mean([r[0] if isinstance(r, list) else r for r in extra["moving"]]), mean(first["8,32"]["single"])]
said = {"average at 8, 32 and 128 to a square": [first[k]["average"] for k in ("8,8", "8,32", "8,128")], "average at 2": [first["8,2"]["average"]], "one scatter at 128": [mean(first["8,128"]["single"])], "a clock found, first and last row": found, "a larger or other box": [box], "a moving clock, and one at rest": moving}
read = {k: [round(100 * y) for y in v] for k, v in said.items()}
check("S9", read == {"average at 8, 32 and 128 to a square": [37, 37, 36], "average at 2": [87], "one scatter at 128": [41], "a clock found, first and last row": [82, 67], "a larger or other box": [3], "a moving clock, and one at rest": [48, 53]}, f"the page's other shares, in percent: {read}")


def in_fractions(seed, side, events=40, begun=10):
    """One small scatter in whole-number light readings and exact fractions: hop 1/2, stop -1/3 and `side` sideways. The area swept across the moment after each event once the start is done; twice the net from pairs; and whether they agree."""
    g = np.random.default_rng(seed); u = [2 * int(z) for z in g.permutation(4 * events)[:events]]; v = [2 * int(z) + 1 for z in g.permutation(4 * events)[:events]]; order = sorted(range(events), key=lambda i: u[i] + v[i]); half, net, areas, nets = {}, Fr(0), [], []
    for c, i in enumerate(order):
        come = [sum((half[j][q] for j in half if u[j] < u[i] and v[j] < v[i]), Fr(0)) for q in (0, 1)]; start = [int(z) for z in g.integers(-3, 4, 2)] if c < begun else (0, 0)
        half[i] = ((start[0] - come[0] / 3 - side * come[1]) / 2, (start[1] - come[1] / 3 + side * come[0]) / 2); net += come[0] * half[i][1] - half[i][0] * come[1]
        if c >= begun - 1:
            T = u[i] + v[i] + 1; line = sorted([(2 * v[j] - T, 1, j) for j in half] + [(T - 2 * u[j], -1, j) for j in half]); f, area = [Fr(0), Fr(0)], Fr(0)
            for _, way, j in line: q = half[j]; area += f[0] * q[1] - q[0] * f[1]; f = [f[0] + way * q[0], f[1] + way * q[1]]
            areas.append(area); nets.append(2 * net)
    return areas, nets


plain, turned = [in_fractions(k, Fr(0)) for k in range(20)], [in_fractions(k, Fr(1, 5)) for k in range(20)]
lone = [in_fractions(k, Fr(0), begun=1) for k in range(10)]
check("S10", all(set(a) == {0} for a, _ in lone) and all(a == b for a, b in plain + turned) and all(len(set(a)) == 1 for a, _ in plain) and all(len(set(a)) > 1 for a, _ in turned), f"in exact fractions, on {len(plain)} small scatters: the area swept across each moment is twice the net of the pairs, and no stop changes it. With a sideways part in the stops it changes on each of them. From a start at one event it is nought throughout")
kept = got("net_kept"); still = max(v["worst"] for k, v in kept.items() if k != "16,2"); seen = max(v["moving"] for k, v in kept.items() if v["moving"] is not None and k != "16,2")
check("S11", still < 1e-12 and seen < 1e-12 and kept["16,2"]["worst"] < 1e-5 and min(v["sideways_least"] for v in kept.values()) > .1, f"real sizes, {sum(v['scatters'] for v in kept.values())} scatters: at rest the net changes by at most {still:.0e} of itself and for a moving observer by {seen:.0e} ({kept['16,2']['worst']:.0e} where the whole grew millions of times: rounding). Turned stops change it by at least {min(v['sideways_least'] for v in kept.values()):.0%}")
kind = {k: np.array(v) for k, v in got("net_kinds").items()}; gain = {k: v[2] - v[0] for k, v in kind.items()}
check("S12", all(abs(g[:, 0] / g[:, 1] - 1).max() < .06 for g in gain.values()) and all((np.diff(v[2, :, 0]) > .02).all() for v in kind.values()), "forward and backward arrows grow by the same amount, in shares of the net and down to waves 2, 1/2 and 1/8 long: " + "; ".join(f"{k}: " + ", ".join(f"{a:.2f} and {b:.2f}" for a, b in g) for k, g in gain.items()))
alone = got("net_straight"); reach = {k: (round(100 * min(v)), round(100 * max(v))) for k, v in alone.items()}
check("S13", reach["8,8"][0] < 90 and reach["8,32"][0] > 85 and abs(np.array(alone["8,128"]) - .985).max() < .02, f"share of the net in the straight region at the end, on single scatters, least and most in percent: {reach}")
many = {**got("net_mean"), **got("net_loose")}; near = lambda k, base: abs(many[k]["straight"] - many[base]["straight"]) < 3 * (many[k]["error"] ** 2 + many[base]["error"] ** 2) ** .5
check("S14", all(near(k, "4,2000") for k in ("4,2", "4,8")) and all(near(k, "8,1000") for k in ("8,2", "8,8", "8,32")), "the same share for the net averaged over scatters, in percent, and beside it for the arrows' squares: " + ", ".join(f"{k} {100 * v['straight']:.1f} +- {100 * v['error']:.1f} ({100 * v['squares_straight']:.0f})" for k, v in many.items()))
g = np.random.default_rng(3); place, step, areas = [Fr(5), Fr(0)], [Fr(1), Fr(2)], set()
for _ in range(60): areas.add(place[0] * step[1] - step[0] * place[1]); place = [a + b for a, b in zip(place, step)]; pull = Fr(int(g.integers(-9, 4)), 10); step = [b + pull * a for a, b in zip(place, step)]
check("S15", areas == {Fr(10)}, "a body pulled toward a center by any strength, in or out, sweeps the same area at each of 60 steps, in exact fractions")
again = np.array(got("gates_again")["observers"]); more = again[:, 1] - again[:, 0]; tile = got("gates_smooth"); arrows = lambda k: float(np.load(RUNS / f"arrows_gates_{k}.npz")["stray"]); four = lambda name, k: got(name)[k][0]["wide"]["passed"][3]; drawn = np.array(got("net_picture")["rows"])
said = {"se1": [100 * arrows("loose"), 100 * arrows("dense")], "se2, tiles": [100 * tile["tiles"][k] for k in ("4", "8", "16")], "tiles cut in eight": [100 * tile["finer"]["8"]], "se3": [100 * four("table_loose", "8,8"), 100 * four("table_dense", "8,32"), 100 * got("table_smooth")["8"]["wide"]["passed"][3]],
        "se4, in tenths": [10 * y for y in (drawn[0, 0], drawn[-1, 0], drawn[0, 1], drawn[-1, 1])], "growth at 41, 2 to a square": [grown["8,2"][0]], "strays seen by a moving observer at 41, more or less": [100 * abs(more.mean())]}
read = {k: [round(y) for y in v] for k, v in said.items()}
check("S16", read == {"se1": [74, 40], "se2, tiles": [59, 30, 10], "tiles cut in eight": [36], "se3": [7, 32, 88], "se4, in tenths": [11, 41, 1, 30], "growth at 41, 2 to a square": [44], "strays seen by a moving observer at 41, more or less": [1]}, f"the numbers under the pictures, in percent where nothing else is said: {read}")
print("all pass" if all(out) else f"{out.count(False)} failed"); print(f"{sum(out)}/{len(out)}")
