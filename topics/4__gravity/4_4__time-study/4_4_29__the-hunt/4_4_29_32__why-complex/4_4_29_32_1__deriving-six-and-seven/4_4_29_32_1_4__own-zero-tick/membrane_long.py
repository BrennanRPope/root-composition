"""Round 81, settling tests R1 to R3 run larger and longer, reported apart from the fixed runs. The wall is
the thread's as written in membrane.py with membrane_rerun.py's settings (width SW = 2.0, strength KW = 20, steps
DT = 0.01, wall mass 100 times the field energy), filled and judged as there: no new model. What changes is only the
size of the boxes and the number of swings, as membrane_rerun.py's notes ask.

The time step is membrane.run's, copied here so the wall's momentum can be read as well; the energy is checked at
every sample (every 50 steps) instead of every thousandth step. Energy check: the total kept within one part in ten
thousand (the fixed test), and the largest energy error kept under one percent of the swing's own energy (the wall's
largest energy of motion in its first two swings), since the swing is small next to the total.

Run with no arguments to run every case in parallel and write membrane_long.json; membrane_long_output.txt is what it
prints."""
import json, math, sys, pathlib, time
from multiprocessing import Pool
import numpy as np
here = pathlib.Path(__file__).parent
sys.path.insert(0, str(here))
import membrane as mb
mb.SW = 2.0; mb.DT = 0.01
M = 100.0

CASES = [  # name, test, boxes' width L, release x0 (two fifths of L), patterns a side, swings asked for
    ("R1-200", "R1", 200, 80, False, 400), ("R1-800", "R1", 800, 320, False, 100),
    ("R1-1600", "R1", 1600, 640, False, 40),
    ("R2-200", "R2", 200, 80, True, 400), ("R2-400", "R2", 400, 160, True, 200), ("R2-800", "R2", 800, 320, True, 100),
    ("R2-1600", "R2", 1600, 640, True, 60), ("R2-3200", "R2", 3200, 1280, True, 30),
    ("R3-40", "R3", 40, 16, True, 1000), ("R3-80", "R3", 80, 32, True, 500),
]


def run(wall, ticks, every=50):
    DT = mb.DT; P = 0.0; F, fw = wall.forces(); E0 = wall.energy()
    xs, Ks, dev = [], [], 0.0
    for s in range(int(ticks / DT)):
        wall.p += DT / 2 * F; P += DT / 2 * fw
        wall.u += DT * wall.p; wall.x += DT * P / M
        F, fw = wall.forces()
        wall.p += DT / 2 * F; P += DT / 2 * fw
        if s % every == 0:
            K = P * P / (2 * M); xs.append(wall.x); Ks.append(K)
            dev = max(dev, abs(wall.energy() + K - E0))
    return np.array(xs), np.array(Ks), dev, E0


def case(c):
    name, test, L, x0, spread, nsw = c
    t0 = time.time()
    wall = mb.Wall(L, float(x0)); EL, ER = 1 / x0, 1 / (L - x0); s_ = EL + ER
    mb.fill(wall, EL / s_, ER / s_, spread, np.random.default_rng(1))
    ticks = nsw * 1.15 * 4400 * L / 200
    x, K, dev, E0 = run(wall, ticks)
    sw = mb.swings(None, x)
    per = len(x) / max(1, len(sw))                       # samples per swing, roughly
    Kswing = float(K[: int(2 * per) + 1].max())
    return dict(name=name, test=test, L=L, x0=x0, swings=sw.tolist(), dev_abs=dev, E0=E0, Kswing=Kswing,
                ticks=ticks, seconds=time.time() - t0)


def judge(r):
    sw = np.array(r["swings"]); rel = sw / sw[:2].mean(); below = np.where(rel < 0.25)[0]
    back = bool(below.size and (rel[below[0]:] > 0.5).any()); last = rel[-2:].mean()
    v = {"R1": "passes: does not settle" if last >= 0.9 else "FAILS",
         "R2": "passes: settles and stays settled" if last < 0.25 and below.size and not back else "FAILS",
         "R3": "passes: the settling undoes itself" if below.size and back else "FAILS"}[r["test"]]
    returns = 0
    if below.size:                                       # times the swing comes back above one half after a low
        low = False
        for q in rel:
            if q < 0.25: low = True
            elif q > 0.5 and low: returns += 1; low = False
    return rel, last, below, back, returns, v


if __name__ == "__main__":
    with Pool(len(CASES)) as pool:
        res = pool.map(case, CASES)
    json.dump(res, open(here / "membrane_long.json", "w"))
    print("== Round 81, R1 to R3 larger and longer (wall width 2, strength 20, step 0.01, as membrane_rerun.py) ==")
    ok_all = True
    for r in res:
        rel, last, below, back, returns, v = judge(r)
        rel_e = r["dev_abs"] / r["E0"]; to_swing = r["dev_abs"] / r["Kswing"]
        e_ok = rel_e <= 1e-4 and to_swing < 0.01; ok_all &= e_ok
        print("  %-7s %4d cells, %7.0f ticks: %3d swings; last two over first two %.3f; lowest %.3f; after first "
              "below a quarter, highest %s; came back above a half %d times -> %s"
              % (r["name"], r["L"], r["ticks"], len(rel), last, rel.min(),
                 ("%.3f" % rel[below[0]:].max()) if below.size else "never below", returns, v))
        print("          energy error %.1e of the total, %.1e of the swing's energy -> %s  (%.0f s)"
              % (rel_e, to_swing, "kept" if e_ok else "NOT KEPT: this run is not a result", r["seconds"]))
    print("  energy kept within one part in ten thousand, and under 1 %% of the swing, in every run: %s" % ok_all)
