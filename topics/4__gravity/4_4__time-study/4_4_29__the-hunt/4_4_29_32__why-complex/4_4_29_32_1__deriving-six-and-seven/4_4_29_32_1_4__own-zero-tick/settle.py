"""Round 80: why the wall never settles, run as fixed in the README before computing. Round 79's model (wall_energy.py):
two boxes sharing a free wall with inertia 100 times the field energy, released off the balance point. S1: one pattern
a side. S2: energy spread evenly over all patterns, random phases. S3: the same in a small pair of boxes. The swing is
the wall's energy of motion averaged over one starting swing period. G1 to G3: is the swinging wall a gluon?"""
import math, sys, pathlib
import numpy as np
sys.path.insert(0, str(pathlib.Path(__file__).parent))
from wall_energy import Line, box_modes, run, C2, DT


def fill(line, side, E_box, spread, rng):
    if side == "L":
        n, l, sl = line.nL, line.lL(), slice(1, line.nL + 1); flip = False
    else:
        n, l, sl = line.L - line.mR, line.lR(), slice(line.mR, line.L); flip = True
    w, vec = box_modes(n, l)
    if flip:
        vec = vec[::-1]
    e = np.zeros(n)
    if spread:
        e[:] = E_box / n; ph = rng.uniform(0, 2 * np.pi, n)
    else:
        e[0] = E_box; ph = np.zeros(n)
    A = np.sqrt(2 * e) / w
    line.u[sl] = vec @ (A * np.cos(ph)); line.p[sl] = vec @ (-A * w * np.sin(ph))


def swing_case(L, x0, spread, periods, seed=1):
    rng = np.random.default_rng(seed)
    line = Line(L, float(x0)); E = 1.0; M = 100 * E
    fill(line, "L", E / 2, spread, rng); fill(line, "R", E / 2, spread, rng)
    a = b = L / 2
    T0 = 2 * math.pi / math.sqrt((E / 2 / a ** 2 + E / 2 / b ** 2) / M)
    every = 100
    rows, P = run(line, M, 0.0, lambda l: False, int(periods * T0 / DT), every=every)
    r = np.array(rows); t, x, Ef, Kw = r.T
    win = max(1, int(round(T0 / (every * DT))))
    sw = np.convolve(Kw, np.ones(win) / win, mode="valid")      # swing, averaged over one starting period
    first, last = sw[:win].mean(), sw[-win:].mean()
    tot = Ef + Kw
    return dict(t=t, x=x, Kw=Kw, sw=sw, win=win, T0=T0, first=first, last=last,
                drift=np.abs(tot / tot[0] - 1).max(), n=line.nL)


out = {}
print("== S1: one pattern a side, 200 cells, released 20 off the balance, 20 starting periods ==")
c = swing_case(200, 80, False, 20); out["S1"] = c
print("  starting period %.0f ticks; swing over the last two periods %.4f of the first two; energy kept within %.3f%%"
      % (c["T0"], c["last"] / c["first"], 100 * c["drift"]))
print("  -> %s" % ("passes: does not settle" if c["last"] >= 0.9 * c["first"] else "FAILS"))

print("\n== S2: every pattern a side, 200 cells, same release, 20 starting periods ==")
c = swing_case(200, 80, True, 20); out["S2"] = c
rel = c["sw"] / c["first"]
below = np.where(rel < 0.25)[0]
back = below.size and (rel[below[0]:] > 0.5).any()
print("  swing over the last two periods %.4f of the first two; lowest %.4f, highest after the start %.4f; "
      "energy kept within %.3f%%" % (c["last"] / c["first"], rel.min(), rel[c["win"]:].max(), 100 * c["drift"]))
ok = c["last"] < 0.25 * c["first"] and below.size and not back
print("  -> %s" % ("passes: settles, and stays settled for the run" if ok else "FAILS"))

print("\n== S3: every pattern a side, 40 cells, released 4 off the balance, 40 starting periods ==")
c = swing_case(40, 16, True, 40); out["S3"] = c
rel = c["sw"] / c["first"]
below = np.where(rel < 0.25)[0]
back = bool(below.size and (rel[below[0]:] > 0.5).any())
print("  swing: lowest %.4f of its start, then highest %.4f; last two periods %.4f; energy kept within %.3f%%"
      % (rel.min(), rel[below[0]:].max() if below.size else float("nan"), c["last"] / c["first"], 100 * c["drift"]))
print("  -> %s" % ("passes: the settling undoes itself" if below.size and back else "FAILS"))

print("\n== G1 to G3: is the swinging wall a gluon? ==")
L = 200


def field_energy(x, Ja=1.0, Jb=1.0):
    nL = math.ceil(x) - 1; mR = math.floor(x) + 1
    wa, _ = box_modes(nL, x - nL); wb, _ = box_modes(L - mR, mR - x)
    return Ja * wa[0] + Jb * wb[0]


h = 0.25
push = {d: -(field_energy(100 + d + h) - field_energy(100 + d - h)) / (2 * h) for d in (10, 20, 30, 40)}
spread = max(abs(v) for v in push.values()) / min(abs(v) for v in push.values())
print("  G1: push back toward the balance at 10, 20, 30, 40 cells off: %s; largest over smallest %.2f -> %s"
      % (", ".join("%.3g" % abs(v) for v in push.values()), spread,
         "passes: tube-like" if spread <= 1.2 else "FAILS: the push grows with the distance, a spring, not a tube"))
s10 = field_energy(110) - field_energy(100); s20 = field_energy(120) - field_energy(100)
ratio = s20 / s10
whole = abs(ratio - round(ratio)) < 0.01 and round(ratio) != 4
print("  G2: swing energy released 20 off over released 10 off: %.4f (smooth would be 4 for a spring) -> %s"
      % (ratio, "passes: whole steps" if whole else "FAILS: the swing comes in any size, no whole count, no colour"))
print("  G3: recorded, not computed: the wall has a mass, put in by hand in round 79; a gluon has none -> FAILS")

print("\n== Rerun after S1's miss, reported apart: the swing's reach, swing by swing ==")
print("  (S1 to S3 averaged over a starting period estimated at %.0f ticks; the measured period, swing_freq.py, is"
      " about 4400, so each window held about one and a half swings)" % out["S1"]["T0"])
c = out["S1"]; t, x = c["t"], c["x"]
win = max(1, int(200 / (100 * DT)))
xs = np.convolve(x, np.ones(win) / win, mode="valid")
m = xs.mean(); up = np.where((xs[:-1] < m) & (xs[1:] >= m))[0]
reach = [xs[up[i]:up[i + 1]].max() - xs[up[i]:up[i + 1]].min() for i in range(len(up) - 1)]
print("  S1 swing reach (high to low) for each whole swing: %s" % ", ".join("%.2f" % r for r in reach))
print("  last two over first two, in energy (reach squared): %.4f" % (np.mean(np.square(reach[-2:])) / np.mean(np.square(reach[:2]))))
