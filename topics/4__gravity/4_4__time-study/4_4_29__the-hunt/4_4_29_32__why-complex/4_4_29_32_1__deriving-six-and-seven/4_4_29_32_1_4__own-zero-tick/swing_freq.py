"""Round 80, the particle question (second run: the first timed the pattern's fast shake instead of the swing, and
put the four-to-one balance in the wrong place; both fixed before any result was read as a finding), run as fixed in the README before computing. One pattern a side (round 79's model,
wall_energy.py); the wall released at several distances off the balance; the swing period measured from the times
between the wall's turning points, and compared with the spring estimate, the square root of the push's slope over the
wall's mass."""
import math, sys, pathlib
import numpy as np
sys.path.insert(0, str(pathlib.Path(__file__).parent))
from wall_energy import Line, box_modes, run, DT


def energy_at(L, x, Ja, Jb):
    nL = math.ceil(x) - 1; mR = math.floor(x) + 1
    wa, _ = box_modes(nL, x - nL); wb, _ = box_modes(L - mR, mR - x)
    return Ja * wa[0] + Jb * wb[0]


traces = {}


def case(L, Ea, Eb, off, M=100.0, periods=3):
    # balance: least total at fixed counts (smooth rates, widths in the ratio of the square roots of the counts)
    line0 = Line(L, L / 2.0)
    bal = L * Ea / (Ea + Eb)     # at the balance the widths are in the ratio of the energies (a/b = sqrt(Ja/Jb) = Ea/Eb)
    line = Line(L, bal - off)
    for side, E in (("L", Ea), ("R", Eb)):
        if side == "L":
            n, l, sl, flip = line.nL, line.lL(), slice(1, line.nL + 1), False
        else:
            n, l, sl, flip = L - line.mR, line.lR(), slice(line.mR, L), True
        w, vec = box_modes(n, l)
        v = vec[::-1, 0] if flip else vec[:, 0]
        # counts fixed by the energy each box has at the balance
        wb_, _ = box_modes(*( (math.ceil(bal) - 1, bal - (math.ceil(bal) - 1)) if side == "L"
                               else (L - (math.floor(bal) + 1), math.floor(bal) + 1 - bal)))
        J = E / wb_[0]
        line.u[sl] = v * math.sqrt(2 * J / w[0])
    Ja = Ea / box_modes(math.ceil(bal) - 1, bal - (math.ceil(bal) - 1))[0][0]
    Jb = Eb / box_modes(L - (math.floor(bal) + 1), math.floor(bal) + 1 - bal)[0][0]
    h = 0.5
    k = (energy_at(L, bal + h, Ja, Jb) - 2 * energy_at(L, bal, Ja, Jb) + energy_at(L, bal - h, Ja, Jb)) / h ** 2
    T_spring = 2 * math.pi / math.sqrt(k / M)
    rows, _ = run(line, M, 0.0, lambda l: False, int(periods * T_spring / DT), every=20)
    t = np.array([r[0] for r in rows]); x = np.array([r[1] for r in rows])
    # smooth out the pattern's fast shake (a few hundred ticks), then time the crossings of the mean going up
    win = max(1, int(200 / (20 * DT)))
    xs = np.convolve(x, np.ones(win) / win, mode="valid"); ts = t[win // 2: win // 2 + len(xs)]
    m = xs.mean(); up = np.where((xs[:-1] < m) & (xs[1:] >= m))[0]
    T = np.diff(ts[up]).mean() if len(up) >= 2 else float("nan")
    traces[(L, Ea, off, M)] = (t, x - bal)
    return T, T_spring, bal


print("== F1: one pattern a side, 200 cells, counts one to one, wall mass 100 times the field energy ==")
Ts = {}
for off in (5, 10, 15, 20):
    T, Tsp, bal = case(200, 0.5, 0.5, off); Ts[off] = T
    print("  released %2d cells off the balance (%.1f): period %.0f ticks; spring estimate %.0f" % (off, bal, T, Tsp))
v = list(Ts.values())
f1 = max(v) / min(v) - 1
print("  periods differ by up to %.1f%% -> %s" % (100 * f1, "passes: its own rate" if f1 <= 0.05 else "FAILS"))

print("\n== F2: does the rate belong to the wall alone? ==")
T200 = Ts[10]
T400, Tsp400, _ = case(400, 0.5, 0.5, 10)
T41, Tsp41, bal41 = case(200, 2 / 3, 1 / 3, 10)
TM, TspM, _ = case(200, 0.5, 0.5, 10, M=400.0)
print("  boxes twice as wide: period %.0f (spring estimate %.0f), %.2f times the 200-cell period" % (T400, Tsp400, T400 / T200))
print("  counts four to one (balance %.1f): period %.0f (spring estimate %.0f), %.2f times" % (bal41, T41, Tsp41, T41 / T200))
print("  wall mass four times larger (information): period %.0f (spring estimate %.0f), %.2f times" % (TM, TspM, TM / T200))
f2 = max(abs(T400 / T200 - 1), abs(T41 / T200 - 1))
print("  -> %s" % ("passes: the wall's own rate" if f2 <= 0.05 else
                   "FAILS: the rate belongs to the wall and its boxes together (the push's slope over the wall's mass)"))
