"""Round 83: the muon's gap at second order, run as fixed in the README before computing. Reading: the rule (Koide's
two thirds, phase two ninths) holds for each lepton's running mass at its own scale in the theory with only the lighter
leptons active; the measured (pole) mass is that mass times 1 + delta, with
  delta = alpha_l / pi + (alpha / pi)^2 * sum over lighter leptons of d3 * (1 - (4/3) Delta(r)),
alpha_l the coupling run up to the lepton's own mass by the lighter leptons' loops (one loop, from alpha at zero),
d3 = -(71/96 + pi^2/12) per lighter lepton, Delta(r) = (pi^2/8) r - 0.597 r^2 + 0.230 r^3 its mass correction, r the
lighter lepton's mass over this one's (Gray, Broadhurst, Grafe and Schilcher 1990, with the electric charge factors).
Terms the same for all three leptons cancel in the ratios and are left out."""
import math

ME, MMU, MTAU, DTAU = 0.51099895000, 105.6583755, 1776.93, 0.09
ALPHA = 1 / 137.035999084
A = ALPHA / math.pi
D3 = -(71 / 96 + math.pi ** 2 / 12)


def clean_ratios(d=2 / 9):
    m = sorted((1 + math.sqrt(2) * math.cos(d + 2 * math.pi * n / 3)) ** 2 for n in range(3))
    return m[1] / m[0], m[2] / m[0]


def Delta(r):
    return math.pi ** 2 / 8 * r - 0.597 * r ** 2 + 0.230 * r ** 3


def delta(m, lighter):
    alpha_l = ALPHA / (1 - ALPHA / (3 * math.pi) * sum(math.log(m ** 2 / x ** 2) for x in lighter))
    run = alpha_l / math.pi - A                       # the part of the first-order term that differs between leptons
    loops = A ** 2 * sum(D3 * (1 - 4 / 3 * Delta(x / m)) for x in lighter)
    return A + run + loops, run, loops


de, re_, le = delta(ME, [])
dm, rm, lm = delta(MMU, [ME])
dt, rt, lt = delta(MTAU, [ME, MMU])
print("== The second-order factors (pole over clean, minus one) ==")
for nm, (d, r, l) in (("electron", (de, re_, le)), ("muon", (dm, rm, lm)), ("tau", (dt, rt, lt))):
    print("  %-8s first order %.6f; running coupling adds %+.2f per million; lighter-lepton loops add %+.2f per million"
          % (nm, A, 1e6 * r, 1e6 * l))
cm, ct = clean_ratios()
pm = cm * (1 + dm) / (1 + de)
pt = ct * (1 + dt) / (1 + de) * ME
R = MMU / ME
print("\n== The test ==")
print("  clean rule: muon over electron %.5f (%.1f per million from measured); tau %.3f MeV" % (cm, 1e6 * (cm / R - 1), ct * ME))
print("  with second order: muon over electron %.5f (%.1f per million from measured, needed within 1); tau %.3f MeV "
      "(measured %.2f +- %.2f)" % (pm, 1e6 * (pm / R - 1), pt, MTAU, DTAU))
ok = abs(pm / R - 1) <= 1e-6 and abs(pt - MTAU) <= DTAU
print("  -> %s" % ("passes" if ok else "FAILS: the second-order shift is %+.1f per million against the %+.1f needed"
                   % (1e6 * ((1 + dm) / (1 + de) - 1), 1e6 * (R / cm - 1))))
print("  the two parts separately: running coupling %+.1f per million, lighter-lepton loop %+.1f per million"
      % (1e6 * rm, 1e6 * lm))
