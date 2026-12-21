"""Round 82: the muon's small gap, run as fixed in the README before computing. Koide's ratio at two thirds and the
phase at two ninths of a radian; candidates for the ten-parts-per-million gap in the muon-to-electron ratio, each
judged by how far it moves the ratio (needed: within one part per million of the measured value) and whether the tau
stays inside its measured error. Masses: CODATA 2018 electron and muon, Particle Data Group 2024 tau."""
import math

ME, MMU, MTAU, DTAU, MZ = 0.51099895000, 105.6583755, 1776.93, 0.09, 91187.6
ALPHA = 1 / 137.035999084
R_MEAS = MMU / ME


def masses(d, Q=2 / 3):
    """Square roots of the masses as 1 + sqrt(2) cos(d + 2 pi n / 3), Koide's ratio two thirds; sorted ratios to the lightest."""
    m = sorted((1 + math.sqrt(2) * math.cos(d + 2 * math.pi * n / 3)) ** 2 for n in range(3))
    return m[1] / m[0], m[2] / m[0]


def phase_and_Q(m):
    """Koide's ratio and the phase that three masses give."""
    s = [math.sqrt(x) for x in m]; Q = sum(m) / sum(s) ** 2
    mu = sum(s) / 3
    # sqrt(m_n) = mu (1 + r cos(d + 2 pi n / 3)), with r = sqrt(2) when Q = 2/3; read d from the electron (lightest)
    r = math.sqrt(2 * (3 * Q - 1)) if 3 * Q > 1 else 0.0
    c = (s[0] / mu - 1) / r
    # the electron's slot: d + 2 pi / 3 has cosine c (the lightest mass, its cosine near minus one over root two)
    d = math.acos(c) - 2 * math.pi / 3
    return Q, d


r29, t29 = masses(2 / 9)
print("== The target ==")
print("  two ninths: muon over electron %.5f (measured %.7f, off by %.1f parts per million); tau %.3f MeV "
      "(measured %.2f +- %.2f)" % (r29, R_MEAS, 1e6 * (r29 / R_MEAS - 1), t29 * ME, MTAU, DTAU))
Q0, d0 = phase_and_Q([ME, MMU, MTAU])
print("  measured masses: Koide's ratio %.7f, phase %.7f (two ninths %.7f)" % (Q0, d0, 2 / 9))


def running(M, mu):
    """One-loop electric (QED) running mass at scale mu from the pole mass M."""
    return M * (1 - ALPHA / math.pi * (1 + 0.75 * math.log(mu ** 2 / M ** 2)))


print("\n== C1: running masses at a common scale ==")
for name, mu in (("the tau's mass", MTAU), ("the Z's mass", MZ)):
    m = [running(M, mu) for M in (ME, MMU, MTAU)]
    Q, d = phase_and_Q(m)
    shift = (m[1] / m[0]) / R_MEAS - 1
    print("  at %s: muon over electron moves by %.0f parts per million (gap is 10); Koide's ratio %.6f, phase %.6f"
          % (name, 1e6 * shift, Q, d))
print("  -> fails: the move is hundreds to thousands of times the gap; kept as a bound (the rule, if exact, is about"
      " the measured masses)")

print("\n== C2: the electric self-energy ==")
for a, b, nm in ((ME, MMU, "electron to muon"), (MMU, MTAU, "muon to tau")):
    print("  %s: three alpha over two pi times the log of the mass ratio = %.0f parts per million"
          % (nm, 1e6 * 3 * ALPHA / (2 * math.pi) * math.log(b / a)))
print("  -> fails: hundreds of times the gap; the rule can't hold for masses without their self-energy")
print("  (for scale only, not a candidate: (alpha over pi) squared is %.1f parts per million, the gap's order)"
      % (1e6 * (ALPHA / math.pi) ** 2))

print("\n== C3: the theory's own readings of the phase ==")
d = 2 / 9
for nm, alt in (("sine of the turn", math.sin(d)), ("tangent of the turn", math.tan(d)),
                ("walk: arccos(1 - d^2/2)", math.acos(1 - d * d / 2)), ("chord: 2 sin(d/2)", 2 * math.sin(d / 2))):
    print("  %-26s %.10f: differs from two ninths by %.2e (needed 1.75e-07, %.0f times larger)"
          % (nm, alt, alt - d, abs(alt - d) / 1.75e-7))
print("  -> fails: the smallest is thousands of times the needed shift")
