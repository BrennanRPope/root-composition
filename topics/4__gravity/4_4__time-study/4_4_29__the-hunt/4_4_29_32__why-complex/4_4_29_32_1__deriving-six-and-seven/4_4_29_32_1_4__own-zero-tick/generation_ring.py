"""Round 34: the hop between generations as a meeting. The three generations of round 33 are taken as a ring of three
cells, and the pull between them as the theory's own reading of a pull: a meeting of each cell with its two
neighbours, at strength 1, with the handedness of round 32 as a phase phi on each hop. That is the table
L = 2 - e^(i phi) P - e^(-i phi) P^2 (P passes each generation to the next). Two readings of its masses are tried,
fixed before computing: (a) its levels are the square roots of the masses (Koide's reading), (b) its rest rates
under the tick are the masses (rounds 17 to 22). The phases tried are the ones the theory has supplied so far."""
import math, cmath
import numpy as np

OBS = [0.000511, 0.10566, 1.77686]   # charged leptons, GeV (Particle Data Group)
PHASES = [0, 30, 45, 60, 90, 7.356, 70.529, 36.870, 53.130]   # whole turns, round 29's gap, dihedral, fifths


def ring(phi_deg, stay=2.0, hop=1.0):
    z = hop * cmath.exp(1j * math.radians(phi_deg))
    P = np.roll(np.eye(3), 1, axis=0)
    return stay * np.eye(3) - z * P - np.conj(z) * P @ P


def koide_q(roots):
    return sum(r * r for r in roots) / sum(roots) ** 2


def fold(a):
    a %= 360
    return a if a <= 180 else 360 - a


if __name__ == "__main__":
    print("observed lepton ratios 1 : %.1f : %.1f, Koide Q = %.5f" % (OBS[1] / OBS[0], OBS[2] / OBS[0],
          koide_q([math.sqrt(m) for m in OBS])))
    print("(a) levels of the ring meeting as square roots of masses:")
    for p in PHASES:
        lam = sorted(np.linalg.eigvalsh(ring(p)))
        form = sorted(2 - 2 * math.cos(math.radians(p + 120 * k)) for k in range(3))
        assert all(abs(x - y) < 1e-12 for x, y in zip(lam, form))
        m = [x * x for x in lam]
        print("  phase %7.3f: Q = %.5f, masses %s" % (p, koide_q(lam),
              " : ".join("%.1f" % (x / m[0]) if m[0] > 1e-12 else "inf" for x in m)))
    print("  Q is 1/2 at every phase: stay 2 and hop 1 fix 2|b|/a = 1, not sqrt 2")
    print("(b) rest rates under the tick as masses (cos w = 1 - level/2, so w = the folded angles):")
    for p in PHASES:
        w = sorted(fold(p + 120 * k) for k in range(3))
        if w[0] > 0:
            print("  phase %7.3f: masses 1 : %.2f : %.2f, Q = %.5f" % (p, w[1] / w[0], w[2] / w[0],
                  koide_q([math.sqrt(x) for x in w])))
        else:
            print("  phase %7.3f: one rate is zero, the other two equal (%g, %g)" % (p, w[1], w[2]))
    best = max((fold(p + 240) / fold(p + 120) if fold(p + 120) <= fold(p + 240) else fold(p + 120) / fold(p + 240))
               for p in np.linspace(0.001, 60, 6001))
    print("  largest heaviest-to-middle ratio over every phase: %.4f (observed tau/muon %.2f)" % (best,
          OBS[2] / OBS[1]))
    print("What Koide needs on whole numbers: stay^2 = 2 x (size^2 of the hop)")
    for c in range(1, 7):
        for n in range(1, 19):
            if c * c == 2 * n:
                print("  stay %d, hop of size^2 %d" % (c, n), "(e.g. 1 + i)" if n == 2 else "")
