"""Round 35: the right angle. Does the theory itself pick a hop of size root 2 between generations? Generations carry
round 27's tetrahedral turns of order three, one axis each; the hop from generation g to h is both orders of the two
turns added, A_g conj(A_h) + conj(A_h) A_g (twice their symmetric, Jordan, product), and the stay is the same rule with
a turn and itself. This script counts, over all 24 whole quaternion turns, how big a hop "both orders added" can be,
then builds every three-generation table from tetrahedral turns about three different axes and reads its levels as
square roots of masses (Koide's reading, round 34)."""
from fractions import Fraction as F
from collections import Counter
import itertools, math
import numpy as np

OBS = [0.000511, 0.10566, 1.77686]


def qm(a, b):
    a0, a1, a2, a3 = a; b0, b1, b2, b3 = b
    return (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3, a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
            a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1, a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0)


def cj(a):
    return (a[0], -a[1], -a[2], -a[3])


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def size2(a):
    return sum(x * x for x in a)


UNITS = [tuple(F(int(i == p) * s) for i in range(4)) for p in range(4) for s in (1, -1)] + \
        [tuple(F(x, 2) for x in sg) for sg in itertools.product((1, -1), repeat=4)]
THIRDS = [u for u in UNITS if u[0] == F(-1, 2)]   # order three: the tetrahedron's turns


def same_axis(a, b):
    return a[1:] == b[1:] or a[1:] == tuple(-x for x in b[1:])


def both(a, b):
    return add(qm(a, cj(b)), qm(cj(b), a))


def cmat(q):
    a, b, c, d = [float(x) for x in q]
    return np.array([[a + 1j * b, c + 1j * d], [-c + 1j * d, a - 1j * b]])


def table(T):
    return [[both(T[g], T[h]) for h in range(3)] for g in range(3)]


def levels(T):
    M = table(T)
    big = np.block([[cmat(M[g][h]) for h in range(3)] for g in range(3)])
    ev = np.linalg.eigvalsh(big)
    return sorted(ev[::2])   # each level comes twice (quaternion pairs)


def koide_delta(roots):
    """Koide's phase delta from the square roots: sqrt m_k = a (1 + r cos(delta + 120 k))."""
    a = sum(roots) / 3
    b = sum(r * np.exp(-2j * math.pi * k / 3) for k, r in enumerate(roots)) / 3
    return 120 - math.degrees(np.angle(b)) % 120   # round 28's convention: leptons at 12.73


if __name__ == "__main__":
    c = Counter(size2(both(a, b)) for a in UNITS for b in UNITS)
    print("hop size^2 from both orders added, over all 24 x 24 whole turns:", dict(sorted(c.items())))
    c3 = Counter((same_axis(a, b), size2(both(a, b))) for a in THIRDS for b in THIRDS)
    print("tetrahedral turns of order three (8): same axis -> size^2, different axes -> size^2:", dict(c3))
    print("a turn with itself (the stay):", set(both(a, a) for a in THIRDS))
    choices = [T for T in itertools.combinations(THIRDS, 3)
               if not any(same_axis(x, y) for x, y in itertools.combinations(T, 2))]
    kinds = Counter()
    for T in choices:
        lv = tuple(round(x, 6) for x in levels(T))
        kinds[lv] += 1
    print("three-generation tables from three different axes:", len(choices))
    for lv, n in kinds.items():
        print("  levels", lv, "for", n, "of them; Koide's quotient (signed) = %.5f" % (sum(x * x for x in lv) / sum(lv) ** 2))
    lv = sorted(kinds, key=lambda k: -kinds[k])[0]
    m = [x * x for x in lv]
    print("the common kind: masses 0 : 1 : %.4f (2 + sqrt 3)^2 = %.4f; phase %.4f degrees"
          % (m[2] / m[1], (2 + math.sqrt(3)) ** 2, koide_delta(sorted(lv, reverse=True))))
    ro = [math.sqrt(x) for x in OBS]
    print("observed: masses 1 : %.1f : %.1f (muon to tau %.2f); phase %.4f degrees"
          % (OBS[1] / OBS[0], OBS[2] / OBS[0], OBS[2] / OBS[1], koide_delta(sorted(ro, reverse=True))))
    lv2 = sorted(kinds, key=lambda k: kinds[k])[0]
    print("the other kind has a negative level %.5f: as masses 1 : %.1f : %.1f, unsigned Koide quotient %.4f"
          % (lv2[0], lv2[1] ** 2 / lv2[0] ** 2, lv2[2] ** 2 / lv2[0] ** 2,
             sum(x * x for x in lv2) / sum(abs(x) for x in lv2) ** 2))
