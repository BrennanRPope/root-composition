"""Round 39: generations related by a whole turn. Round 35 read each generation as carrying one tetrahedral
third-turn about its own axis. Here the three generations are instead related by round 33's cycle, taken as a whole
turn (round 27) sigma: generation g + 1 carries sigma A_g sigma-bar. Every whole turn sigma of order three and every
starting turn A are tried; the script reports which kinds of table come out and their levels, read as square roots
of masses (round 34's reading) and as masses up to sign (a level's sign can be moved into its partner)."""
import itertools, math
from collections import Counter
import sys, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).parent))
from right_angle import UNITS, THIRDS, qm, cj, levels, same_axis, koide_delta

OBS = [0.000511, 0.10566, 1.77686]


def order(u):
    x, n = u, 1
    while x != (1, 0, 0, 0):
        x = qm(x, u); n += 1
    return n


def orbit(s, a):
    t = [a]
    for _ in range(2):
        t.append(qm(qm(s, t[-1]), cj(s)))
    return t


if __name__ == "__main__":
    kinds = Counter()
    for s in THIRDS:
        for a in UNITS:
            t = orbit(s, a)
            if len(set(t)) < 3:
                kinds[("generations not distinct", order(a))] += 1
                continue
            lv = tuple(round(x, 4) for x in levels(t))
            kinds[("order of the starting turn %d" % order(a), lv)] += 1
    for k, v in sorted(kinds.items(), key=str):
        print(k, ":", v, "of the", len(THIRDS) * len(UNITS), "choices")
    lv = sorted([2 - math.sqrt(6), 2.0, 2 + math.sqrt(6)], reverse=True)
    print("the third-turn tables: levels 2 - sqrt 6, 2, 2 + sqrt 6; Koide's quotient with signs %.4f; phase %.2f degrees"
          % (sum(x * x for x in lv) / sum(lv) ** 2, koide_delta(lv)))
    m = sorted(x * x for x in lv)
    print("  as masses (sign moved into the partner): 1 : %.1f : %.1f, unsigned quotient %.4f"
          % (m[1] / m[0], m[2] / m[0], sum(m) / sum(math.sqrt(x) for x in m) ** 2))
    print("round 35's other kind (not reachable by the cycle): levels 0, 3 - sqrt 3, 3 + sqrt 3, phase 15 degrees")
    print("observed: 1 : %.1f : %.1f, quotient %.4f, phase %.2f degrees" % (OBS[1] / OBS[0], OBS[2] / OBS[0],
          sum(OBS) / sum(math.sqrt(x) for x in OBS) ** 2, koide_delta(sorted([math.sqrt(x) for x in OBS], reverse=True))))
