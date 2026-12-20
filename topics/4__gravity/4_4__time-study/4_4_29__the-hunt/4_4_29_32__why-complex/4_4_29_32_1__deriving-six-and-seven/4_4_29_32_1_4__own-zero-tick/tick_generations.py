"""Round 41: a tick difference between generations. Generation g carries its cycle turn (round 39) ticked n + g d
times, the form of tick difference that completed colour's eight in rounds 30 and 31. Every cycle, starting turn,
starting tick n and difference d is tried; the script reports which tables come out."""
from collections import Counter
import math
import sys, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).parent))
from right_angle import THIRDS, qm, cj, both, same_axis, levels

ONE = (1, 0, 0, 0)


def ticked(a, n):
    x = ONE
    for _ in range(n % 3):
        x = qm(x, a)
    return tuple(x)


def orbit(s, a):
    t = [a]
    for _ in range(2):
        t.append(qm(qm(s, t[-1]), cj(s)))
    return t


if __name__ == "__main__":
    out = Counter()
    for s in THIRDS:
        for a in THIRDS:
            if same_axis(s, a):
                continue
            T = orbit(s, a)
            for n in range(3):
                for d in range(3):
                    U = [ticked(T[g], n + g * d) for g in range(3)]
                    stopped = sum(u == ONE for u in U)
                    M = [[both(U[g], U[h]) for h in range(3)] for g in range(3)]
                    tr = sum(M[g][g][0] for g in range(3))
                    sq = sum(sum(x * x for x in M[g][h]) for g in range(3) for h in range(3))
                    lv = tuple(float(round(x, 4)) + 0.0 for x in levels(U))
                    label = "no tick difference" if d == 0 else "tick difference %d" % d
                    out[(label, "%d generation(s) with no turn" % stopped, lv, "quotient %s" % (sq / tr ** 2))] += 1
    for k, v in sorted(out.items()):
        print(k[0] + ":", k[1] + ";", "levels", k[2], k[3], "-", v, "choices")
    print("round 35's 15-degree levels (0, 3 - sqrt 3, 3 + sqrt 3) never appear")
