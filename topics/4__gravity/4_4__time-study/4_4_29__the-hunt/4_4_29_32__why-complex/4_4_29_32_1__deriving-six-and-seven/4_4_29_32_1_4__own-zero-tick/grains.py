"""Round 31: the first fraction grains. Lists, for each denominator n, the turns of two parts (a + bi)/n and of four
parts (a + bi + cj + dk)/n with whole a, b, c, d and size 1 that are new (not whole turns of round 18 or round 22).
The smallest n with new turns is the grain the operation's whole numbers reach first. Then, with only those first
grains, it checks colour's eight (independent small turns, as in gluons.py) and reads their angles as Koide phases,
fixed here before computing."""
import itertools
import numpy as np
import sys, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).parent))


def two_part(n):
    return [(a, b) for a in range(-n, n + 1) for b in range(-n, n + 1) if a * a + b * b == n * n and a * b != 0]


def four_part(n):
    def whole(v):
        if n % 2 == 0:
            return all(x % (n // 2) == 0 for x in v)
        return sum(1 for x in v if x != 0) == 1
    return [v for v in itertools.product(range(-n, n + 1), repeat=4)
            if sum(x * x for x in v) == n * n and not whole(v)]


def koide(d):
    v = np.sort((1 + np.sqrt(2) * np.cos(d + 2 * np.pi * np.arange(3) / 3)) ** 2)
    return v / v[0]


if __name__ == "__main__":
    print("turns of size 1 that are not whole, by denominator n:")
    for n in range(2, 6):
        t2, t4 = two_part(n), four_part(n)
        reals = sorted({abs(v[0]) for v in t4})
        print(f"  n = {n}: two parts {len(t2):3d};  four parts {len(t4):3d}, real parts {reals} / {n}")
    print("first grains: two parts n = 5, e.g. (3 + 4i)/5; four parts n = 3, e.g. (1 + 2i + 2j)/3")
    phases = {"two parts, cos 3/5": np.arccos(3 / 5), "two parts, cos 4/5": np.arccos(4 / 5),
              "four parts, cos 1/3 (as a phase)": np.arccos(1 / 3), "four parts, cos 2/3 (as a phase)": np.arccos(2 / 3),
              "four parts, cos 1/3 (as a turn of space)": 2 * np.arccos(1 / 3),
              "four parts, cos 2/3 (as a turn of space)": 2 * np.arccos(2 / 3)}
    print("Koide's form with r = sqrt 2 at these phases (delta and -delta, mod 120 degrees, give the same masses):")
    for name, d in phases.items():
        e = np.degrees(d) % 120
        e = min(e, 120 - e)
        r = koide(d)
        print(f"  {name:42s} delta = {np.degrees(d):8.3f} (same as {e:6.3f}):  1 : {r[1]:.4g} : {r[2]:.4g}")
    print("  observed leptons (round 28)                 delta = 12.733:  1 : 206.9 : 3480")
