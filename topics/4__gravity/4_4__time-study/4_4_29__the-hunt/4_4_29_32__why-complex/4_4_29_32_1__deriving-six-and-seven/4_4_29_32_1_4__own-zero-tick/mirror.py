"""Round 40: adding the mirror. The tetrahedron's 24 motions (12 turns and 12 with a mirror) act on the generations'
turns all at once: a turn by conjugation, a mirror with normal n by q -> -n q n / |n|^2, which reverses a turn's sense.
For each of round 35's 32 three-generation tables, the script counts the motions that keep it, with and without
mirrors, and checks what mirroring a single generation does to round 39's 30-degree tables."""
import itertools
from collections import Counter
from fractions import Fraction as F
import sys, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).parent))
from right_angle import UNITS, THIRDS, qm, cj, same_axis, levels

NORMALS = [tuple(F(x) for x in n) for n in
           [(0, 1, -1, 0), (0, 1, 1, 0), (0, 1, 0, -1), (0, 1, 0, 1), (0, 0, 1, -1), (0, 0, 1, 1)]]


def turn(u):
    return lambda q: qm(qm(u, q), cj(u))


def mirror(n):
    return lambda q: tuple(-x / 2 for x in qm(qm(n, q), n))


def kind(t):
    lv = levels(list(t))
    return "15 degrees" if abs(lv[0]) < 1e-9 else "30 degrees"


if __name__ == "__main__":
    motions = {}
    for u in UNITS:
        g = turn(u)
        motions.setdefault(tuple(g(t) for t in THIRDS), ("turn", g))
        for n in NORMALS:
            h = mirror(n)
            m = lambda q, g=g, h=h: h(g(q))
            motions.setdefault(tuple(m(t) for t in THIRDS), ("mirror", m))
    print("motions of the tetrahedron acting on the turns:", len(motions),
          "(turns: %d, with a mirror: %d)" % tuple(Counter(v[0] for v in motions.values())[k] for k in ("turn", "mirror")))
    tables = [S for S in itertools.combinations(THIRDS, 3)
              if not any(same_axis(x, y) for x, y in itertools.combinations(S, 2))]
    out = Counter()
    for S in tables:
        keep = [v[0] for v in motions.values() if set(v[1](x) for x in S) == set(S)]
        out[(kind(S), "kept by %d turns, %d with a mirror" % (keep.count("turn"), keep.count("mirror")))] += 1
    for k, v in sorted(out.items()):
        print(" ", k[0], "tables:", v, "of them,", k[1])
    single = Counter()
    for S in tables:
        if kind(S) != "30 degrees":
            continue
        for i, n in itertools.product(range(3), NORMALS):
            T = list(S); T[i] = mirror(n)(T[i])
            if any(same_axis(x, y) for x, y in itertools.combinations(T, 2)):
                single["two generations land on one axis"] += 1
            else:
                single["a " + kind(T) + " table"] += 1
    print("mirroring one generation of a 30-degree table (8 tables x 3 generations x 6 mirrors):", dict(single))
