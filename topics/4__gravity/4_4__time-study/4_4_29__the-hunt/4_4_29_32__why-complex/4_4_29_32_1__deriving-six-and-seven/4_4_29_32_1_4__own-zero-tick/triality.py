"""Round 33: triality. The octonion product gives a three-slot form t(x, y, z) = Re((xy)z), unchanged when the slots
are cycled. Turns of the three slots that keep t, (A, B, C) with t(Ax, y, z) + t(x, By, z) + t(x, y, Cz) = 0, are
counted exactly; so are those that cycling leaves alone, and those that also keep e7 (colour). Then the three slots'
triplets are taken as three generations, and the maps on them that colour and the cycling leave alone are counted:
these are the mass maps the octonions allow. Everything is whole numbers or exact fractions."""
from fractions import Fraction
import itertools, cmath, math
import sys, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).parent))
from gluons import rank
from octonions import E, mul, flat, nullspace

T = [[[flat(mul(mul(E[i], E[j]), E[k]))[0] for k in range(8)] for j in range(8)] for i in range(8)]
PAIRS = [(a, b) for a in range(8) for b in range(a + 1, 8)]   # 28 turn directions of 8 parts


def turn(v):
    """An antisymmetric 8 x 8 matrix from 28 numbers."""
    M = [[Fraction(0)] * 8 for _ in range(8)]
    for x, (a, b) in zip(v, PAIRS):
        M[a][b] += x; M[b][a] -= x
    return M


def triple_rows(cycle_fixed=False, fix_units=()):
    """Equations on 84 unknowns (A, B, C as 28 each) for t(Ax,y,z) + t(x,By,z) + t(x,y,Cz) = 0."""
    rows = []
    unit = [turn([Fraction(int(n == m)) for n in range(28)]) for m in range(28)]
    for i, j, k in itertools.product(range(8), repeat=3):
        row = []
        for slot in range(3):
            for m in range(28):
                U = unit[m]
                if slot == 0:
                    row.append(sum(U[a][i] * T[a][j][k] for a in range(8)))
                elif slot == 1:
                    row.append(sum(U[a][j] * T[i][a][k] for a in range(8)))
                else:
                    row.append(sum(U[a][k] * T[i][j][a] for a in range(8)))
        rows.append(row)
    if cycle_fixed:   # A = B = C
        for m in range(28):
            for s in (0, 1):
                r = [Fraction(0)] * 84; r[s * 28 + m] = 1; r[(s + 1) * 28 + m] = -1; rows.append(r)
    for u in fix_units:   # A e_u = 0 (then B, C follow)
        for a in range(8):
            r = [Fraction(0)] * 84
            for m, (p, q) in enumerate(PAIRS):
                if q == u and p == a: r[m] = Fraction(1)
                if p == u and q == a: r[m] = Fraction(-1)
            rows.append(r)
    return rows


def count(rows):
    return 84 - rank(rows)


def commutant(mats, n, extra=()):
    rows = []
    for D in mats:
        for r_ in range(n):
            for c_ in range(n):
                row = [Fraction(0)] * (n * n)
                for k in range(n):
                    row[r_ * n + k] += D[k][c_]
                    row[k * n + c_] -= D[r_][k]
                rows.append(row)
    rows += list(extra)
    return n * n - rank(rows)


if __name__ == "__main__":
    cyc = all(T[i][j][k] == T[j][k][i] for i, j, k in itertools.product(range(8), repeat=3))
    print("t(x,y,z) = Re((xy)z) is unchanged by cycling the slots:", cyc)
    print("turns of the three slots keeping t:", count(triple_rows()))
    print("  of these, left alone by cycling the slots (A = B = C):", count(triple_rows(cycle_fixed=True)))
    print("  of these, also keeping e7 (colour):", count(triple_rows(cycle_fixed=True, fix_units=(7,))))
    # colour as matrices on each slot
    colour = [turn(v[:28]) for v in nullspace(triple_rows(cycle_fixed=True, fix_units=(7,)), 84)]
    idx = list(range(1, 7)); n = 18
    def three(D):   # the same colour turn on the triplet of each of three slots
        M = [[Fraction(0)] * n for _ in range(n)]
        for s in range(3):
            for r_, a in enumerate(idx):
                for c_, b in enumerate(idx):
                    M[6 * s + r_][6 * s + c_] = D[a][b]
        return M
    cmats = [three(D) for D in colour]
    P = [[Fraction(int(r_ == (c_ + 6) % n)) for c_ in range(n)] for r_ in range(n)]   # slot s -> s + 1
    sym = []
    for r_ in range(n):
        for c_ in range(r_ + 1, n):
            row = [Fraction(0)] * (n * n); row[r_ * n + c_] = 1; row[c_ * n + r_] = -1; sym.append(row)
    print("maps on the three slots' triplets that colour leaves alone:", commutant(cmats, n))
    print("  that cycling the slots leaves alone too:", commutant(cmats + [P], n))
    print("  of these, symmetric (a mass map, Hermitian):", commutant(cmats + [P], n, sym))
    # The three symmetric ones: a (the same in every slot), and the real and e7 parts of b (one slot to the next).
    # Their masses: a + 2|b| cos(phi + 2 pi k / 3), k = 0, 1, 2, Koide's form. Any three masses fit:
    w = cmath.exp(2j * math.pi / 3)
    for m in ([1, 2, 3], [0.000511, 0.10566, 1.77686]):
        a = sum(m) / 3; b = sum(m[k] * w ** k for k in range(3)) / 3
        back = [a + 2 * abs(b) * math.cos(cmath.phase(b) - 2 * math.pi * k / 3) for k in range(3)]
        print("  three masses", m, "-> a =", round(a, 6), ", |b| =", round(abs(b), 6), ", back:",
              [round(x, 6) for x in back])
    r = [math.sqrt(x) for x in (0.000511, 0.10566, 1.77686)]
    a = sum(r) / 3; b = sum(r[k] * w ** k for k in range(3)) / 3
    print("  read on square roots of the lepton masses: 2|b|/a =", round(2 * abs(b) / a, 5),
          "(sqrt 2 = 1.41421 is Koide's 2/3), phase =", round(math.degrees(cmath.phase(b)) % 120, 3), "degrees")
    print("  so the form fits any three numbers: it constrains nothing until |b| / a and the phase are fixed")
