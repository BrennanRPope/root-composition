"""Round 32: the octonion fabric. Octonions are built by doubling three times, as the repo's 0.4.4.2 does:
(a, b)(c, d) = (ac - conj(d) b, d a + b conj(c)), conj(a, b) = (conj a, -b). With whole-number entries this script
counts, exactly, the octonions' own symmetries (derivations D with D(xy) = D(x)y + xD(y): the small turns that keep
the product), those that also fix one imaginary unit, and checks that left multiplication by that unit turns the
other six imaginary units into three complex parts."""
from fractions import Fraction
import itertools
import sys, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).parent))
from gluons import rank


def conj(x):
    if isinstance(x, int):
        return x
    return (conj(x[0]), neg(x[1]))


def neg(x):
    return -x if isinstance(x, int) else (neg(x[0]), neg(x[1]))


def add(x, y):
    return x + y if isinstance(x, int) else (add(x[0], y[0]), add(x[1], y[1]))


def sub(x, y):
    return add(x, neg(y))


def mul(x, y):
    if isinstance(x, int):
        return x * y
    a, b = x; c, d = y
    return (sub(mul(a, c), mul(conj(d), b)), add(mul(d, a), mul(b, conj(c))))


def flat(x):
    return [x] if isinstance(x, int) else flat(x[0]) + flat(x[1])


def build(v):
    if len(v) == 1:
        return v[0]
    h = len(v) // 2
    return (build(v[:h]), build(v[h:]))


E = [build([int(i == k) for i in range(8)]) for k in range(8)]
C = [[flat(mul(E[i], E[j])) for j in range(8)] for i in range(8)]   # e_i e_j as coordinates


def nullspace(rows, n):
    """An exact basis of the vectors v with row . v = 0 for every row."""
    rows = [list(r) for r in rows]
    piv_cols, r = [], 0
    for c in range(n):
        piv = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        rows[r] = [x / rows[r][c] for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        piv_cols.append(c); r += 1
    basis = []
    for free in [c for c in range(n) if c not in piv_cols]:
        v = [Fraction(0)] * n; v[free] = Fraction(1)
        for i, c in enumerate(piv_cols):
            v[c] = -rows[i][free]
        basis.append(v)
    return basis


def derivation_rows(fixed=()):
    # unknowns D[a][b] (D e_b = sum_a D[a][b] e_a), 64 of them
    rows = []
    def var(a, b):
        return a * 8 + b
    for i in range(8):
        for j in range(8):
            for out in range(8):
                row = [Fraction(0)] * 64
                # D(e_i e_j)_out = sum_m C[i][j][m] D[out][m]
                for m in range(8):
                    if C[i][j][m]:
                        row[var(out, m)] += C[i][j][m]
                # - (D e_i) e_j - e_i (D e_j)
                for a in range(8):
                    if C[a][j][out]:
                        row[var(a, i)] -= C[a][j][out]
                    if C[i][a][out]:
                        row[var(a, j)] -= C[i][a][out]
                rows.append(row)
    for u in fixed:
        for a in range(8):
            row = [Fraction(0)] * 64; row[var(a, u)] = Fraction(1); rows.append(row)
    return rows


def derivation_count(fixed=()):
    return 64 - rank(derivation_rows(fixed))


def commutant_count(mats, idx):
    """How many independent maps M on the units in idx commute with every matrix in mats (restricted to idx)."""
    n = len(idx); rows = []
    for D in mats:
        for r_ in range(n):
            for c_ in range(n):
                # (M D - D M)[r_][c_] = sum_k M[r_][k] D[k][c_] - D[r_][k] M[k][c_]
                row = [Fraction(0)] * (n * n)
                for k in range(n):
                    row[r_ * n + k] += D[idx[k]][idx[c_]]
                    row[k * n + c_] -= D[idx[r_]][idx[k]]
                rows.append(row)
    return n * n - rank(rows)


if __name__ == "__main__":
    print("octonion symmetries (derivations), counted exactly:", derivation_count())
    print("those fixing the unit e7 as well:", derivation_count(fixed=(7,)))
    u = E[7]
    ok = all(flat(mul(u, mul(u, E[k]))) == [-x for x in flat(E[k])] for k in range(8))
    print("left multiplication by e7 twice gives minus every unit:", ok)
    pairs = [(k, [i for i, x in enumerate(flat(mul(u, E[k]))) if x]) for k in range(1, 7)]
    print("e7 pairs the other six units into three complex parts:", pairs)
    assoc = lambda a, b, c: sub(mul(mul(a, b), c), mul(a, mul(b, c)))
    a1 = flat(assoc(E[1], E[2], E[4])); a2 = flat(assoc(E[2], E[1], E[4]))
    print("associator (e1 e2) e4 - e1 (e2 e4):", a1, "; with e1, e2 swapped:", a2)
    # Every map on the triplet that the colour symmetries leave alone (a mass, a coupling, anything built from the
    # product and e7) must commute with all eight. Count them exactly.
    colour = [[[v[a * 8 + b] for b in range(8)] for a in range(8)] for v in nullspace(derivation_rows((7,)), 64)]
    print("colour symmetries found as matrices:", len(colour))
    print("maps on the six triplet units commuting with all of them:", commutant_count(colour, list(range(1, 7))),
          "(1 and e7: a complex number, so the same mass for all three parts)")
    g2 = [[[v[a * 8 + b] for b in range(8)] for a in range(8)] for v in nullspace(derivation_rows(), 64)]
    print("maps on the seven imaginary units commuting with all 14:", commutant_count(g2, list(range(1, 8))),
          "(only multiples of 1: no unit is singled out, so the seven choices are all alike)")
    # One unit from each pair: the associator is 2 e7 times a sign, or 0.
    for i, j, k in itertools.product((1, 6), (2, 5), (3, 4)):
        print("associator of e%d, e%d, e%d:" % (i, j, k), flat(assoc(E[i], E[j], E[k])))
