"""4.4.29.32.1.3 One joint zero: checks for the page's claims (see README.md).

1. Cells of numbers mod p: every joint J(a, b) that moves its one zero with either cell's re-zero,
   J(c·a, b) = c·J(a, b) and J(a, d·b) = d·J(a, b), is a·b·J(1, 1) (brute force over all maps, p = 2, 3).
2. The side-by-side pair (a, b) fails that and passes the two-zero version.
3. Complex cells: rho_n(z) = |z|·(z/|z|)^n multiplies for every n, keeps every real number exactly when n is odd,
   and adds only for n = 1 and n = -1 (the value and its conjugate).
4. Round 2, grouping: the joint J_n(a, b) = rho_n(a)·rho_n(b) groups (J(J(a,b),c) = J(a,J(b,c))) only for n = 1, and
   rho_n is idempotent only for n = 1. Keeping information is needed too: on a grain of 12 turns, the map that keeps
   each turn's 2-power part is idempotent, multiplies and keeps -1 and i, but loses information and doesn't add.
5. Round 3, records with more parts: the four products of two complex cells span all 4 directions and the eight of
   three span all 8 (no fixed mix is lost), while the one-turn products a·b and a·b̄ and the triple a·b·c lose pairs.
6. Round 4, many cells (Lean `ManyCells`), exact fractions: for n = 3 and 4 cells, a random reading that adds and
   scales in each cell equals the mix of the 2^n products with weights read at the unit rows; the unit rows give the
   2^n unit records; flipping two cells leaves the eight products of three cells unchanged.
7. Round 5, are the two readings forced? (Lean section G), exact Gaussian fractions: the fifth-power placement
   z -> z^5/|z|^4 multiplies, keeps reals, sizes and i, is one-to-one on a box of Gaussian fractions, and its joint
   fails grouping; the size map t -> |t| passes the one-zero rules and groups but loses the sign; of five sample
   placements only the identity makes the zero record a zero for meetings (J(a, 1) = a), and it alone both groups and
   keeps information.
"""
import cmath
import itertools
import random

ok = True


def check(name, cond):
    global ok
    print(("PASS " if cond else "FAIL ") + name)
    ok = ok and cond


# 1. brute force
for p in (2, 3):
    pairs = [(a, b) for a in range(p) for b in range(p)]
    passing = []
    for vals in itertools.product(range(p), repeat=len(pairs)):
        J = dict(zip(pairs, vals))
        if all(J[(c * a % p, b)] == c * J[(a, b)] % p and J[(a, c * b % p)] == c * J[(a, b)] % p
               for c in range(p) for (a, b) in pairs):
            passing.append(J)
    check(f"mod {p}: {len(passing)} joints pass, one per value of J(1,1)", len(passing) == p)
    check(f"mod {p}: each is a*b*J(1,1)",
          all(J[(a, b)] == a * b * J[(1, 1)] % p for J in passing for (a, b) in pairs))

# 2. the pair
pair = lambda a, b: (a, b)
check("pair fails one joint zero: J(2,1) != 2*J(1,1)", pair(2, 1) != tuple(2 * x for x in pair(1, 1)))
check("pair keeps two zeros: J(c a, d b) = (c J1, d J2)",
      all(pair(c * a, d * b) == (c * a, d * b) for c in range(-3, 4) for d in range(-3, 4)
          for a in range(-3, 4) for b in range(-3, 4)))

# 3. complex placements
random.seed(1)


def rho(n, z):
    if z == 0:
        return 0
    r = abs(z)
    return r * (z / r) ** n


zs = [complex(random.uniform(-2, 2), random.uniform(-2, 2)) for _ in range(200)]
for n in range(-5, 6):
    if n == 0:
        continue
    mult = all(abs(rho(n, z * w) - rho(n, z) * rho(n, w)) < 1e-9 for z, w in zip(zs, zs[1:]))
    reals = all(abs(rho(n, complex(t, 0)) - t) < 1e-12 for t in (-3.0, -1.0, -0.5, 0.5, 2.0))
    adds = all(abs(rho(n, z + w) - rho(n, z) - rho(n, w)) < 1e-9 for z, w in zip(zs, zs[1:]))
    check(f"n={n:+d}: multiplies", mult)
    check(f"n={n:+d}: keeps reals is {reals}, expected {n % 2 == 1}", reals == (n % 2 == 1))
    check(f"n={n:+d}: adds is {adds}, expected {abs(n) == 1}", adds == (abs(n) == 1))

check("n=3 witness: rho(1+i) = -1+i, rho(1)+rho(i) = 1-i",
      abs(rho(3, 1 + 1j) - (-1 + 1j)) < 1e-12 and abs(rho(3, 1) + rho(3, 1j) - (1 - 1j)) < 1e-12)

# 4. grouping
for n in range(-5, 6):
    if n == 0:
        continue
    J = lambda a, b: rho(n, a) * rho(n, b)
    groups = all(abs(J(J(a, b), c) - J(a, J(b, c))) < 1e-9 for a, b, c in zip(zs, zs[1:], zs[2:]))
    idem = all(abs(rho(n, rho(n, z)) - rho(n, z)) < 1e-9 for z in zs)
    check(f"n={n:+d}: joining groups is {groups}, idempotent is {idem}, expected {n == 1}",
          groups == (n == 1) and idem == (n == 1))

# the 2-power-part projection on the grain of 12 turns: k -> k * e mod 12 with e = 9 (9 = 1 mod 4, 0 mod 3)
N, E = 12, 9
proj = lambda k: (k * E) % N
check("grain 12: 2-part projection is idempotent", all(proj(proj(k)) == proj(k) for k in range(N)))
check("grain 12: it multiplies (adds turn counts)", all(proj((j + k) % N) == (proj(j) + proj(k)) % N
                                                         for j in range(N) for k in range(N)))
check("grain 12: it keeps the half turn and the quarter turn", proj(6) == 6 and proj(3) == 3)
check("grain 12: it loses information (third turns go to zero)", proj(4) == 0 and len({proj(k) for k in range(N)}) < N)
z = lambda k: cmath.exp(2j * cmath.pi * k / N)
check("grain 12: it doesn't add: place(w)+place(w^2) != place(w+w^2)",
      abs(z(proj(4)) + z(proj(8)) - z(proj(6))) > 1e-9)

# 5. records with more parts
import numpy as np
rng = np.random.default_rng(2)
def prods(*cells):
    out = np.array([1.0])
    for c in cells:
        out = np.kron(out, np.array([c.real, c.imag]))
    return out
rows2 = np.array([prods(complex(*rng.normal(size=2)), complex(*rng.normal(size=2))) for _ in range(20)])
rows3 = np.array([prods(*[complex(*rng.normal(size=2)) for _ in range(3)]) for _ in range(40)])
check("four products of two cells span 4 directions", np.linalg.matrix_rank(rows2) == 4)
check("eight products of three cells span 8 directions", np.linalg.matrix_rank(rows3) == 8)
check("a*b can't tell (i,-i) from (1,1); the four can",
      1j * -1j == 1 * 1 and not np.allclose(prods(1j, -1j), prods(1, 1)))
check("a*conj(b) can't tell (i,i) from (1,1); the four can",
      1j * (1j).conjugate() == 1 and not np.allclose(prods(1j, 1j), prods(1, 1)))
check("a*b*c can't tell (i,i,-1) from (1,1,1); the eight can",
      1j * 1j * -1 == 1 and not np.allclose(prods(1j, 1j, -1), prods(1, 1, 1)))

# 6. Round 4: many cells, exact fractions (Lean multi_is_mix, mix_unique, three_span, three_flip)
from fractions import Fraction as Fr


def fprods(cells):
    out = [Fr(1)]
    for c in cells:
        out = [c[0] * x for x in out] + [c[1] * x for x in out]  # Lean `prods` order
    return out


rnd = random.Random(44)
for n in (3, 4):
    T = [Fr(rnd.randint(-9, 9), rnd.randint(1, 9)) for _ in range(2 ** n)]  # a reading's table on the unit rows

    def reading(cells, T=T, n=n):  # adds and scales in each cell by construction: sum over index choices
        tot = Fr(0)
        for idx in itertools.product((0, 1), repeat=n):
            term = Fr(1)
            for c, i in zip(cells, idx):
                term *= c[i]
            tot += term * T[sum(i << k for k, i in enumerate(idx))]
        return tot

    unit_rows = [[(Fr(1), Fr(0)) if (j >> k) & 1 == 0 else (Fr(0), Fr(1)) for k in range(n)] for j in range(2 ** n)]
    w = [reading(r) for r in unit_rows]
    spans = all(fprods(r) == [Fr(int(i == j)) for i in range(2 ** n)] for j, r in enumerate(unit_rows))
    rows = [[(Fr(rnd.randint(-9, 9), rnd.randint(1, 9)), Fr(rnd.randint(-9, 9), rnd.randint(1, 9))) for _ in range(n)]
            for _ in range(30)]
    mixes = all(reading(r) == sum(a * b for a, b in zip(w, fprods(r))) for r in rows)
    check(f"{n} cells: unit rows give the {2 ** n} unit records, and a random adding reading is the mix of the "
          f"{2 ** n} products (30 random fraction rows, exact)", spans and mixes)
a3 = [(Fr(rnd.randint(-9, 9), 7), Fr(rnd.randint(-9, 9), 5)) for _ in range(3)]
neg = lambda c: (-c[0], -c[1])
check("flipping any two of three cells leaves the eight products unchanged (exact)",
      fprods([neg(a3[0]), neg(a3[1]), a3[2]]) == fprods(a3) == fprods([a3[0], neg(a3[1]), neg(a3[2])])
      == fprods([neg(a3[0]), a3[1], neg(a3[2])]))

# 7. Round 5: are the two readings forced? (Lean section G), exact Gaussian fractions
from fractions import Fraction as Q


def qm(z, w):
    return (z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0])


def qn(z):
    return z[0] * z[0] + z[1] * z[1]


def fifth(z):
    n = qn(z)
    if n == 0:
        return (Q(0), Q(0))
    p = qm(z, qm(qm(z, z), qm(z, z)))
    return (p[0] / (n * n), p[1] / (n * n))


def conj(z):
    return (z[0], -z[1])


def crush(z):
    return (Q(0), Q(0)) if qn(z) == 0 else (Q(1), Q(0))


def ident(z):
    return z


def norm_val(z):  # N(z) as a Gaussian value: multiplies, neither groups nor keeps
    return (qn(z), Q(0))


one = (Q(1), Q(0))
rq = random.Random(55)
gz = lambda: (Q(rq.randint(-9, 9), rq.randint(1, 6)), Q(rq.randint(-9, 9), rq.randint(1, 6)))
zs = [gz() for _ in range(200)]
check("fifth multiplies (200 random pairs of Gaussian fractions, exact)",
      all(fifth(qm(a, b)) == qm(fifth(a), fifth(b)) for a, b in zip(zs, zs[1:])))
check("fifth keeps every real, every size, and i",
      all(fifth((z[0], Q(0))) == (z[0], Q(0)) and qn(fifth(z)) == qn(z) for z in zs)
      and fifth((Q(0), Q(1))) == (Q(0), Q(1)))
box = {(Q(a, d), Q(b, e)) for a in range(-6, 7) for b in range(-6, 7) for d in range(1, 5) for e in range(1, 5)}
check(f"fifth is one-to-one on a box of {len(box)} Gaussian fractions", len({fifth(z) for z in box}) == len(box))
J5 = lambda a, b: qm(fifth(a), fifth(b))
w = (Q(1), Q(1))
check("fifth's joint fails grouping: J(J(1+i,1),1) = 1+i but J(1+i,J(1,1)) = -1-i",
      J5(J5(w, one), one) == w and J5(w, J5(one, one)) == (Q(-1), Q(-1)))
ra = lambda: Q(rq.randint(-9, 9), rq.randint(1, 6))
ts = [ra() for _ in range(60)]
Ja = lambda a, b: abs(a) * abs(b)
check("size map |t|: passes the one-zero rules, groups (exact, 60 random fractions)",
      Ja(1, 1) == 1 and all(Ja(c * a, b) == abs(c) * Ja(a, b) and Ja(a, c * b) == abs(c) * Ja(a, b)
                            and Ja(Ja(a, b), c) == Ja(a, Ja(b, c)) for a, b, c in zip(ts, ts[1:], ts[2:])))
check("size map |t|: loses the sign, |-1| = |1|", abs(Q(-1)) == abs(Q(1)))
samples = {"identity": ident, "fifth": fifth, "conjugation": conj, "all-or-nothing": crush, "N(z)": norm_val}
res = {}
for nm, r in samples.items():
    J = lambda a, b, r=r: qm(r(a), r(b))
    zero_zero = all(J(z, one) == z for z in zs)
    groups = all(J(J(a, b), c) == J(a, J(b, c)) for a, b, c in zip(zs, zs[1:], zs[2:]))
    keeps = len({r(z) for z in box}) == len(box)
    res[nm] = (zero_zero, groups, keeps)
check("of five placements, only the identity makes the zero record a zero for meetings, and only it groups and keeps",
      all(res[nm][0] == (nm == "identity") and (res[nm][1] and res[nm][2]) == (nm == "identity") for nm in res))
check("the four other placements split: fifth and conjugation keep but don't group, all-or-nothing groups but "
      "loses, N(z) does neither",
      res["fifth"][1:] == (False, True) and res["conjugation"][1:] == (False, True)
      and res["all-or-nothing"][1:] == (True, False) and res["N(z)"][1:] == (False, False))

print("ALL PASS" if ok else "SOME FAILED")
