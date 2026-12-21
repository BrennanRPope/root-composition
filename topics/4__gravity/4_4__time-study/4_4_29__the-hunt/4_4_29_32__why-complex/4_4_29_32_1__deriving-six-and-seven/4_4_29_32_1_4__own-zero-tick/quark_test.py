"""Round 55: does Koide's two thirds hold for the quarks? A standalone test, fixed before computing (see the page).
The rule tested: a family of three generations sits on Koide's cone, Q = 2/3, its square-root masses at 45 degrees to
the diagonal, as the charged leptons do. Masses: the MS-bar Yukawa couplings at the Z mass from Particle Data Group
2024 inputs (Antusch, Hinze and Saad 2025, Eq. 2.4); a mass is its Yukawa coupling times one common factor, which
never moves a family on or off the cone (Lean: cone_test_scale_free), so the couplings are used as they are. All
square roots positive. A family passes if 2/3 lies inside the range of Q the quoted uncertainties allow."""
import math, itertools

def Q(m):
    return sum(m) / sum(math.sqrt(x) for x in m) ** 2

def angle(q):
    return math.degrees(math.acos(1 / math.sqrt(3 * q)))

def q_range(central, err, steps=20):
    vals = [Q(t) for t in itertools.product(*[[c - e + 2 * e * i / steps for i in range(steps + 1)] for c, e in zip(central, err)])]
    return min(vals), max(vals)

# Antusch, Hinze, Saad, arXiv:2510.01312, Eq. (2.4): MS-bar Yukawa couplings at M_Z, PDG 2024 inputs (central, error)
Y = {"u": (7.04e-6, 0.15e-6), "c": (3.56e-3, 0.06e-3), "t": (0.967, 0.004),
     "d": (1.54e-5, 0.02e-5), "s": (3.06e-4, 0.04e-4), "b": (1.630e-2, 0.009e-2)}

print("== The test: one common scale (the Z mass), all roots positive ==")
for fam, names in (("down-type d, s, b", "dsb"), ("up-type u, c, t", "uct")):
    c = [Y[n][0] for n in names]; e = [Y[n][1] for n in names]
    q = Q(c); lo, hi = q_range(c, e)
    print("  %-18s Q = %.4f (%.2f deg to the diagonal); range %.4f to %.4f -> %s" % (
        fam, q, angle(q), lo, hi, "PASS" if lo <= 2 / 3 <= hi else "FAIL: 2/3 is outside"))

print("\n== The two families against each other ==")
d = q_range([Y[n][0] for n in "dsb"], [Y[n][1] for n in "dsb"]); u = q_range([Y[n][0] for n in "uct"], [Y[n][1] for n in "uct"])
print("  down-type %.4f to %.4f, up-type %.4f to %.4f: they do not overlap (gap %.4f)" % (d[0], d[1], u[0], u[1], u[0] - d[1]))
print("  so no rule that gives both quark families the same shape can fit both")

print("\n== The charged leptons, for comparison ==")
lep = (0.51099895, 105.6583755, 1776.86)
print("  Q = %.6f (%.3f deg)" % (Q(lep), angle(Q(lep))))

print("\n== Earlier table, for the record ==")
print("  Xing, Zhang and Zhou (2008), MS-bar masses at the Z mass: down-type 0.7456, up-type 0.8886; same verdict")
