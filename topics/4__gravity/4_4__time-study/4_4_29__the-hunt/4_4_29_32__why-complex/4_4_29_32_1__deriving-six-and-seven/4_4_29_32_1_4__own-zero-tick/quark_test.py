"""Round 55 (with the axiom 8 proposal, on a branch): the quark test, run as fixed in the README before computing.
Masses from one published table at one common scale (Xing, Zhang and Zhou 2008, Table II, MS-bar, the row at the
Z mass), all square roots positive. A family passes if 2/3 lies inside the range of Koide's quotient that the quoted
uncertainties allow. The same table's row at the top mass is run as the scale-free check (Lean:
cone_test_scale_free). Readings outside the test (a negative root, mixed families) are shown last and do not count."""
import math, itertools

def Q(m, signs=(1, 1, 1)):
    r = [s * math.sqrt(x) for s, x in zip(signs, m)]
    return sum(m) / sum(r) ** 2

def angle(q):
    return math.degrees(math.acos(1 / math.sqrt(3 * q)))

def q_range(central, lo, hi, signs=(1, 1, 1), steps=24):
    vals = []
    for t in itertools.product(*[[c - l + (l + h) * i / steps for i in range(steps + 1)] for c, l, h in zip(central, lo, hi)]):
        if min(t) > 0:
            vals.append(Q(t, signs))
    return min(vals), max(vals)

# Xing, Zhang, Zhou, Phys. Rev. D 77 (2008) 113016, arXiv:0712.1419, Table II, MeV: (central, minus, plus)
MZ = {"d": (2.90, 1.19, 1.24), "s": (55, 15, 16), "b": (2890, 90, 90),
      "u": (1.27, 0.42, 0.50), "c": (619, 84, 84), "t": (171700, 3000, 3000)}
MT = {"d": (2.76, 1.14, 1.19), "s": (52, 15, 15), "b": (2750, 90, 90),
      "u": (1.22, 0.40, 0.48), "c": (590, 80, 80), "t": (162900, 2800, 2800)}

def family(tab, names):
    return [tab[n][0] for n in names], [tab[n][1] for n in names], [tab[n][2] for n in names]

print("== The test: one table, one common scale (the Z mass), all roots positive ==")
results = {}
for fam, names in (("down-type d, s, b", "dsb"), ("up-type u, c, t", "uct")):
    c, l, h = family(MZ, names)
    q = Q(c); lo, hi = q_range(c, l, h)
    ok = lo <= 2 / 3 <= hi
    results[fam] = ok
    print("  %-18s Q = %.4f (%.2f deg to the diagonal); range %.4f to %.4f -> %s" % (fam, q, angle(q), lo, hi, "PASS" if ok else "FAIL: 2/3 is outside"))

print("\n== Scale-free check: the same table at the top mass ==")
for fam, names in (("down-type d, s, b", "dsb"), ("up-type u, c, t", "uct")):
    c, _, _ = family(MT, names)
    print("  %-18s Q = %.4f (at the Z mass %.4f)" % (fam, Q(c), Q(family(MZ, names)[0])))

print("\n== The charged leptons, for comparison ==")
lep = (0.51099895, 105.6583755, 1776.86)
print("  Q = %.6f (%.3f deg)" % (Q(lep), angle(Q(lep))))

print("\n== Not the test: readings with more chances (looking elsewhere) ==")
for label, names, signs in (("-d, s, b", "dsb", (-1, 1, 1)), ("-u, c, t", "uct", (-1, 1, 1)),
                            ("s, c, b", "scb", (1, 1, 1)), ("-s, c, b", "scb", (-1, 1, 1)), ("c, b, t", "cbt", (1, 1, 1))):
    c, _, _ = family(MZ, names)
    print("  %-9s Q = %.4f" % (label, Q(c, signs)))
print("  none of these is the test; none lands on 2/3 at this scale either")
