"""Round 69 (rests on proposed axiom 8, under review): one frozen rule, scored on measured data, and one advance
prediction, all as written in the README before computing. Rule: levels are the positive square roots of the masses;
a free (whole-charge) family sits on Koide's cone, Q = 2/3; every family's phase is two ninths of a radian, read up
the helix; one scale per family. Phase read without a labelling choice: cos 3d = prod(e) / (2 b^(3/2))."""
import math, itertools

D = 2 / 9


def phase(m):
    r = [math.sqrt(x) for x in m]; mu = sum(r) / 3; e = [x - mu for x in r]
    b = sum(x * x for x in e) / 6
    return math.acos(max(-1.0, min(1.0, e[0] * e[1] * e[2] / (2 * b ** 1.5)))) / 3


def band(c, err, steps=10):
    vals = [phase(t) for t in itertools.product(*[[x - s + 2 * s * i / steps for i in range(steps + 1)] for x, s in zip(c, err)])]
    return min(vals), max(vals)


print("== The rule's phase: two ninths of a radian = %.6f rad (%.4f deg) for every family ==" % (D, math.degrees(D)))
print("\n== S1, charged leptons (built to hit) ==")
lo, hi = band((0.51099895, 105.6583755, 1776.86), (0.00000015, 0.0000023, 0.12))
print("  measured band %.6f to %.6f rad: %s" % (lo, hi, "hit" if lo <= D <= hi else "miss"))
print("\n== S2, quark families: MS-bar Yukawa couplings at the Z mass (round 55's table) ==")
Y = {"u": (7.04e-6, 0.15e-6), "c": (3.56e-3, 0.06e-3), "t": (0.967, 0.004),
     "d": (1.54e-5, 0.02e-5), "s": (3.06e-4, 0.04e-4), "b": (1.630e-2, 0.009e-2)}
for fam, names in (("down-type d, s, b", "dsb"), ("up-type u, c, t", "uct")):
    c = [Y[n][0] for n in names]; e = [Y[n][1] for n in names]
    lo, hi = band(c, e)
    print("  %-17s phase %.4f rad (%.2f deg), band %.4f to %.4f: %s (rule %.4f)"
          % (fam, phase(c), math.degrees(phase(c)), lo, hi, "hit" if lo <= D <= hi else "miss", D))
print("\n== S3, neutrinos: the rule's masses and splitting ratio ==")
roots = sorted(1 + math.sqrt(2) * math.cos(D + 2 * math.pi * n / 3) for n in range(3))
m = [x * x for x in roots]; m = [x / m[0] for x in m]
r = (m[1] ** 2 - m[0] ** 2) / (m[2] ** 2 - m[0] ** 2)
print("  masses 1 : %.2f : %.2f, ratio r = %.6f (recorded before the lookup)" % (m[1], m[2], r))
# NuFIT 6.0 (Esteban et al., JHEP 12 (2024) 216, arXiv:2410.05380), normal ordering, without SK atmospheric data
d21, d21lo, d21hi = 7.49e-5, 6.92e-5, 8.05e-5
d31, d31lo, d31hi = 2.534e-3, 2.463e-3, 2.606e-3
rm, rlo, rhi = d21 / d31, d21lo / d31hi, d21hi / d31lo
print("  measured (NuFIT 6.0, normal ordering): r = %.5f, three-standard-deviation range about %.5f to %.5f" % (rm, rlo, rhi))
print("  %s: the rule's ratio is %.1f times too small" % ("hit" if rlo <= r <= rhi else "MISS", rm / r))
print("\n== The advance prediction: lightest mass and sum, scale from the atmospheric splitting ==")
s = math.sqrt(d31 / (m[2] ** 2 - m[0] ** 2))
mm = [x * s for x in m]
print("  m1 = %.3e eV, m2 = %.5f eV, m3 = %.5f eV, sum = %.5f eV" % (mm[0], mm[1], mm[2], sum(mm)))
smin = math.sqrt(d21) + math.sqrt(d31)
print("  smallest sum the measured splittings allow (normal ordering, lightest mass zero): %.5f eV" % smin)
print("  the rule's sum is below it: the prediction is already excluded by measured data (a miss, kept)")
print("  its solar splitting would be %.2e eV^2 against the measured %.2e" % (mm[1] ** 2 - mm[0] ** 2, d21))
