"""Round 54 (with the axiom 8 proposal, on a branch): deriving the split. Round 53 needed a reading to say that the
generations' cone is read by adding and the tick by compounding. This script checks the derivation that replaces it:
one reading of the principle, a walk as long as the arm, gives 45 degrees on dial 0 at every grain and one radian on
the quarter-turn dial in the fine limit; then it applies the derived rule to the four pairings and, as an outside
check the rule was not aimed at, to the quarks."""
import math
from fractions import Fraction as Fr

def wpow(k, x, n):                      # n meetings of x in a row on dial k
    w = 0
    for _ in range(n):
        w = w + x + k * w * x
    return w

print("== 1. Grouping into steps: two meetings of x against one of 2x ==")
for k in (0, 1, -1, 2):
    diffs = [wpow(k, x, 2) - 2 * x for x in (1, 2, 3)]
    print("  dial %2d: x o x - 2x for x = 1, 2, 3 -> %s %s" % (k, diffs, "(always 0: order carries nothing)" if k == 0 else "(the pair term k x x)"))

print("\n== 2. A walk as long as the arm, in n steps of 1/n ==")
print("  %6s  %-28s  %-28s" % ("n", "dial-0 turn (eps^2 = 0)", "quarter-turn dial (i^2 = -1)"))
for n in (1, 2, 4, 16, 64, 270, 10000):
    a, b = Fr(1), Fr(0)                 # parabolic: multiply by (1 + eps/n)
    for _ in range(n):
        a, b = a, b + a / n
    z = (1 + 1j / n) ** n
    print("  %6d  slope %-6s angle %6.3f deg  angle %8.5f rad (%7.3f deg)" % (n, b / a, math.degrees(math.atan(b / a)), math.atan2(z.imag, z.real), math.degrees(math.atan2(z.imag, z.real))))
print("  dial 0: exactly 45 deg at every grain; quarter-turn dial: closes in on 1 radian")

print("\n== 3. The derived rule applied to the four pairings ==")
MASS = (0.51099895, 105.6583755, 1776.86)
lep = [math.sqrt(m) for m in MASS]
Q_lep = sum(MASS) / sum(lep) ** 2
L, U = Fr(555553, 2500000), Fr(111119, 500000)
rows = [("cone (a state: one generation OR another)", "dial 0", math.pi / 4, lambda a: "Q = %.6f" % (1 / (3 * math.cos(a) ** 2)), True),
        ("cone read on a curved dial", "not allowed", 1.0, lambda a: "Q = %.6f" % (1 / (3 * math.cos(a) ** 2)), False),
        ("tick read on dial 0", "not allowed", math.pi / 4, lambda a: "phase %.4f deg" % math.degrees(2 * a / 9), False),
        ("tick (a process: meeting AND THEN meeting)", "quarter-turn", 1.0, lambda a: "phase %.4f deg" % math.degrees(2 * a / 9), True)]
for name, dial, ang, val, allowed in rows:
    print("  %-44s %-12s %.6f rad -> %s   %s" % (name, dial, ang, val(ang), "kept by the rule" if allowed else "ruled out"))
print("  leptons: Q = %.6f, phase 2/9 rad = %.4f deg, band %.7f to %.7f rad" % (Q_lep, math.degrees(2 / 9), float(L), float(U)))
print("  the rule keeps exactly the two pairings that match the leptons")

print("\n== 4. Outside check: the quarks (masses inferred through QCD, quoted at different scales) ==")
quarks = {"down-type d, s, b (MeV)": (4.70, 93.5, 4183.0), "up-type u, c, t (MeV)": (2.16, 1273.0, 172570.0)}
for name, m in quarks.items():
    r = [math.sqrt(x) for x in m]
    Q = sum(m) / sum(r) ** 2
    ang = math.degrees(math.acos(1 / math.sqrt(3 * Q)))
    print("  %-26s Q = %.4f, angle to the diagonal %.2f deg (the rule says 45.00)" % (name, Q, ang))
print("  the rule says every three-generation family sits on the 45 deg cone; with quoted quark masses neither does")
