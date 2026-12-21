"""Round 85: could curvature explain the muon's gap? Run as fixed in the README before computing. The phase is an arc
of two ninths on the quarter-turn dial's circle of radius one; on a surface of curvature K the angle that arc takes up
changes by about K / 6 in relative terms (larger on a sphere, smaller on a saddle). Three curvatures the theory has
are tested against the needed change."""
import math

ME, MMU = 0.51099895000, 105.6583755
TH = 2 / 9


def mu_ratio(d):
    m = sorted((1 + math.sqrt(2) * math.cos(d + 2 * math.pi * n / 3)) ** 2 for n in range(3))
    return m[1] / m[0]


a, b = 0.2, 0.24
for _ in range(100):
    c = (a + b) / 2
    if (mu_ratio(a) - MMU / ME) * (mu_ratio(c) - MMU / ME) <= 0:
        b = c
    else:
        a = c
need = c / TH - 1
print("== The target ==")
print("  phase that fits the measured muon %.10f: relative change %+.2e" % (c, need))
# saddle radius R with 1/(R sinh(1/R)) - 1 = need (an arc of length TH on a circle of geodesic radius one)
lo, hi = 1.0, 1e6
for _ in range(200):
    R = math.sqrt(lo * hi)
    if 1 / (R * math.sinh(1 / R)) - 1 < need:
        lo = R
    else:
        hi = R
print("  needed: a saddle (negative curvature) of radius %.0f dial units; a sphere only makes the angle larger" % R)

print("\n== K1, the grid's own: a tick's walk ==")
k1 = math.acos(1 - TH ** 2 / 2) / TH - 1
print("  relative change %+.2e: wrong sign, %.0f times the needed size -> fails" % (k1, abs(k1 / need)))

print("\n== K2, the cosmos ==")
Rc = 1e26          # metres, the smallest radius of curvature the Planck 2018 limit allows, roughly
for L, nm in ((1e-15, "a femtometre"), (1.0, "a metre"), (9.46e15, "a light year")):
    print("  dial unit of %s: relative change at most %.1e" % (nm, (L / Rc) ** 2 / 6))
Lneed = Rc / R
print("  to reach the needed size the dial unit would have to be about %.0e metres (%.0e light years) -> fails"
      % (Lneed, Lneed / 9.46e15))

print("\n== K3, the lepton sphere ==")
v = [1 + math.sqrt(2) * math.cos(TH + 2 * math.pi * n / 3) for n in range(3)]
u = [x / math.sqrt(sum(y * y for y in v)) for x in v]
axis = [1 / math.sqrt(3)] * 3
e1 = [1 / math.sqrt(2), -1 / math.sqrt(2), 0.0]; e2 = [1 / math.sqrt(6), 1 / math.sqrt(6), -2 / math.sqrt(6)]
flat = math.atan2(sum(p * q for p, q in zip(u, e2)), sum(p * q for p, q in zip(u, e1)))
# the same angle read on the sphere: the angle at the pole between the great circles to e1 and to the point
pole_tan = [p - sum(p * q for p, q in zip(u, axis)) * q for p, q in zip(u, axis)]
on_sphere = math.atan2(sum(p * q for p, q in zip(pole_tan, e2)), sum(p * q for p, q in zip(pole_tan, e1)))
print("  angle round the axis read flat %.12f, read on the sphere %.12f: change %.1e -> fails (no change at all)"
      % (flat, on_sphere, on_sphere - flat))
