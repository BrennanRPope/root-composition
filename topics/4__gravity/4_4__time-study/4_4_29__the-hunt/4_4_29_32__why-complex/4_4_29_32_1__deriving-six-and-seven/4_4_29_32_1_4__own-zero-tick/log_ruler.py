"""Round 67 (rests on proposed axiom 8, under review): value against log ruler on the quarter-turn dial, the relativity
reading of round 64's two readings. Run as fixed in the README before computing. tau = log(1 + i a)/i adds over
meetings, like rapidity; its turn part is the lift's angle."""
import cmath, math
from fractions import Fraction as Fr


def tau(a):
    return cmath.log(1 + 1j * a) / 1j


print("== V1: are round 64's readings the value and the log ruler? ==")
ok = True
for a in (0.1, 1 / 3, 2 / 3, 1 + 2j / 9, 0.5 + 0.3j):
    ok &= abs(tau(a).real - cmath.phase(1 + 1j * a)) < 1e-12
print("  turn part of tau = angle of the lift, for every element tried: %s" % ok)
a, b = 1 / 3, 2 / 3
m = a + b + 1j * a * b
print("  tau adds over meetings: tau(1/3 o 2/3) = %.6f%+.6fi, tau(1/3) + tau(2/3) = %.6f%+.6fi"
      % (tau(m).real, tau(m).imag, (tau(a) + tau(b)).real, (tau(a) + tau(b)).imag))
print("  so the lift (walk) reading is the log ruler and the element reading is the value, by definition:"
      " V1 passes as a restatement")

print("\n== V2: one object read both ways ==")
for name, f in (("tan (fixed)", math.tan), ("sin (record)", math.sin), ("1 - cos (record)", lambda t: 1 - math.cos(t))):
    print("  %-17s value of the one-radian tick = %.5f   (two ninths = %.5f)" % (name, f(1), 2 / 9))
print("  log reading of the two-ninths meeting (the angle of its lift, 7/9 + i): %.5f rad"
      % cmath.phase(7 / 9 + 1j))
print("  V2 fails: no reading sends one radian to two ninths or back")

print("\n== V3: the comma between a turn of two ninths and its slope ==")
t = 2 / 9
gap = math.tan(t) - t
print("  tan(2/9) = %.6f, gap = %.6f rad = %.4f deg = %.6f of a turn" % (math.tan(t), gap, math.degrees(gap), gap / (2 * math.pi)))
best = []
for unit, u in (("radian", 1.0), ("turn", 2 * math.pi)):
    for q in range(1, 13):
        for p in range(1, 13):
            v = p / q * u
            best.append((abs(v - gap) / gap, "%d/%d of a %s" % (p, q, unit), v))
best.sort()
print("  nearest simple fraction: %s = %.6f, off by %.0f%%" % (best[0][1], best[0][2], 100 * best[0][0]))
print("  the gap is about t^3/3 = %.6f (the first term of tan's series), not a clean fraction: V3 fails" % (t ** 3 / 3))

print("\n== Not a test: seen before ==")
print("  arctan(2/9) = %.4f deg, 2/9 = %.4f deg, tan(2/9) as a sine: asin(tan(2/9)) = %.4f deg; Cabibbo 12.96 deg"
      % (math.degrees(math.atan(t)), math.degrees(t), math.degrees(math.asin(math.tan(t)))))
