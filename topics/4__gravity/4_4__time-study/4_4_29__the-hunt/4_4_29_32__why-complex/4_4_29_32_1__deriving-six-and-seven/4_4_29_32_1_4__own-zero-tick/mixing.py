"""Round 60 (with the axiom 8 proposal, on a branch): quark mixing as the up and down twist, run as fixed in the
README before comparing. Round 59's meeting of up with reversed down is one along and two ninths across; four
readings turn that into an angle, and each sine is compared with the Particle Data Group's |V_us| = sin(theta_C)
= 0.22431 +- 0.00085 (2024), passing within twice the uncertainty."""
import math

VUS, ERR = 0.22431, 0.00085
LO, HI = VUS - 2 * ERR, VUS + 2 * ERR
t = 2 / 9
readings = [("M1 walked: theta = 2/9 rad", math.sin(t)),
            ("M2 one straight step: tan theta = 2/9", math.sin(math.atan(t))),
            ("M3 tip height: sin theta = 2/9", t),
            ("M4 relative turn per tick, in radians: 1 rad", math.sin(1.0)),
            ("M4 relative turn per tick, in turns: a whole turn", 0.0)]
print("== The readings against sin(theta_C) = %.5f +- %.5f (pass %.5f to %.5f) ==" % (VUS, ERR, LO, HI))
for name, sv in readings:
    print("  %-50s sin = %.5f  angle %6.3f deg  %+6.1f sigma  %s" % (
        name, sv, math.degrees(math.asin(sv)), (sv - VUS) / ERR, "pass" if LO <= sv <= HI else "fail"))
print("  no reading passes")
print("\n== Found by looking, not counted ==")
sv = math.tan(t)
print("  tan(2/9 rad) = %.5f, %+.1f sigma: inside the band, but this reading was not on the list fixed in advance" % (sv, (sv - VUS) / ERR))
print("\n== Scale of the miss ==")
print("  theta_C = %.3f deg; two ninths of a radian = %.3f deg; they differ by %.3f deg" % (
    math.degrees(math.asin(VUS)), math.degrees(t), math.degrees(math.asin(VUS)) - math.degrees(t)))
