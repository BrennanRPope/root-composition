"""Round 53 (with the axiom 8 proposal, on a branch): one principle, moving as much as staying. Round 52 found Koide's
2/3 is where the generations' moving part is as large as their staying part; the proposed axiom 8 has a tick's hand
walk as far as it is long. Each can be read two ways: by adding (one straight step, the moving part added to the
staying part at dial 0) or by compounding (many small meetings, the operation at a curved dial). This script works out
all four and checks each against the leptons."""
import math
from fractions import Fraction as Fr

MASS = (0.51099895, 105.6583755, 1776.86)
L, U = Fr(555553, 2500000), Fr(111119, 500000)

def Q_of_angle(theta):          # Koide quotient for an arrow at angle theta to the diagonal
    return 1 / (3 * math.cos(theta) ** 2)

lep = [math.sqrt(m) for m in MASS]
Q_lep = sum(MASS) / sum(lep) ** 2
print("leptons: Q = %.6f, phase band %.7f to %.7f rad" % (Q_lep, float(L), float(U)))

print("\n== The four readings ==")
straight = math.atan(1)        # one straight step equal to the arm: 45 deg
curved = 1.0                   # walked along the turn, compounded: 1 radian
rows = [("generations' cone, by adding (straight parts)", "angle to the diagonal", straight, "Q = %.6f" % Q_of_angle(straight), abs(Q_of_angle(straight) - Q_lep) < 1e-4),
        ("generations' cone, by compounding (arc along the sphere)", "angle to the diagonal", curved, "Q = %.6f" % Q_of_angle(curved), abs(Q_of_angle(curved) - Q_lep) < 1e-4),
        ("tick, by adding (one straight step)", "turn per tick", straight, "phase %.4f deg" % math.degrees(2 * straight / 9), L <= Fr(2 * straight / 9).limit_denominator(10 ** 9) <= U),
        ("tick, by compounding (many small meetings)", "turn per tick", curved, "phase %.4f deg" % math.degrees(2 * curved / 9), L <= Fr(2, 9) <= U)]
for name, what, ang, val, ok in rows:
    print("  %-58s %s %.6f rad -> %-18s leptons: %s" % (name, what, ang, val, ok))
print("only 'cone by adding' and 'tick by compounding' match the leptons")

print("\n== What would decide adding from compounding ==")
print("  the generations' square-root masses are parts of one state, added side by side (Koide's sums): dial 0, adding")
print("  a tick is a process, meetings taken one after another: the operation compounded at a curved dial")
print("  so one principle, moving as much as staying, gives both if states add and processes compound (a reading)")
