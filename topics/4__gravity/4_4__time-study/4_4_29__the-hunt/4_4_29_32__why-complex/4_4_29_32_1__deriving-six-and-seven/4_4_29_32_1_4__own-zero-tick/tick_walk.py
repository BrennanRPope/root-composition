"""Round 51 (rests on proposed axiom 8, withdrawn): a tick that turns as much as it walks. The tip of a cell's hand walks, in one
tick, a distance equal to the hand's length, made of n small meetings at the quarter-turn (each moving the tip across
by 1/n of the arm). This script shows the turn closing in on one radian, rechecks rounds 48 and 49 with it, finds the
least n that keeps the leptons' phase in its band, and compares other walk-to-arm ratios."""
import math
from fractions import Fraction as Fr

L, U = Fr(555553, 2500000), Fr(111119, 500000)   # the leptons' band in radians (round 48)

print("== The turn of n small meetings walking one arm's length ==")
for n in (1, 2, 4, 8, 16, 64, 256, 1024):
    th = n * math.atan(1 / n)
    print("  n = %5d: turn %.8f rad, between 1 - 1/(3n^2) = %.8f and 1; arm stretched by %.5f" % (
        n, th, 1 - 1 / (3 * n * n), (1 + 1 / n ** 2) ** (n / 2)))
print("as n grows the turn closes in on 1 radian (n arctan(1/n) -> 1), the arm on its length")

print("\n== Rounds 48 and 49 with this rule ==")
first = next(n for n in range(1, 10000) if 2 * n * math.atan(1 / n) / 9 >= float(L))
print("in the limit: nine shares of the turn, a hop of two, phase 2/9 rad: in the band:", L <= Fr(2, 9) <= U)
print("if a tick is a finite number n of meetings, the phase is (2/9) n arctan(1/n), in the band from n = %d on" % first)

print("\n== Other walk-to-arm ratios (fixed before computing) ==")
for rho in (Fr(1, 3), Fr(1, 2), Fr(2, 3), Fr(1), Fr(3, 2), Fr(2), Fr(3)):
    ph = Fr(2, 9) * rho
    print("  walk = %-3s arms: turn %s rad, hop %8.4f deg, in band: %s" % (rho, rho, math.degrees(float(ph)), L <= ph <= U))
print("only a walk of one arm, the one ratio that needs no number, gives the leptons' phase")
