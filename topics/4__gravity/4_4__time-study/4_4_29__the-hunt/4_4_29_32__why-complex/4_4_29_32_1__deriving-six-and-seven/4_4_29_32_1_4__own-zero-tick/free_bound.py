"""Round 63 (with the axiom 8 proposal, on a branch): free and bound, run as fixed in the README before comparing.
P1 which fillings the colour shift leaves alone and whether they are the whole-charge ones; P2 whether both quark
families sit on the far side of Koide's cone; P3 whether the fully compounded reading, one radian, lands in their
ranges."""
import math
from fractions import Fraction as Fr
from itertools import product

print("== P1: fillings the colour shift leaves alone ==")
shift = lambda f: (f[2], f[0], f[1])
for f in product((0, 1), repeat=3):
    q = Fr(-sum(f), 3)
    print("  %s charge %5s  %s" % ("".join("#" if x else "." for x in f), q, "left alone: can be read alone" if shift(f) == f else "moved by colour"))
print("  left alone exactly when the charge is whole (0 or -1): the neutrino's and the electron's places; every quark place is moved")

RANGE = {"down-type": (0.7461, 0.7495), "up-type": (0.8866, 0.8887)}   # round 55
print("\n== P2: which side of the cone ==")
for fam, (lo, hi) in RANGE.items():
    print("  %-9s Q %.4f to %.4f: %s" % (fam, lo, hi, "above two thirds, the far side (pass)" if lo > 2 / 3 else "not above"))
print("\n== P3: how far ==")
q1 = 1 / (3 * math.cos(1.0) ** 2)
for fam, (lo, hi) in RANGE.items():
    print("  %-9s compounded to one radian Q = %.4f against %.4f to %.4f: %s" % (fam, q1, lo, hi, "pass" if lo <= q1 <= hi else "fail"))
print("  the direction comes out; the distance does not, and one reading cannot place two families that sit apart")
