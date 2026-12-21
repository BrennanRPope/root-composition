"""Round 59 (with the axiom 8 proposal, on a branch): do the quarks set the leptons' phase? Run as fixed in the README
before comparing. The electron's full cell splits into complementary colour pieces with charge shares j/3 and
(3 - j)/3; on the quarter-turn dial they meet as a + b + i a b; the pair pick a b is the part moved across, and by the
walk reading (axiom 8's proposal) it turns the hand a b radians. Compared with the leptons' band and with the
straight-step reading that round 54 rules out for a process."""
import math
from fractions import Fraction as Fr

L, U = Fr(555553, 2500000), Fr(111119, 500000)
print("== Splits of the full cell, met on the quarter-turn dial ==")
for j in range(4):
    a, b = Fr(j, 3), Fr(3 - j, 3)
    along, across = a + b, a * b
    walk = across                                   # turn = walked length (axiom 8 proposal, compounded)
    straight = math.atan(across / along)            # one straight step (ruled out for a process, round 54)
    print("  %d with %d: shares %s and %s -> along %s, across %-4s walk reading %-4s rad (%s)  straight step %.5f rad (%s)" % (
        j, 3 - j, a, b, along, across, walk, "in band" if L <= walk <= U else "not in band",
        straight, "in band" if L <= Fr(straight).limit_denominator(10 ** 9) <= U else "not in band"))
print("  leptons' band: %.7f to %.7f rad" % (L, U))

print("\n== Up and down as opposing turns ==")
up, down = Fr(2, 3), Fr(-1, 3)
# T1: hands start together, turn +2/3 and -1/3 of a full turn per tick; crossings where they meet again
cross = sorted({(up * t) % 1 for t in [Fr(n, 1) for n in range(1, 7)]})
print("  T1 crossings, as shares of a full turn: %s -> %s rad from the start" % (
    ", ".join(str(c) for c in cross), ", ".join("%.4f" % (2 * math.pi * float(c)) for c in cross)))
print("     they cross every 1/3 of a turn (the relative rate is one turn per tick): three spots 120 deg apart, none at 2/9 rad")
# T2: down reversed and met with up on the quarter-turn dial: along = up - down, across = up * (-down)
along, across = up - down, up * (-down)
print("  T2 along %s (their charges differ by one), across %s; walk reading %s rad (%s)" % (
    along, across, across / along, "in band" if L <= across / along <= U else "not in band"))
print("     T2 is the same meeting as the one-with-two split above: reversed, down's share is 1/3, up's is 2/3")

print("\n== Against round 49's ninths ==")
print("  round 49: 2 hops x a ninth of a radian (the 3 x 3 torus share) = 2/9")
print("  this round: (1/3) x (2/3) = 2/9, the pair pick of the electron's two quark-shaped pieces")
print("  the same number from two different steps; neither is derived as the electron's own tick")

print("\n== Noticed while checking round 58, not counted ==")
print("  round 58's best rule had slope 1/3; 1/3 x (1 + 2/9) = 11/27 = %.4f lies in the 0.385 to 0.415 the quarks need" % (11 / 27))
print("  found by looking, with both targets known: a coincidence to keep in mind, not a result")
