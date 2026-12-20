"""Round 48: turns of one ninth of a radian. Round 47 found the leptons' phase is the hop's angle round the ring of
three generations, and that 2/9 of a radian is the one rate from the theory's counts in the band. Read it as a unit
step of 1/9 of a radian with two steps per hop. This script tests unit steps 1/N and hop counts h, both from the
theory's counts and fixed before computing, in exact fractions; reads what the hop's two steps and the nine are; and
checks what the unit says elsewhere (other hop counts, and the quarks, as a check only)."""
import itertools, math
from fractions import Fraction as Fr
import numpy as np

MASS = (0.51099895, 105.6583755, 1776.86); TAU_ERR = 0.12


def phase_rad(m):
    e = np.sqrt(np.asarray(m, float)); e = e - e.mean(); b2 = (e ** 2).sum() / 6
    return math.acos(max(-1.0, min(1.0, np.prod(e) / (2 * b2 ** 1.5)))) / 3


def quotient(m):
    m = np.asarray(m, float)
    return m.sum() / np.sqrt(m).sum() ** 2


lo = phase_rad((MASS[0], MASS[1], MASS[2] - TAU_ERR)); hi = phase_rad((MASS[0], MASS[1], MASS[2] + TAU_ERR))
lo, hi = min(lo, hi), max(lo, hi)
L = Fr(math.floor(lo * 10 ** 7), 10 ** 7); U = Fr(math.ceil(hi * 10 ** 7), 10 ** 7)
print("leptons' phase band, widened outward to 7 places: %s to %s rad" % (L, U))

print("\n== Unit steps 1/N and hops of h steps (fixed before computing) ==")
Ns = [1, 2, 3, 4, 6, 8, 9, 12, 24, 27]
hs = [1, 2, 3, 4, 6]
pairs = [(h, N) for h in hs for N in Ns]
hits = [(h, N) for h, N in pairs if L <= Fr(h, N) <= U]
print("pairs tried:", len(pairs), "; in the band:", hits)
print("so the unit is 1/9 rad with 2 steps per hop, or 1/27 rad with 6: both are 2/9")

print("\n== What the two steps are ==")
print("round 37: a hop between two generations is a meeting taken in both orders (pair_term_is_both_orders): 2 orders")
print("round 35: the same both-orders hop has size^2 2, which with stay 2 makes Koide's quotient 2/3")
print("so with one step per order: quotient 2/3 = 2 / 3, phase 2/9 rad = 2 / 3^2, ring turn 3 hops x 2 steps x 1/9 = 2/3 rad")

print("\n== What the nine could be (readings, none derived) ==")
for r in ("the nine parts of round 44's nine-part numbers (3 x 3 slots)",
          "three generations times a third-turn's three tick states (round 41)",
          "3^2: one factor 3 per generation ring, one per ring of tick states"):
    print("  -", r)

print("\n== Other hop counts with the same unit ==")
for h in range(1, 6):
    print("  h = %d: phase %.4f deg" % (h, math.degrees(h / 9)))

print("\n== Quark check (a check only; masses inferred through QCD, scheme-dependent) ==")
for name, m in (("down, strange, bottom", (4.67, 93.4, 4180.0)), ("up, charm, top", (2.16, 1270.0, 172690.0))):
    p = phase_rad(m)
    print("  %-22s quotient %.4f (leptons 2/3), phase %.4f rad = %.3f ninths" % (name, quotient(m), p, p * 9))
print("  leptons               quotient %.6f, phase %.7f rad = %.5f ninths" % (quotient(MASS), phase_rad(MASS), phase_rad(MASS) * 9))
vals = [phase_rad((d, s, b)) * 9 for d in (4.50, 4.67, 5.15) for s in (90.0, 93.4, 102.0) for b in (4160.0, 4180.0, 4210.0)]
print("  down-type phase over the quoted error ranges (PDG 2022): %.3f to %.3f ninths" % (min(vals), max(vals)))
