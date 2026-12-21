"""Round 64 (with the axiom 8 proposal, on a branch): can one reading of the hand give both one radian (the tick) and
two ninths of a radian (the leptons' phase)? Run as fixed in the README before computing. On the quarter-turn dial
(k = i) an element a has lift 1 + i a; a meeting multiplies lifts. A1 reads every angle off the lift, A2 off the
element's part across; B places each quantity as a compose or an aggregate by what the theory already says it is."""
import cmath, math

ONE, TWO9 = 1.0, 2 / 9


def lift_walk(total, n):
    """n equal meetings adding up to `total`, as a product of lifts"""
    return (1 + 1j * total / n) ** n


def element(z):
    """the element whose lift is z: z = 1 + i e"""
    return (z - 1) / 1j


def verdict(v, target):
    return "hits" if abs(v - target) < 1e-3 else "misses"


print("== A1: the lift everywhere (angle = turn of the product of lifts) ==")
for n in (1, 2, 3, 10, 100, 10000):
    print("  tick, one arm in %5d meetings: %.5f rad" % (n, cmath.phase(lift_walk(1, n))))
once = (1 + 1j / 3) * (1 + 2j / 3)
print("  one third meets two thirds once: lift %.4f + %.4f i, angle %.5f rad (%s two ninths)"
      % (once.real, once.imag, cmath.phase(once), verdict(cmath.phase(once), TWO9)))
print("  the same shares in fine meetings: angle %.5f rad, the tick again" % cmath.phase(lift_walk(1, 10000)))
print("  two ninths shows only as the drop in the staying part, 1 - %.4f = %.4f, not as an angle"
      % (once.real, 1 - once.real))

print("\n== A2: the element everywhere (angle = the element's part across, walked) ==")
for n in (1, 2, 3, 10, 100, 10000):
    e = element(lift_walk(1, n))
    print("  tick, one arm folded from %5d meetings: element %.5f + %.5f i, across %.5f" % (n, e.real, e.imag, e.imag))
print("  limit: across = 1 - cos 1 = %.5f (%s one radian)" % (1 - math.cos(1), verdict(1 - math.cos(1), ONE)))
e = element(once)
print("  one third meets two thirds once: element %.4f + %.4f i, across %.5f (%s two ninths)"
      % (e.real, e.imag, e.imag, verdict(e.imag, TWO9)))

print("\n== B: compose or aggregate, placed by what each is ==")
tick = 1 + 1j
print("  the tick is one meeting (core result 2.11): one compose of one arm, lift 1 + i,"
      " angle %.5f rad = an eighth turn (%s one radian)" % (cmath.phase(tick), verdict(cmath.phase(tick), ONE)))
print("    read as an element it has no part across: 0 (misses one radian)")
print("  the generations' phase is a state of alternatives, which adds on dial 0 (round 54): no cross term,"
      " 0 (misses two ninths)")
print("  a run of N ticks, the aggregate: N eighth turns under A1, so %.5f rad a tick (misses one radian)" % (math.pi / 4))

print("\n== Summary ==")
print("  A1 gives one radian and not two ninths; A2 gives two ninths and not one radian; route A fails")
print("  B, as placed, gives neither; the assignment that fits (tick as aggregate, phase as a curved compose)")
print("  is the opposite of what the theory's own pieces say each is: route B fails, and the knob stays a fit")
