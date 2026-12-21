"""Round 56 (with the axiom 8 proposal, on a branch): the theory's own count of a quark family's shape, run as fixed
in the README before computing. Four readings (R1 to R4) built from pieces already in the theory, each giving Koide's
quotient Q for a family; a reading passes for a family if Q lies in round 55's range, and the count passes only if
one reading passes for both families."""
import math

RANGE = {"down-type": (0.7461, 0.7495), "up-type": (0.8866, 0.8887)}   # round 55
GEN = (1.0, 206.768, 3477.2)            # any family on the 45-degree cone; only its shape matters below

def Q(m):
    return sum(m) / sum(math.sqrt(x) for x in m) ** 2

def Q_at(theta):                        # an arrow at angle theta to the diagonal
    return 1 / (3 * math.cos(theta) ** 2)

cone = Q_at(math.pi / 4)
readings = [
    ("R1 colour as three alternatives of each generation, dial 0",
     Q(GEN)),                                               # each colour carries its generation's mass: same shape
    ("R2 nine (generation, colour) alternatives, summed over colour",
     Q([3 * m for m in GEN])),                              # each generation's mass times three: same shape
    ("R3 colour as a process: it reaches the tick's phase, not the state",
     cone),
    ("R4 read inside a quark-antiquark pairing: the walk curls to one radian",
     Q_at(1.0)),
]
print("== The four readings ==")
for name, q in readings:
    verdicts = []
    for fam, (lo, hi) in RANGE.items():
        verdicts.append("%s %s" % (fam, "pass" if lo <= q <= hi else "fail"))
    print("  %-66s Q = %.4f   %s" % (name, q, ", ".join(verdicts)))
print("  no reading passes for either family, so the count fails")

print("\n== Why no reading of these kinds can pass ==")
lo_d, hi_d = RANGE["down-type"]; lo_u, hi_u = RANGE["up-type"]
print("  down-type range %.4f to %.4f, up-type %.4f to %.4f: they do not overlap (gap %.4f)" % (lo_d, hi_d, lo_u, hi_u, lo_u - hi_d))
print("  R1 to R4 treat up-type and down-type quarks alike (the theory does not yet count their charges),")
print("  so each gives both families one Q, and one Q cannot lie in both ranges")

print("\n== What the two families would need (for the record, not a fit) ==")
for fam, (lo, hi) in RANGE.items():
    a_lo = math.degrees(math.acos(1 / math.sqrt(3 * lo))); a_hi = math.degrees(math.acos(1 / math.sqrt(3 * hi)))
    print("  %-9s angle to the diagonal %.2f to %.2f deg; moving part over staying part, squared, %.3f to %.3f" % (fam, a_lo, a_hi, 3 * lo - 1, 3 * hi - 1))
print("  both lie between the state reading (45 deg) and the compounded reading (57.30 deg)")
