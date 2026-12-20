"""Round 57 (with the axiom 8 proposal, on a branch): deriving the charges, run as fixed in the README before
comparing. A state fills some of three colour slots; charge adds over the filled slots, is the same in each slot, and
the full cell is the electron's -1. The script lists the eight fillings, groups them by what the shift does, gives
each its charge, and compares the groups with one generation's known charges and colour counts."""
from fractions import Fraction as Fr
from itertools import product

fills = list(product((0, 1), repeat=3))
shift = lambda f: (f[2], f[0], f[1])
slot = Fr(-1, 3)                                  # rule 3 and 4: three equal shares of the electron's -1

print("== The eight fillings ==")
for f in fills:
    orbit = {f, shift(f), shift(shift(f))}
    print("  %s filled %d  charge %5s  %s" % ("".join("#" if x else "." for x in f), sum(f), sum(f) * slot,
                                              "colourless" if len(orbit) == 1 else "one of %d colours" % len(orbit)))

print("\n== Grouped by charge, against one generation ==")
known = {0: ("neutrino", Fr(0), 1), 1: ("down-type quark", Fr(-1, 3), 3),
         2: ("anti-up-type quark (its opposite, the up-type quark: +2/3)", Fr(-2, 3), 3), 3: ("electron", Fr(-1), 1)}
ok = True
for j in range(4):
    group = [f for f in fills if sum(f) == j]
    q = j * slot
    name, kq, kn = known[j]
    match = (q == kq) and (len(group) == kn)
    ok &= match
    print("  %d filled: %d state%s, charge %5s   known: %-58s %5s, %d   %s" % (j, len(group), "" if len(group) == 1 else "s", q, name, kq, kn, "match" if match else "MISS"))
print("  pass" if ok else "  fail")

print("\n== What the charges give the quark count of round 56 (not computed here) ==")
print("  the up-type and down-type families now differ in a number the theory derives: two filled slots against one")
