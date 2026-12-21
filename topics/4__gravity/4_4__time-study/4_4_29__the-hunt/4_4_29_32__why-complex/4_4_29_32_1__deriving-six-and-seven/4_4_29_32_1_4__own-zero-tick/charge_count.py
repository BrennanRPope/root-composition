"""Round 58 (with the axiom 8 proposal, on a branch): the charges in the quark mass count, run as fixed in the README
before comparing. Each family's shape is t = (moving / staying)^2 of its square-root masses (t = 1 on the cone). Four
rules S1 to S4 read the colour filling (j filled of three slots) or its charge into t; a rule passes if both quark
families land in round 56's ranges (each rule keeps the leptons at t = 1). After the test, for the record and not
counted: what a straight line in the signed charge would need."""
from fractions import Fraction as Fr

RANGE = {"down-type": (Fr(1147, 1000), Fr(1341, 1000)), "up-type": (Fr(1642, 1000), Fr(1691, 1000))}
fam = {"electron": (3, Fr(-1)), "down-type": (1, Fr(-1, 3)), "up-type": (2, Fr(2, 3))}   # (j of its filling, charge)

def parts(j):
    return Fr(j * j, 3), Fr(j * (3 - j), 3)          # staying squared, moving squared

rules = {
    "S1 1 + m/3": lambda j, q: 1 + parts(j)[1] / 3,
    "S2 1 + m/s": lambda j, q: 1 + parts(j)[1] / parts(j)[0],
    "S3 1 + (1 - |q|)": lambda j, q: 1 + (1 - abs(q)),
    "S4 1 + (q - q_e)/3": lambda j, q: 1 + (q + 1) / 3,
}
print("== The four rules ==")
for name, f in rules.items():
    t = {k: f(j, q) for k, (j, q) in fam.items()}
    ok = all(RANGE[k][0] <= t[k] <= RANGE[k][1] for k in RANGE)
    print("  %-20s electron t = %-5s down-type t = %-6s (%.3f)  up-type t = %-5s (%.3f)  %s" % (
        name, t["electron"], t["down-type"], float(t["down-type"]), t["up-type"], float(t["up-type"]), "PASS" if ok else "fail"))
print("  no rule passes")

print("\n== For the record, not counted: the shape against the charge ==")
print("  size of the charge |q|: electron 1 -> t = 1, down-type 1/3 -> 1.147..1.341, up-type 2/3 -> 1.642..1.691")
print("  not monotone in |q| (the largest charge has the smallest t), so no rule in the charge's size alone that rises or falls with it can pass")
print("  signed charge q: -1 -> 1, -1/3 -> about 1.24, +2/3 -> about 1.67: it rises with q")
lo_d, hi_d = RANGE["down-type"]; lo_u, hi_u = RANGE["up-type"]
sd = ((lo_d - 1) / Fr(2, 3), (hi_d - 1) / Fr(2, 3)); su = ((lo_u - 1) / Fr(5, 3), (hi_u - 1) / Fr(5, 3))
lo, hi = max(sd[0], su[0]), min(sd[1], su[1])
print("  a straight line t = 1 + c (q - q_e) through the leptons needs c in %.4f..%.4f (down-type) and %.4f..%.4f (up-type)" % (sd[0], sd[1], su[0], su[1]))
print("  both: c in %.4f..%.4f; S4's c = 1/3 = %.4f is below it; c would be a chosen number (a forced fit) unless the theory gives it" % (lo, hi, 1 / 3))
