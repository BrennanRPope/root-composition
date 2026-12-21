"""Round 58 (with the axiom 8 proposal, on a branch): the charges in the quark mass count, run as fixed in the README
before comparing. Each family's shape is t = (moving / staying)^2 of its square-root masses (t = 1 on the cone). Four
rules S1 to S4 read the colour filling (j filled of three slots) or its charge into t; a rule passes if both quark
families land in round 55's ranges (each rule keeps the leptons at t = 1). A bound on these four rules only."""
from fractions import Fraction as Fr

RANGE = {"down-type": (3 * Fr(7461, 10000) - 1, 3 * Fr(7495, 10000) - 1),   # round 55: t = 3Q - 1
         "up-type": (3 * Fr(8866, 10000) - 1, 3 * Fr(8887, 10000) - 1)}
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

