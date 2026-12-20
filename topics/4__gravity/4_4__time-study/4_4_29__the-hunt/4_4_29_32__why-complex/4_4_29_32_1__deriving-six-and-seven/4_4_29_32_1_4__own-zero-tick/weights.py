"""Round 46: the weights of the clock and the shift. Round 45's slot table X + X^2 + t Z + conj(t) Z^2 (weight 1 on the
shift, weight t = r e^(i a) on the clock) has the exact phase cos(3 phi) = (1 + r^3 cos 3a) / (1 + r^2)^(3/2). This
script checks that formula against the levels, reads what it says (15 deg is the largest phase at equal sizes; a
phase below 15 deg needs the sizes to differ), finds the weight the leptons need, and tests a list of weights fixed
before computing: every ratio of two numbers the theory has produced, at every angle its turns give."""
import itertools, math
import numpy as np

w = np.exp(2j * np.pi / 3)
Z = np.diag([1, w, w * w]); X = np.roll(np.eye(3), 1, axis=0)


def phase_levels(e):
    e = np.asarray(e, float); e = e - e.mean(); b2 = (e ** 2).sum() / 6
    return math.degrees(math.acos(max(-1.0, min(1.0, np.prod(e) / (2 * b2 ** 1.5))))) / 3


def phase_table(t):
    return phase_levels(np.linalg.eigvalsh(X + X @ X + t * Z + np.conj(t) * Z @ Z))


def phase_formula(r, a):
    return math.degrees(math.acos((1 + r ** 3 * math.cos(3 * a)) / (1 + r * r) ** 1.5)) / 3


print("== The exact phase ==")
rng = np.random.default_rng(3)
err = max(abs(phase_table(r * np.exp(1j * a)) - phase_formula(r, a)) for r, a in rng.uniform([0, 0], [3, 2 * math.pi], (200, 2)))
print("formula against the table's levels, 200 random weights: largest difference %.2e deg" % err)
print("equal sizes (r = 1), any angle: phase >= 15 deg; smallest over angles:",
      round(min(phase_formula(1, a) for a in np.linspace(0, 2 * math.pi, 721)), 6))
print("real weights: phase 0 at r = 0, 15 at r = 1, back to 0 as r grows; r and 1/r give the same phase")

print("\n== What the leptons need ==")
MASS = (0.51099895, 105.6583755, 1776.86); TAU_ERR = 0.12
lep = lambda mt: phase_levels(np.sqrt([MASS[0], MASS[1], mt]))
target = lep(MASS[2]); band = sorted((lep(MASS[2] - TAU_ERR), lep(MASS[2] + TAU_ERR)))
print("leptons' phase %.4f deg, band %.4f to %.4f from the tau's error" % (target, *band))
def solve(f, lo, hi):
    for _ in range(80):
        mid = (lo + hi) / 2
        (lo, hi) = (mid, hi) if f(mid) < target else (lo, mid)
    return lo
r0 = solve(lambda r: phase_formula(r, 0), 0, 1)
print("real clock weight: r = %.5f (or 1/r = %.5f), r^2 = %.5f; angle of (1, r) = %.4f deg" % (r0, 1 / r0, r0 * r0, math.degrees(math.atan(r0))))
print("with t = tan(theta): cos 3phi = cos^3 theta + sin^3 theta, so theta = %.4f deg" % math.degrees(math.atan(r0)))

print("\n== Weights the theory gives (fixed before computing) ==")
base = {"1": 1, "2": 2, "3": 3, "sqrt2": math.sqrt(2), "sqrt3": math.sqrt(3), "3-sqrt3": 3 - math.sqrt(3),
        "3+sqrt3": 3 + math.sqrt(3), "sqrt3-1": math.sqrt(3) - 1, "sqrt3+1": math.sqrt(3) + 1, "4": 4, "6": 6}
# 1/2, 1/3: plane and three-direction strengths (rounds 20, 21); sqrt2 hop and 2 stay (round 35); sqrt3 and the dial
# 1 - omega (rounds 36, 44); 3 -+ sqrt3 levels (rounds 35, 45); 4 and 6: the hop size^2 of round 41 and the trace.
angles = {"0": 0, "15": 15, "30": 30, "45": 45, "60": 60}
cands = {}
for (na, a), (nb, b) in itertools.product(base.items(), repeat=2):
    r = a / b
    for nang, ang in angles.items():
        p = phase_formula(r, math.radians(ang))
        cands[(na + "/" + nb, nang)] = p
vals = sorted(set(round(p, 9) for p in cands.values()))
hits = [k for k, p in cands.items() if band[0] <= p <= band[1]]
near = sorted(cands.items(), key=lambda kv: abs(kv[1] - target))[:5]
dens = sum(1 for p in vals if abs(p - target) < 1) / 2.0
print("weights tried:", len(cands), "giving", len(vals), "different phases")
print("in the band:", hits if hits else "none")
print("nearest:", [(k, round(p, 4)) for k, p in near])
print("expected in the band by chance: %.3f" % (dens * (band[1] - band[0])))

print("\n== Exact 2/9 of a radian ==")
print("cos 3phi = cos(2/3) would need (1 + r^3 cos 3a) / (1 + r^2)^(3/2) = cos(2/3); for any weight whose size and")
print("angle's cosine are roots of whole-number equations the left side is one too, and cos(2/3) is not (Lindemann).")
