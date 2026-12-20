"""Round 47: a clock that counts in radians. Three generations meet round a ring (round 34): each hop carries a turn b.
The levels are a + 2|b| cos(phi + 120 k) with phi = arg b, and their product is a^3 - 3a|b|^2 + 2 Re(b^3): the phase
enters only through b^3, the turn picked up going once round the ring. A radian clock makes each hop's turn
e^(i tau) with tau a number of radians per tick, so Koide's phase is tau itself. This script checks that reading,
tests a list of tick rates fixed before computing (n/d radians with n and d among the theory's counts), and says what
the one hit would predict."""
import itertools, math
import numpy as np

MASS = (0.51099895, 105.6583755, 1776.86); TAU_ERR = 0.12


def phase_levels(e):
    e = np.asarray(e, float); e = e - e.mean(); b2 = (e ** 2).sum() / 6
    return math.degrees(math.acos(max(-1.0, min(1.0, np.prod(e) / (2 * b2 ** 1.5))))) / 3


print("== The ring reads the hop three times ==")
w = np.exp(2j * np.pi / 3); X = np.roll(np.eye(3), 1, axis=0)
rng = np.random.default_rng(5); worst = 0
for _ in range(100):
    a, r, th = rng.uniform(-2, 2), rng.uniform(0.1, 2), rng.uniform(0, 2 * math.pi)
    b = r * np.exp(1j * th)
    H = a * np.eye(3) + b * X + np.conj(b) * X @ X
    lv = np.sort(np.linalg.eigvalsh(H))
    pred = np.sort([a + 2 * r * math.cos(th + 2 * math.pi * k / 3) for k in range(3)])
    worst = max(worst, abs(lv - pred).max(), abs(np.prod(lv) - (a ** 3 - 3 * a * r * r + 2 * (b ** 3).real)))
print("levels a + 2|b|cos(arg b + 120k) and product a^3 - 3a|b|^2 + 2Re(b^3), 100 random rings: largest error %.1e" % worst)
print("so Koide's phase is arg b (mod 120 deg): a third of the turn round the ring, arg(b^3)")

print("\n== The leptons ==")
lep = lambda mt: math.radians(phase_levels(np.sqrt([MASS[0], MASS[1], mt])))
target = lep(MASS[2]); band = sorted((lep(MASS[2] - TAU_ERR), lep(MASS[2] + TAU_ERR)))
print("phase %.7f rad (%.4f deg), band %.7f to %.7f rad" % (target, math.degrees(target), *band))
print("turn round the ring 3 phi = %.6f rad; cos(3 phi) band %.7f to %.7f; cos(2/3) = %.9f" % (
    3 * target, math.cos(3 * band[1]), math.cos(3 * band[0]), math.cos(2 / 3)))

print("\n== Tick rates n/d radians, n and d among the theory's counts (fixed before computing) ==")
counts = [1, 2, 3, 4, 6, 8, 9, 12, 24, 27]
# 2: doubling, both orders; 3: generations, slots, third-turn; 4: quarter-turn; 6: hexagon units; 8: colour's eight
# and octonion units; 9: nine-part numbers; 12: Hesse lines; 24: tetrahedron's double cover; 27: the Heisenberg group
rates = {}
for n, d in itertools.product(counts, repeat=2):
    t = n / d
    if 0 < t < math.radians(60):
        rates.setdefault(round(t, 12), []).append(f"{n}/{d}")
inband = {t: v for t, v in rates.items() if band[0] <= t <= band[1]}
dens = sum(1 for t in rates if abs(math.degrees(t) - math.degrees(target)) < 5) / 10.0
print("distinct rates below 60 deg:", len(rates), "; in the band:", inband)
print("expected in the band by chance: %.4f" % (dens * math.degrees(band[1] - band[0])))
near = sorted(rates, key=lambda t: abs(t - target))[:4]
print("nearest:", [(rates[t][0], round(math.degrees(t), 4)) for t in near])

print("\n== What a 2/9 tick would predict ==")
def masses(phi, Q=2 / 3, scale=1.0):
    # sqrt m_k = s (1 + c cos(phi + 120 k)), Q = (1 + c^2/2)/3 -> c = sqrt(2)
    c = math.sqrt(6 * Q - 2)
    return sorted((scale * (1 + c * math.cos(phi + 2 * math.pi * k / 3))) ** 2 for k in range(3))
m = masses(2 / 9)
sc = MASS[1] / m[1]
pred = [x * sc for x in m]
print("with Q = 2/3 and phase 2/9 rad, scaled to the muon: electron %.6f MeV (measured %.6f), tau %.3f MeV (measured %.2f +- %.2f)" % (
    pred[0], MASS[0], pred[2], MASS[2], TAU_ERR))
print("the turn round the ring would be 3 x 2/9 = 2/3 rad, the same number as Koide's quotient 2/3 (an observation, not derived)")
