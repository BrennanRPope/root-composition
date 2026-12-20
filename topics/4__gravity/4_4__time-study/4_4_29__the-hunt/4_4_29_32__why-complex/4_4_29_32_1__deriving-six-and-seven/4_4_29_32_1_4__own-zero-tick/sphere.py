"""Round 52: the generations on a sphere. Read the three square-root masses as one arrow v = (sqrt m1, sqrt m2,
sqrt m3). Dropping the overall scale puts v on the unit sphere; Koide's quotient Q = 2/3 says v sits at 45 degrees to
the diagonal (1, 1, 1), on one circle of that sphere, and the phase is where on the circle. Split v into its staying
part (along the diagonal, the same for every generation) and its moving part (the rest): the 45 degree cone is where
the two parts are the same size. This script measures where the leptons and quarks sit, and checks which pieces of the
theory put three generations on the cone, fixed before computing."""
import math
import numpy as np

def angle_to_diagonal(levels):
    v = np.asarray(levels, float)
    return math.degrees(math.acos(v.sum() / (math.sqrt(3) * np.linalg.norm(v))))

def parts(levels):
    v = np.asarray(levels, float); par = v.mean() * np.ones(3); per = v - par
    return np.linalg.norm(par), np.linalg.norm(per)

print("== Where the triplets sit (masses from the Particle Data Group; quarks inferred through QCD) ==")
for name, m in (("charged leptons", (0.51099895, 105.6583755, 1776.86)),
                ("down, strange, bottom", (4.67, 93.4, 4180.0)), ("up, charm, top", (2.16, 1270.0, 172690.0))):
    s = np.sqrt(m); p, q = parts(s)
    print("  %-22s angle to the diagonal %.4f deg; moving part / staying part %.5f" % (name, angle_to_diagonal(s), q / p))

print("\n== The theory's tables (fixed before computing) ==")
def floor_levels(phi):
    e = np.array([2 * math.cos(phi + 2 * math.pi * k / 3) for k in range(3)])
    return e - e.min()
rows = [("round 34: the ring's meeting, stay 2, hop 1", np.linalg.eigvalsh(2 * np.eye(3) + np.roll(np.eye(3), 1, 0) + np.roll(np.eye(3), -1, 0))),
        ("round 41: a tick difference (levels -0.64, 1.14, 5.50)", np.array([-0.64, 1.14, 5.50])),
        ("round 45: clock and shift with the floor stay (15 deg)", floor_levels(math.radians(15))),
        ("leptons' phase 2/9 rad with the floor stay", floor_levels(2 / 9)),
        ("phase 0 with the floor stay", floor_levels(0.0))]
for name, lv in rows:
    p, q = parts(lv)
    print("  %-56s angle %.4f deg; moving/staying %.4f" % (name, angle_to_diagonal(lv), q / p))
for phi_deg in (0, 2 / 9 * 180 / math.pi, 15, 30, 45):
    lv = [2 + 2 * math.sqrt(2) * math.cos(math.radians(phi_deg) + 2 * math.pi * k / 3) for k in range(3)]
    print("  round 35's hop (size sqrt2, stay 2) at phase %7.4f deg: angle %.4f deg" % (phi_deg, angle_to_diagonal(lv)))
print("  round 35's hop puts every phase on the 45 deg cone; with the 2/9 hop angle of rounds 47 to 49 it lands on the leptons")
print("  the floor stay puts the levels on the 45 deg cone only at 15 deg; at the leptons' phase it gives %.4f deg" %
      angle_to_diagonal(floor_levels(2 / 9)))

print("\n== The cone as equal parts ==")
rng = np.random.default_rng(7); worst = 0
for _ in range(200):
    a = rng.uniform(-3, 3); c = rng.normal(size=3); c -= c.mean(); e = a + c
    Q = (e ** 2).sum() / e.sum() ** 2 if abs(e.sum()) > 1e-9 else None
    if Q:
        worst = max(worst, abs(3 * (e ** 2).sum() - 2 * e.sum() ** 2 - 3 * ((c ** 2).sum() - 3 * a * a)))
print("3 sum e^2 - 2 (sum e)^2 = 3 (|moving|^2 - |staying|^2) on 200 random triples: largest error %.1e" % worst)
print("so Q = 2/3 exactly when the moving part is as large as the staying part: the 45 deg cone")
