"""Round 42: harmonics. Koide's phase for the charged leptons, read from the Particle Data Group masses, and its band
from the tau's measurement error; then a search, fixed before computing, over harmonics of the angles the theory has
produced so far (each angle times p/q for whole numbers 1 <= p, q <= 9, and differences of two angles): which come
within the band, and how many would be expected to by chance. The theory's turns all have cosines that are whole
numbers or fractions (or square roots of fractions), while 2/9 of a radian is not such an angle (Lindemann's theorem,
cited, not proved here)."""
import itertools, math
import sys, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).parent))
from right_angle import koide_delta

ME, MMU, MTAU, DTAU = 0.51099895, 105.6583755, 1776.86, 0.12   # MeV, Particle Data Group
BASE = {   # angles the theory has produced, in degrees, with where they came from
    "15 (round 35)": 15.0, "30 (round 39)": 30.0, "60 (sixth turn, round 21)": 60.0, "90 (quarter turn, round 23)": 90.0,
    "120 (third turn, round 27)": 120.0, "edge gap (round 29)": math.degrees(2 * math.pi - 5 * math.acos(1 / 3)),
    "dihedral (round 29)": math.degrees(math.acos(1 / 3)), "fifths (round 30)": math.degrees(math.acos(4 / 5)),
    "fifths' other (round 30)": math.degrees(math.acos(3 / 5)),
}


def delta(mtau):
    r = sorted([math.sqrt(x) for x in (ME, MMU, mtau)], reverse=True)
    return koide_delta(r)


if __name__ == "__main__":
    lo, mid, hi = sorted(delta(MTAU + s * DTAU) for s in (-1, 0, 1))
    print("leptons' Koide phase: %.5f degrees, band %.5f to %.5f (tau mass error)" % (mid, lo, hi))
    print("2/9 of a radian: %.5f degrees, inside the band: %s" % (math.degrees(2 / 9), lo <= math.degrees(2 / 9) <= hi))
    cands = set()
    for (name, a) in BASE.items():
        for p in range(1, 10):
            for q in range(1, 10):
                cands.add((round(a * p / q, 9), "%s x %d/%d" % (name, p, q)))
    for (n1, a), (n2, b) in itertools.combinations(BASE.items(), 2):
        cands.add((round(abs(a - b), 9), "%s minus %s" % (n1, n2)))
    vals = sorted({v for v, _ in cands})
    print("harmonics tried:", len(vals), "different angles")
    hits = sorted({(v, n) for v, n in cands if lo <= v <= hi})
    print("inside the band:", hits if hits else "none")
    near = sorted(cands, key=lambda x: abs(x[0] - mid))[:5]
    for v, n in near:
        print("  closest: %.4f degrees, %s, off by %.4f degrees" % (v, n, v - mid))
    inrange = [v for v in vals if 0 < v < 60]
    print("expected chance hits: %.3f (%d angles between 0 and 60 degrees, band width %.5f)"
          % (len(inrange) * (hi - lo) / 60, len(inrange), hi - lo))
    gap = 15 - mid
    print("the gap 15 - phase = %.4f degrees; closest harmonics:" % gap)
    for v, n in sorted(cands, key=lambda x: abs(x[0] - gap))[:3]:
        print("  %.4f degrees, %s" % (v, n))
