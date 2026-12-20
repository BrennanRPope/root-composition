"""Round 43: a phase along the time helix. In the polar view about the wall (page 4.4.20), a step with value m turns
by arg m and climbs by ln|m|: the helix measures turning and climbing in radians and in the log's own units. This
script asks, with a search fixed before computing, whether a helix step of the theory's whole-number cells gives the
leptons' Koide phase, about 2/9 of a radian: turns arg(a + bi) and arg(a + b w) (w a third of a turn) for whole a, b
from -9 to 9, climbs ln(p/q) for whole p, q from 1 to 9, and those turns and climbs times n/d for whole n, d from 1 to
9 (a whole-number rate along the helix). It reports the hits inside the band and the number expected by chance."""
import math
import sys, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).parent))
from harmonics import delta, MTAU, DTAU

if __name__ == "__main__":
    lo, mid, hi = sorted(math.radians(delta(MTAU + s * DTAU)) for s in (-1, 0, 1))
    print("target: %.6f to %.6f radians (2/9 = %.6f)" % (lo, hi, 2 / 9))
    steps = {}
    w = complex(-0.5, math.sqrt(3) / 2)
    for a in range(-9, 10):
        for b in range(-9, 10):
            for name, z in (("arg(%d + %di)" % (a, b), complex(a, b)), ("arg(%d + %dw)" % (a, b), a + b * w)):
                if abs(z) > 0 and abs(z.imag) > 1e-12:
                    steps[name] = abs(math.atan2(z.imag, z.real))
    for p in range(1, 10):
        for q in range(1, 10):
            if p != q:
                steps["ln(%d/%d)" % (p, q)] = abs(math.log(p / q))
    base = len(steps)
    cands = {}
    for name, v in steps.items():
        for n in range(1, 10):
            for d in range(1, 10):
                cands["%s x %d/%d" % (name, n, d)] = v * n / d
    vals = sorted(set(round(v, 12) for v in cands.values()))
    print("helix steps tried:", base, "; with whole-number rates:", len(vals), "different values")
    hits = sorted((v, k) for k, v in cands.items() if lo <= v <= hi)
    print("inside the band:", len(hits))
    for v, k in hits[:10]:
        print("  %.7f  %s" % (v, k))
    inrange = [v for v in vals if 0 < v < math.pi / 2]
    print("expected by chance: %.2f (values between 0 and a quarter turn, band width %.2e rad)"
          % (len(inrange) * (hi - lo) / (math.pi / 2), hi - lo))
    near = sorted(steps.items(), key=lambda kv: abs(kv[1] - mid))[:5]
    print("nearest single steps (rate 1):")
    for k, v in near:
        print("  %.6f  %s, off by %.4f degrees" % (v, k, math.degrees(v - mid)))
