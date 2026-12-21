"""Round 89: does the muon's gap change through the year? Reading only, with one extra assumption made explicit: the
rule (Koide's two thirds, phase two ninths) is exact in the rest frame of the cosmic microwave background, and a
laboratory moving at speed v sees the phase reduced by gamma(v) - 1 (round 86's size, without its loop). The Earth's
orbit adds about 29.8 km/s to the Sun's 369.8 km/s drift, projected on the drift's direction; the predicted swing of the
muon-to-electron ratio and of muonium's ground-state hyperfine splitting through the year follows."""
import math

C = 299792.458
V_SUN = 369.82          # km/s, the Sun through the cosmic microwave background
V_EARTH = 29.78         # km/s, the Earth round the Sun
BETA_ECL = math.radians(-11.1)    # ecliptic latitude of the drift's direction (approximate)
RATIO_SENS = 12.6       # d(ln ratio)/d(ln phase) near two ninths, from rounds 82 and 85: 9.8 ppm per 7.88e-7 relative
HFS = 4463.302765e6     # Hz, muonium ground-state hyperfine splitting (LAMPF, 1999)

def g1(v):
    b = v / C
    return 1 / math.sqrt(1 - b * b) - 1

proj = V_EARTH * math.cos(BETA_ECL)
lo, mid, hi = g1(V_SUN - proj), g1(V_SUN), g1(V_SUN + proj)
print("== The prediction ==")
print("  Earth's speed through the background over the year: %.1f to %.1f km/s" % (V_SUN - proj, V_SUN + proj))
print("  phase reduction: %.3e to %.3e (needed for the gap: 7.88e-07; at the Sun's mean speed %.3e)" % (lo, hi, mid))
r_lo, r_hi = RATIO_SENS * lo, RATIO_SENS * hi
print("  muon-to-electron ratio shift from the rule: %.2f to %.2f parts per million; swing through the year %.2f ppm"
      " peak to peak" % (1e6 * r_lo, 1e6 * r_hi, 1e6 * (r_hi - r_lo)))
print("  muonium hyperfine splitting, which goes as one over the muon's mass: swing %.1f kHz peak to peak"
      % (1e-3 * HFS * (r_hi - r_lo)))
print("  fastest drift through the year: %.0f Hz per day" % (HFS * (r_hi - r_lo) / 2 * 2 * math.pi / 365.25))

print("\n== Against published measurements ==")
lampf, lampf_err = 4463.302765e6, 53.0
museum, museum_err = 4463.302e6, 4e3
print("  LAMPF (1999): %.0f +- %.0f Hz; MuSEUM zero field (2021): %.0f +- %.0f Hz; difference %.0f Hz"
      % (lampf, lampf_err, museum, museum_err, lampf - museum))
print("  the predicted swing (%.1f kHz) is larger than both errors, but the two agree whatever the season only if they"
      " taken at different times of year; the sources read here don't give the data-taking dates"
      % (1e-3 * HFS * (r_hi - r_lo)))
print("  -> inconclusive from these two numbers alone")
