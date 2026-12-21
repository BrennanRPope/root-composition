"""Round 88: is anything going round at the speed the muon needs? Run as fixed in the README before computing. Each
candidate's speed comes from its own source; its Thomas turn per loop, as a fraction of the loop, is gamma - 1; a
match is a speed within 5 % of the needed one (357 to 395 km/s)."""
import math

C = 299792.458                       # km/s
ALPHA = 1 / 137.035999084
ME_MMU = 0.51099895000 / 105.6583755
NEED_G1 = 7.88e-7
V_NEED = C * math.sqrt(1 - 1 / (1 + NEED_G1) ** 2)

cands = [
    ("electron bound in hydrogen or muonium (alpha c)", ALPHA * C, "loop"),
    ("muon's recoil in muonium (alpha c x m_e / m_mu)", ALPHA * C * ME_MMU, "loop"),
    ("light quarks in a proton (close to light's speed)", 0.99 * C, "loop"),
    ("charm quark in charmonium (v^2 about 0.3)", math.sqrt(0.3) * C, "loop"),
    ("bottom quark in bottomonium (v^2 about 0.1)", math.sqrt(0.1) * C, "loop"),
    ("waves on the theory's grid (light's speed)", C, "loop"),
    ("Earth's spin at the equator", 0.4651, "loop"),
    ("Earth's orbit round the Sun", 29.78, "loop"),
    ("Sun's orbit round the galaxy", 230.0, "loop"),
    ("Sun through the cosmic microwave background", 369.8, "straight"),
]
print("needed: %.1f km/s (gamma - 1 = %.2e); a match is 357 to 395 km/s, and must be a loop" % (V_NEED, NEED_G1))
for name, v, kind in cands:
    b = v / C
    g1 = 1 / math.sqrt(1 - b * b) - 1 if b < 1 else float("inf")
    if kind == "straight":
        g1 = 0.0
    ratio = g1 / NEED_G1
    speed_ok = abs(v / V_NEED - 1) <= 0.05
    verdict = "match" if speed_ok and kind == "loop" else ("speed matches, but a straight drift leaves no turn"
                                                           if speed_ok else "no match")
    print("  %-52s %10.3f km/s; turn per loop over the needed: %s -> %s"
          % (name, v, ("%.3g" % ratio) if math.isfinite(ratio) else "infinite", verdict))
print("  theory's wall swing and settling: no speed fixed (the wall mass has no value) -> no match")
print("\n== Late candidate, added after the speeds above were computed: the muon's own inner motion ==")
print("  as the theory pictures a particle, its energy circulates at light's speed (round 86): infinite tilt -> no match")
print("  its standing pattern in a held box (rounds 23 and 78) has parts moving both ways at light's speed and no net"
      " circling below it -> no match")
print("  its motion through space can be any speed, so it fixes nothing -> no match")
print("  the same inner picture holds for the electron and the tau, so it would tilt all three alike, but nothing in it"
      " runs at a fixed speed below light's")
