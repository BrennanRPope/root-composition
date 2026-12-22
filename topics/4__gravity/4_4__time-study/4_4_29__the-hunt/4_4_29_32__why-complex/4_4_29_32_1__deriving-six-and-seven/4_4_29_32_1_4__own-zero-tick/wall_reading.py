"""Round 96: the one test left once both choices are derived (see README).
Wall = a link held at half a turn (energy W, the lowest band's width at the pull's own strength, one);
steps per tick = the cell's radius in grid steps (the clock hand runs from centre to rim)."""
import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from mpmath import mpf
from wall_undo import band
from finite_tick import ratio_ppm, MEAS, ERR, TAU, TAU_ERR

s = 1.0
W = abs(band(s, 0.5)[0] - band(s, 0.0)[0])
R = (1 / (8 * mpf(W))) ** (mpf(1) / 3)
p, t = ratio_ppm(R)
strict = float(ERR / MEAS * 10**6)
print(f"strength {s}: wall energy W = {W:.6e} per link (tension, grid units)")
print(f"balanced radius = steps per tick n = {float(R):.3f}")
print(f"muon-to-electron ratio minus measured: {float(p):+.2f} ppm (bar {strict:.4f}); tau {float(t):.2f} MeV")
print("passes:", abs(float(p)) <= strict and abs(float(t - TAU)) <= float(TAU_ERR))
print("note: this is row '(b) band width, radius, s = 1' of round 94's table, already computed there")
