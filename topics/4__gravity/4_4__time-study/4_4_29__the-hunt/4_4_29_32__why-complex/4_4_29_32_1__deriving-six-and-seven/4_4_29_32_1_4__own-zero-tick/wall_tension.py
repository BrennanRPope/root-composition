"""Round 92: can the theory set the wall tension? Four routes fixed before computing (see README).

Grid units: one step, one tick, light's speed one, energies as rates in radians per tick.
Round 81's balance with one count: E(R) = sigma * 4 pi R^2 + pi / R, least at R = (1 / (8 sigma))^(1/3).
"""
import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from mpmath import mp, mpf, pi, sqrt
from finite_tick import ratio_ppm, MEAS, ERR, TAU, TAU_ERR

mp.dps = 30
STRICT = float(ERR / MEAS * 10**6)


def readings(R):
    return {"radius": R, "width": 2 * R, "sites": 4 * pi / 3 * R**3}


def main():
    routes = {
        "T1 mirror cell, quarter turn per tick": pi / 2,
        "T2 sixth-turn cell, sixth of a turn per tick": pi / 3,
        "T3 one link of the pull, strength one half, stretch one": mpf(1) / 2,
    }
    out = []
    print(f"strict bar: within {STRICT:.4f} ppm; tau within {float(TAU_ERR)} MeV")
    for name, sigma in routes.items():
        R = (1 / (8 * sigma)) ** (mpf(1) / 3)
        out.append((name, sigma, R))
    # T4: wall rest rate = lowest rate of a box as wide as the cell, pi / (2R); E = 2 pi^2 R + pi / R
    R4 = 1 / sqrt(2 * pi)
    out.append(("T4 wall holds its own cell's lightest level", pi / (2 * R4), R4))
    for name, sigma, R in out:
        print(f"{name}: tension {float(sigma):.4f}, balanced radius {float(R):.3f} grid steps")
        for k, n in readings(R).items():
            p, t = ratio_ppm(n)
            ok = abs(float(p)) <= STRICT and abs(float(t - TAU)) <= float(TAU_ERR)
            note = "  (under one meeting per tick)" if n < 1 else ""
            print(f"    {k:6s} n = {float(n):8.3f}: ratio {float(p):+14.1f} ppm, tau {float(t):9.2f} MeV, passes {ok}{note}")
    print("needed for the measured ratio (round 91): radius 4.5e-10, width 3.6e-09, sites 8.05e-04")
    smallest = min(float(s) for _, s, _ in out)
    print(f"smallest tension any route sets: {smallest:.3f}; the largest needed (sites) is "
          f"{smallest / 8.05e-4:.0f} times smaller")
    return out


def figure(out):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    import numpy as np
    from figure_save import save_small
    fig, ax = plt.subplots(figsize=(7.5, 4.4))
    sig = np.logspace(-11, 1, 200)
    for lab, f, c in [("radius", lambda s: (1 / (8 * s)) ** (1 / 3), "tab:blue"),
                      ("width", lambda s: 2 * (1 / (8 * s)) ** (1 / 3), "tab:orange"),
                      ("grid sites", lambda s: np.pi / (6 * s), "tab:green")]:
        ax.plot(sig, f(sig), color=c, label=f"steps per tick read as the cell's {lab}")
    ax.axhline(650.37, color="tab:red", ls=":", label="count the muon needs")
    ax.axhline(1, color="0.5", lw=0.8)
    for name, s, _ in out:
        ax.axvline(float(s), color="0.3", ls="--", lw=0.8)
        ax.annotate(name.split()[0], (float(s), 2e4), rotation=90, fontsize=8, ha="right")
    ax.axvspan(4.5e-10, 8.05e-4, color="tab:red", alpha=0.08, label="tensions the muon would need")
    ax.set_xscale("log"); ax.set_yscale("log"); ax.set_ylim(0.05, 1e5)
    ax.set_xlabel("wall tension (grid units)"); ax.set_ylabel("meetings per tick, n")
    ax.set_title("Every tension a single cell sets is of order one: cells one step across")
    ax.legend(fontsize=7.5, loc="lower left")
    fig.tight_layout()
    save_small(fig, "figures/wall_tension.png", dpi=110, bbox_inches="tight")


if __name__ == "__main__":
    figure(main())
