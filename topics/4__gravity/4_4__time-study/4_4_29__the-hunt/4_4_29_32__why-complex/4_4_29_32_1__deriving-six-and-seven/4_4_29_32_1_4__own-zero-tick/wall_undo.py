"""Round 94: the cost of undoing a wall (method fixed before computing; see README).

One link, phase difference phi, energy phidot^2 + 2 s (1 - cos phi) (axiom 3c on the circle), action unit one radian per tick.
(a) tunnelling weight e^(-S), S = full-slip action = 16 sqrt(s); (b) exact lowest band width of the pendulum.
"""
import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
import numpy as np
from mpmath import mp, mpf, quad, sqrt, cos, pi, exp
from finite_tick import ratio_ppm, MEAS, ERR, TAU, TAU_ERR

mp.dps = 30
STRICT = float(ERR / MEAS * 10**6)


def action(s):
    # S = integral over a full turn of sqrt(2 m V), m = 2 (energy phidot^2), V = 2 s (1 - cos phi)
    return quad(lambda f: sqrt(2 * 2 * 2 * s * (1 - cos(f))), [0, pi, 2 * pi])


def band(s, q, nmax=60):
    n = np.arange(-nmax, nmax + 1)
    H = np.diag((n + q) ** 2 / 4.0 + 2 * s)            # p^2/(2m) with m = 2, plus the constant 2s
    off = -s * np.ones(len(n) - 1)                      # -2s cos(phi) couples n and n +/- 1 with -s
    H += np.diag(off, 1) + np.diag(off, -1)
    return np.linalg.eigvalsh(H)


def readings(sig):
    R = (1 / (8 * sig)) ** (mpf(1) / 3)
    return {"radius": R, "width": 2 * R, "sites": pi / (6 * sig)}


def main():
    rows = []
    for s in (mpf(1), mpf(1) / 2):
        S = action(s)
        e0 = band(float(s), 0.0)[0]; eh = band(float(s), 0.5)[0]
        width = abs(eh - e0)
        barrier = 4 * float(s); omega = float(sqrt(s))
        print(f"strength s = {float(s)}: barrier {barrier:.3f}, small-swing rate {omega:.3f}, lowest level {e0:.4f}")
        print(f"   full-slip action S = {float(S):.4f} (16 sqrt(s) = {float(16 * sqrt(s)):.4f}); e^(-S) = {float(exp(-S)):.4e}")
        print(f"   exact lowest band width = {width:.4e}"
              + ("   (lowest level above the barrier: no tunnelling regime)" if e0 > barrier else ""))
        for tag, sig in (("(a) e^(-S)", exp(-S)), ("(b) band width", mpf(width))):
            for k, n in readings(sig).items():
                p, t = ratio_ppm(n)
                ok = abs(float(p)) <= STRICT and abs(float(t - TAU)) <= float(TAU_ERR)
                rows.append((float(s), tag, k, float(sig), float(n), float(p), ok))
                print(f"   {tag:15s} tension {float(sig):.4e}  {k:6s} n = {float(n):12.2f}  ratio {float(p):+12.4f} ppm  passes {ok}")
    print("strict hits:", [r for r in rows if r[6]] or "none")
    return rows


def figure(rows):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from figure_save import save_small
    fig, ax = plt.subplots(1, 2, figsize=(11, 4.0))
    a = ax[0]
    f = np.linspace(0, 2 * np.pi, 300)
    for s, c in ((1.0, "tab:blue"), (0.5, "tab:orange")):
        a.plot(f, 2 * s * (1 - np.cos(f)), color=c, label=f"link energy, strength {s:g}")
        e0 = band(s, 0.0)[0]
        a.axhline(e0, color=c, ls=":", lw=1, label=f"lowest level, strength {s:g}")
    a.set_xticks([0, np.pi, 2 * np.pi]); a.set_xticklabels(["0", "half turn", "whole turn"])
    a.set_xlabel("phase across the link"); a.set_ylabel("energy (radians per tick)")
    a.set_title("Undoing a turn means crossing the half-turn hump"); a.legend(fontsize=7.5)
    b = ax[1]
    sig = np.logspace(-11, 1, 200)
    b.plot(sig, np.pi / (6 * sig), color="tab:green", label="steps read as grid sites")
    b.plot(sig, (1 / (8 * sig)) ** (1 / 3), color="tab:blue", label="steps read as radius")
    b.plot(sig, 2 * (1 / (8 * sig)) ** (1 / 3), color="tab:orange", label="steps read as width")
    b.axhline(650.37, color="tab:red", ls=":", label="count the muon needs")
    marks = {}
    for s, tag, k, sg, n, p, ok in rows:
        marks[(s, tag)] = sg
    for (s, tag), sg in marks.items():
        b.axvline(sg, color="0.35", ls="--", lw=0.8)
        b.annotate(f"{tag.split()[0]} s={s:g}", (sg, 3e3), rotation=90, fontsize=7, ha="right")
    b.set_xscale("log"); b.set_yscale("log"); b.set_ylim(0.1, 1e6)
    b.set_xlabel("wall tension (grid units)"); b.set_ylabel("meetings per tick, n")
    b.set_title("The four tensions the slip gives"); b.legend(fontsize=7, loc="lower left")
    fig.tight_layout()
    save_small(fig, "figures/wall_undo.png", dpi=110, bbox_inches="tight")


def after_look():
    """Looked at after the test, not counted: the strength each reading would need, and strength 2."""
    from scipy.optimize import brentq
    import math
    bw = lambda s: abs(band(s, 0.5)[0] - band(s, 0.0)[0])
    print("after the test, not counted: strength each reading would need")
    for name, target in (("sites", 8.05e-4), ("width", 3.636e-9), ("radius", 4.54e-10)):
        sb = brentq(lambda s: math.log(bw(s)) - math.log(target), 0.05, 6)
        sa = (math.log(1 / target) / 16) ** 2
        print(f"   {name:6s} band width needs s = {sb:.4f}; weight needs s = {sa:.4f}")
    w = bw(2.0)
    for k, n in readings(mpf(w)).items():
        print(f"   strength 2, band width {w:.4e}, {k:6s} n = {float(n):12.2f}, ratio {float(ratio_ppm(n)[0]):+.4f} ppm")


if __name__ == "__main__":
    figure(main())
    after_look()
