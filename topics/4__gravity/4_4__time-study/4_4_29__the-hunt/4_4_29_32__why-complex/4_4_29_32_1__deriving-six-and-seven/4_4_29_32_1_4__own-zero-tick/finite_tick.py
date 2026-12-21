"""Round 90: a tick of finitely many steps (test fixed before computing; see README).

n small meetings per radian turn the hand by n*arctan(1/n). The leptons' phase is (2/9)*n*arctan(1/n),
Koide's ratio two thirds. Candidates for n: the theory's fourteen counts and products of two of them.
"""
import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from mpmath import mp, mpf, cos, sqrt, pi, atan, findroot

mp.dps = 30
COUNTS = [2, 3, 4, 6, 8, 9, 12, 24, 27, 16, 21, 35, 52, 78]
MEAS, ERR = mpf("206.7682830"), mpf("0.0000046")
TAU, TAU_ERR, ME = mpf("1776.93"), mpf("0.09"), mpf("0.51099895")


def masses(phase):
    s = sorted(1 + sqrt(2) * cos(phase + 2 * pi * k / 3) for k in range(3))
    return [(x / s[0]) ** 2 for x in s]


def ratio_ppm(n):
    f = n * atan(1 / mpf(n)) if n else mpf(1)
    r = masses(mpf(2) / 9 * f)
    return (r[1] / MEAS - 1) * 10**6, ME * r[2]


def main():
    cands = {}
    for a in COUNTS:
        cands.setdefault(a, f"{a}")
    for i, a in enumerate(COUNTS):
        for b in COUNTS[i:]:
            cands.setdefault(a * b, f"{a} x {b}")
    strict_ppm = ERR / MEAS * 10**6
    print(f"limit rule (n infinite): {float(ratio_ppm(0)[0]):+.3f} ppm, tau {float(ratio_ppm(0)[1]):.3f} MeV")
    print(f"strict bar: within {float(strict_ppm):.4f} ppm; loose bar: within 1 ppm")
    # n that hits exactly, and the n window for each bar
    nstar = findroot(lambda n: ratio_ppm(n)[0], 650)
    lo_s = findroot(lambda n: ratio_ppm(n)[0] + strict_ppm, 650)
    hi_s = findroot(lambda n: ratio_ppm(n)[0] - strict_ppm, 650)
    lo_l = findroot(lambda n: ratio_ppm(n)[0] + 1, 650)
    hi_l = findroot(lambda n: ratio_ppm(n)[0] - 1, 650)
    print(f"exact n {float(nstar):.2f}; strict window {float(lo_s):.2f} to {float(hi_s):.2f}; "
          f"loose window {float(lo_l):.1f} to {float(hi_l):.1f}")
    print(f"{len(cands)} distinct candidates from {len(COUNTS)} counts")
    rows = []
    for n in sorted(cands):
        p, t = ratio_ppm(n)
        rows.append((n, cands[n], float(p), float(t)))
    near = sorted(rows, key=lambda r: abs(r[2]))[:8]
    print("nearest candidates (n, made as, ppm, tau MeV, strict?, loose?, tau ok?):")
    for n, how, p, t in near:
        print(f"  {n:5d}  {how:8s}  {p:+9.4f}  {t:9.3f}  {abs(p) <= float(strict_ppm)}  {abs(p) <= 1}"
              f"  {abs(t - float(TAU)) <= float(TAU_ERR)}")
    # chance: candidate density near the target (between 300 and 1300)
    dense = [r for r in rows if 300 <= r[0] <= 1300]
    density = len(dense) / 1000
    print(f"candidates between 300 and 1300: {len(dense)}, about {density:.3f} per unit of n")
    print(f"expected by chance: strict {density * float(hi_s - lo_s):.3f}, loose {density * float(hi_l - lo_l):.2f}")
    strict_hits = [r for r in rows if abs(r[2]) <= float(strict_ppm)]
    loose_hits = [r for r in rows if abs(r[2]) <= 1]
    print("strict hits:", [(r[0], r[1]) for r in strict_hits] or "none")
    print("loose hits:", [(r[0], r[1]) for r in loose_hits] or "none")
    return rows, float(nstar), (float(lo_l), float(hi_l))


def figure(rows, nstar, loose):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from figure_save import save_small
    fig, ax = plt.subplots(1, 2, figsize=(11, 4.2))
    ns = [r[0] for r in rows]; ps = [r[2] for r in rows]
    import numpy as np
    grid = np.logspace(2, 3.8, 400)
    curve = [float(ratio_ppm(mpf(g))[0]) for g in grid]
    a = ax[0]
    a.plot(grid, curve, color="0.4", lw=1, label="any n")
    a.scatter(ns, ps, s=14, color="tab:blue", zorder=3, label="the theory's counts and products")
    a.axhline(0, color="k", lw=0.8); a.set_xscale("log"); a.set_ylim(-40, 15); a.set_xlim(100, 6300)
    a.axvline(nstar, color="tab:red", ls=":", lw=1)
    a.set_xlabel("small meetings per radian, n"); a.set_ylabel("muon ratio minus measured (ppm)")
    a.set_title("Fewer steps shorten the turn; about 650 closes the gap"); a.legend(fontsize=8, loc="lower right")
    b = ax[1]
    near = [r for r in rows if 590 <= r[0] <= 710]
    b.axhspan(-1, 1, color="tab:green", alpha=0.15, label="within 1 ppm")
    b.axhspan(-0.022, 0.022, color="tab:green", alpha=0.5, label="within the measured error")
    b.scatter([r[0] for r in near], [r[2] for r in near], color="tab:blue", zorder=3)
    for r in near:
        b.annotate(r[1].replace(" x ", "×"), (r[0], r[2]), fontsize=7, xytext=(3, 4), textcoords="offset points")
    xs = np.linspace(590, 710, 200)
    b.plot(xs, [float(ratio_ppm(mpf(x))[0]) for x in xs], color="0.4", lw=1)
    b.axvline(nstar, color="tab:red", ls=":", lw=1, label=f"exact n = {nstar:.1f}")
    b.set_ylim(-1.6, 1.6); b.set_xlim(590, 710); b.set_xlabel("n"); b.set_title("Near 650: 648 = 24×27 is close but outside the error")
    b.legend(fontsize=8, loc="upper left")
    fig.tight_layout()
    save_small(fig, "figures/finite_tick.png", dpi=110, bbox_inches="tight")


if __name__ == "__main__":
    rows, nstar, loose = main()
    figure(rows, nstar, loose)
