"""Round 91: what in the cell counts as a step? Six readings fixed before computing (see README)."""
import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from mpmath import mp, mpf, pi
from finite_tick import ratio_ppm, MEAS, ERR, TAU, TAU_ERR

mp.dps = 30
STRICT = float(ERR / MEAS * 10**6)
SIGMA81 = mpf("1e-4")            # round 81's hand-set tension
R81_GRID = mpf("10.99")          # round 81's least-energy radius on the grid at that tension


def radius(sigma):               # round 81/84 smooth balance, one count: R = (1/(8 sigma))^(1/3)
    return (1 / (8 * sigma)) ** (mpf(1) / 3)


def judge(n):
    p, t = ratio_ppm(n)
    return float(p), float(t), abs(float(p)) <= STRICT and abs(float(t - TAU)) <= float(TAU_ERR)


def closes(n, mmax=400):
    """True if some m <= mmax meetings of (1 + i/n) bring the hand back to direction zero."""
    re, im = 1, 0
    for m in range(1, mmax + 1):
        re, im = re * n - im, re + im * n          # times (n + i), whole numbers only
        if im == 0 and re > 0:
            return m
    return None


def main():
    rows = []
    R = radius(SIGMA81)
    rows.append(("A radius, smooth, tension 1e-4", R, True))
    rows.append(("A radius, on the grid, tension 1e-4", R81_GRID, True))
    rows.append(("B width, tension 1e-4", 2 * R81_GRID, True))
    rows.append(("C sites, tension 1e-4", 4 * pi / 3 * R81_GRID ** 3, True))
    for name, k in [("D neighbours, cubes", 6), ("D neighbours, close-packed", 12), ("D neighbours, truncated octahedron", 14)]:
        rows.append((name, mpf(k), False))
    rows.append(("E parts of the nine-part cell", mpf(9), False))
    print(f"strict bar: within {STRICT:.4f} ppm of the measured ratio, tau within {float(TAU_ERR)} MeV")
    print("reading, n, ratio minus measured (ppm), tau (MeV), passes?, number put in by hand?")
    for name, n, hand in rows:
        p, t, ok = judge(n)
        print(f"  {name:38s} {float(n):9.2f} {p:+12.3f} {t:10.3f}  {ok}  {'tension' if hand else 'none'}")
    # what the tension would have to be for A, B and C to land on the exact count
    nstar = mpf("650.37")
    sA = 1 / (8 * nstar ** 3); sB = 1 / (8 * (nstar / 2) ** 3); sC = pi / (6 * nstar)
    print(f"tension each would need for n = 650.37: A {float(sA):.3e}, B {float(sB):.3e}, C {float(sC):.3e} "
          f"(round 81 used 1e-4, by hand)")
    # F: closure
    found = [n for n in range(1, 1001) if closes(n)]
    print(f"F closure: n from 1 to 1000 whose walk returns to direction zero within 400 meetings: {found}")
    print("  (known: arctan(1/n) is a whole fraction of a turn only for n = 1, from unique factorization of the"
          " Gaussian integers; n = 1 closes after 8 meetings, at 45 degrees each)")
    return rows


def figure(rows):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    import numpy as np
    from figure_save import save_small
    fig, ax = plt.subplots(1, 2, figsize=(11, 4.2))
    a = ax[0]
    sig = np.logspace(-11, -2, 200)
    for lab, f, c in [("A radius", lambda s: (1 / (8 * s)) ** (1 / 3), "tab:blue"),
                      ("B width", lambda s: 2 * (1 / (8 * s)) ** (1 / 3), "tab:orange"),
                      ("C sites", lambda s: np.pi / (6 * s), "tab:green")]:
        a.plot(sig, f(sig), color=c, label=lab)
    a.axhline(650.37, color="tab:red", ls=":", label="count the muon needs")
    a.axvline(1e-4, color="0.3", ls="--", lw=1, label="round 81's tension (set by hand)")
    a.set_xscale("log"); a.set_yscale("log"); a.set_ylim(1, 1e5)
    a.set_xlabel("wall tension (grid units)"); a.set_ylabel("meetings per tick, n")
    a.set_title("Cell-size readings: n slides with the tension"); a.legend(fontsize=8)
    b = ax[1]
    for k, n in enumerate([1, 2, 3]):
        ang = np.array([m * np.arctan(1 / n) for m in range(300)])
        rad = 1 + 0.35 * k
        b.plot(np.cos(np.linspace(0, 2 * np.pi, 200)) * rad, np.sin(np.linspace(0, 2 * np.pi, 200)) * rad, color="0.85", lw=0.6)
        b.scatter(rad * np.cos(ang), rad * np.sin(ang), s=6, label=f"n = {n}: {len(set(np.round(np.cos(ang), 6) + 10 * np.round(np.sin(ang), 6)))} directions in 300 meetings")
    b.set_aspect("equal"); b.set_title("F: only n = 1 comes back to where it started"); b.legend(fontsize=8, loc="lower center", bbox_to_anchor=(0.5, -0.32))
    b.set_xticks([]); b.set_yticks([])
    fig.tight_layout()
    save_small(fig, "figures/step_count.png", dpi=110, bbox_inches="tight")


if __name__ == "__main__":
    figure(main())
