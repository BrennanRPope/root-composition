"""Round 93: can the theory make a small number by itself? Instances fixed before computing (see README)."""
import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from mpmath import mp, mpf, pi, exp, acos, log10
from finite_tick import ratio_ppm, MEAS, ERR, TAU, TAU_ERR, COUNTS

mp.dps = 30
STRICT = float(ERR / MEAS * 10**6)
N_LO, N_HI = mpf("649.64"), mpf("651.11")     # round 90's strict window for the step count


def readings(s):
    R = (1 / (8 * s)) ** (mpf(1) / 3)
    return {"radius": R, "width": 2 * R, "sites": pi / (6 * s)}


def sigma_window(name):
    """The tensions whose reading lands in the strict window."""
    if name == "radius":
        f = lambda n: 1 / (8 * n**3)
    elif name == "width":
        f = lambda n: 1 / (n**3)
    else:
        f = lambda n: pi / (6 * n)
    a, b = sorted([f(N_LO), f(N_HI)])
    return a, b


def candidates():
    c = {}
    for m in (1, 2, 3, 4):
        c.setdefault(round(float(exp(-2 * pi * m)), 15), (f"M1 e^(-2pi*{m})", exp(-2 * pi * m)))
    for k in (1, 2, 3):
        for x in COUNTS:
            v = mpf(1) / x**k
            c.setdefault(round(float(v), 15), (f"M2 1/{x}^{k}", v))
    delta = (2 * pi - 5 * acos(mpf(1) / 3)) / (2 * pi)
    for k in (1, 2, 3, 4):
        c.setdefault(round(float(delta**k), 15), (f"M3 (gap/turn)^{k}", delta**k))
    return list(c.values()), delta


def main():
    cands, delta = candidates()
    print(f"tetrahedral gap: {float(delta * 2 * pi):.5f} rad, {float(delta):.5f} of a turn")
    print(f"{len(cands)} distinct candidate tensions")
    hits, rows = [], []
    for name, s in cands:
        best = None
        for k, n in readings(s).items():
            p, t = ratio_ppm(n)
            ok = abs(float(p)) <= STRICT and abs(float(t - TAU)) <= float(TAU_ERR)
            rows.append((name, k, float(s), float(n), float(p)))
            if ok:
                hits.append((name, k, float(n)))
            if best is None or abs(float(p)) < abs(best[2]):
                best = (k, float(n), float(p))
        print(f"  {name:20s} sigma {float(s):.3e}  closest: {best[0]:6s} n = {best[1]:11.2f}, ratio {best[2]:+.4f} ppm")
    logs = [float(log10(s)) for _, s in cands]
    span = max(logs) - min(logs)
    expect = 0
    for k in ("radius", "width", "sites"):
        a, b = sigma_window(k)
        w = float(log10(b) - log10(a))
        expect += len(cands) * w / span
        print(f"strict window for {k}: tension {float(a):.6e} to {float(b):.6e} (width {w:.5f} in log10)")
    print(f"candidates spread over {span:.2f} decades; hits expected by chance: {expect:.3f}")
    near = sorted(rows, key=lambda r: abs(r[4]))[:6]
    print("nearest six (instance, reading, tension, n, ppm):")
    for r in near:
        print(f"  {r[0]:20s} {r[1]:6s} {r[2]:.4e} {r[3]:10.2f} {r[4]:+.4f}")
    print("strict hits:", hits or "none")
    return cands


def figure(cands):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from figure_save import save_small
    fig, ax = plt.subplots(figsize=(9, 3.6))
    cols = {"M1": "tab:purple", "M2": "tab:blue", "M3": "tab:green"}
    ys = {"M1": 3, "M2": 2, "M3": 1}
    for name, s in cands:
        m = name[:2]
        ax.scatter(float(s), ys[m], color=cols[m], s=18, zorder=3)
    for k, c in (("radius", "0.2"), ("width", "0.45"), ("sites", "tab:red")):
        a, b = sigma_window(k)
        ax.axvline(float(a), color=c, lw=1.2, label=f"tension the muon needs, steps read as {k}")
    ax.axvspan(0.5, 4, color="0.85", label="round 92: one cell's tension")
    ax.set_xscale("log"); ax.set_yticks([1, 2, 3])
    ax.set_yticklabels(["tetrahedral gap,\npowers", "1 / count^k", "tunnelling,\ne^(-2 pi m)"])
    ax.set_ylim(0.4, 3.6); ax.set_xlabel("candidate wall tension (grid units)")
    ax.set_title("Small numbers the theory can make, against the three tensions the muon would need")
    ax.legend(fontsize=7, loc="lower left", bbox_to_anchor=(0, -0.62), ncol=2)
    fig.tight_layout()
    save_small(fig, "figures/small_number.png", dpi=110, bbox_inches="tight")


if __name__ == "__main__":
    figure(main())
