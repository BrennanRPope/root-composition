"""Round 97: how wide is a whole-turn wall? No muon number is used.
A whole turn spread evenly over w links costs w * 2s(1 - cos(2 pi / w)) in the pull alone (axiom 3c on the circle);
with a pull of each clock toward a shared zero, h(1 - cos theta) per cell (what axiom 2 gives up), a width sqrt(s/h) appears."""
import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
import numpy as np

S = 1.0


def pull_energy(w, s=S):
    return w * 2 * s * (1 - np.cos(2 * np.pi / w))


def pinned_energy(w, h, s=S, cells=400):
    """A whole turn as a straight ramp over w links on a chain of fixed length, with the shared-zero pull h."""
    x = np.arange(cells) - cells / 2
    th = np.clip((x + w / 2) / w, 0, 1) * 2 * np.pi
    d = np.diff(th)
    return np.sum(2 * s * (1 - np.cos(d))) + np.sum(h * (1 - np.cos(th)))


def main():
    print("pull alone (no shared zero), whole turn spread over w links:")
    for w in (2, 3, 4, 6, 10, 20, 50, 100, 1000):
        print(f"   w = {w:5d}: energy {pull_energy(w):9.4f}   (large-w form 4 pi^2 s / w = {4 * np.pi**2 * S / w:9.4f})")
    print("   w = 1 is not a wall: the combined pick reads a whole turn on one link as none; a link holds at most half a turn")
    print("   so the narrowest whole-turn wall is two links, each at half a turn (round 96's wall counted once per link)")
    print("   with no shared zero the energy keeps falling as w grows: the turn spreads as far as the loop allows")
    print("with a shared zero of strength h, the cheapest ramp width (straight-ramp estimate) against sqrt(s/h):")
    for h in (1.0, 1e-1, 1e-2, 1e-3):
        ws = np.arange(2, 300)
        e = [pinned_energy(w, h) for w in ws]
        wb = ws[int(np.argmin(e))]
        print(f"   h = {h:7.0e}: best width {wb:4d} links, sqrt(s/h) = {np.sqrt(S / h):7.2f}, ratio {wb / np.sqrt(S / h):.2f} (2 pi = 6.28)")
    return None


def figure():
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from figure_save import save_small
    fig, ax = plt.subplots(1, 2, figsize=(11, 4))
    w = np.arange(2, 201)
    ax[0].plot(w, pull_energy(w), color="tab:blue", label="pull alone (the axioms)")
    ax[0].plot(w, 4 * np.pi**2 * S / w, color="0.6", ls=":", label="falls as one over the width")
    ax[0].set_xscale("log"); ax[0].set_yscale("log")
    ax[0].set_xlabel("width of the whole-turn wall (links)"); ax[0].set_ylabel("energy of the turn")
    ax[0].set_title("With only the pull, a turn spreads without limit"); ax[0].legend(fontsize=8)
    for h, c in ((1e-1, "tab:orange"), (1e-2, "tab:green"), (1e-3, "tab:red")):
        ws = np.arange(2, 300)
        ax[1].plot(ws, [pinned_energy(x, h) for x in ws], color=c, label=f"with a shared zero, h = {h:g}")
        ax[1].axvline(2 * np.pi * np.sqrt(S / h), color=c, ls=":", lw=0.8)
    ax[1].set_xscale("log"); ax[1].set_xlabel("width (links)"); ax[1].set_ylabel("energy")
    ax[1].set_title("A shared zero gives the wall a width, 2 pi times the root of s over h"); ax[1].legend(fontsize=8)
    fig.tight_layout()
    save_small(fig, "figures/wall_width.png", dpi=110, bbox_inches="tight")


if __name__ == "__main__":
    main()
    figure()
