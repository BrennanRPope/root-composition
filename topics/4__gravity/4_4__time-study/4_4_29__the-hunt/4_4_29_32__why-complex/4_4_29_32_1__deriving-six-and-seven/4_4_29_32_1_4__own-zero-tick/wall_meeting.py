"""Round 95: walls as passing meetings. No muon number is used: this draws the slip band of round 94 at the pull's own
strength and marks the two wall energies the reading leaves open (blocked slips, 2*Delta = W/2; a held half twist,
E(1/2) - E(0) = W)."""
import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
import numpy as np
from wall_undo import band


def main(s=1.0):
    qs = np.linspace(0, 1, 41)
    E = np.array([band(s, q)[0] for q in qs])
    W = E.max() - E.min()
    print(f"strength {s}: lowest band from {E.min():.10f} to {E.max():.10f}, width W = {W:.4e}")
    print(f"  shape check: E(q) - E(0) against (W/2)(1 - cos 2 pi q), largest gap {np.max(np.abs((E - E[0]) - W / 2 * (1 - np.cos(2 * np.pi * qs)))):.2e}")
    print(f"  blocked slips cost W/2 = {W / 2:.4e}; a held half twist costs W = {W:.4e}: two readings, a factor of two apart")
    return qs, E, W


def figure(qs, E, W):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from figure_save import save_small
    fig, ax = plt.subplots(figsize=(6.5, 4))
    ax.plot(qs, (E - E[0]) / W, color="tab:blue", label="energy of a link holding twist q (strength one)")
    ax.axhline(0.5, color="tab:orange", ls="--", label="blocked slips: W/2")
    ax.axhline(1.0, color="tab:red", ls="--", label="held half twist: W")
    ax.set_xlabel("twist held across the link (turns)"); ax.set_ylabel("energy, in units of the band width W")
    ax.set_title("Walls as passing meetings: two wall energies remain")
    ax.legend(fontsize=8, loc="lower center")
    fig.tight_layout()
    save_small(fig, "figures/wall_meeting.png", dpi=110, bbox_inches="tight")


if __name__ == "__main__":
    figure(*main())
