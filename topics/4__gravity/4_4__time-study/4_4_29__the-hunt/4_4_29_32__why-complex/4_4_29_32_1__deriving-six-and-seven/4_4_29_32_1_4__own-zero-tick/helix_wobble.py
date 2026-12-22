"""Round 100: is the jitter the helix? (method fixed before computing; see README)
A wobble phi -> phi + eps sin(theta) averaged over theta in the linear reading (the table's hop, the square roots of
the masses) multiplies the cosine's strength by J0(eps) and leaves the phase alone."""
import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
import numpy as np
from mpmath import mp, mpf, sqrt, cos, pi, besselj, findroot

mp.dps = 30
ME, MMU, MTAU, ETAU = mpf("0.51099895000"), mpf("105.6583755"), mpf("1776.93"), mpf("0.09")


def ratios(c, ph=mpf(2) / 9):
    s = sorted(1 + c * cos(ph + 2 * pi * k / 3) for k in range(3))
    return (s[1] / s[0]) ** 2, (s[2] / s[0]) ** 2


def tilt_wobble(alpha, n=20001):
    """A hand turning evenly, read in a plane tilted by alpha: the read angle's largest departure from the true one."""
    f = np.linspace(0, 2 * np.pi, n)
    read = np.arctan2(np.sin(f) * np.cos(alpha), np.cos(f))
    d = np.angle(np.exp(1j * (read - f)))
    return np.max(np.abs(d))


def main():
    # 1. linear reading: c -> sqrt2 J0(eps); the eps the electron and muon need with the phase exactly two ninths
    r = MMU / ME
    eps = findroot(lambda e: ratios(sqrt(2) * besselj(0, e))[0] - r, mpf("1e-3"))
    tau = ME * ratios(sqrt(2) * besselj(0, eps))[1]
    dQ = (1 + besselj(0, eps) ** 2) / 3 - mpf(2) / 3
    print("1. linear reading (meetings read values): strength x J0(eps), phase unchanged")
    print(f"   eps the electron and muon need: {float(eps):.4e} rad; Q - two thirds = {float(dQ):+.4e}; tau {float(tau):.4f} MeV ({float((tau - MTAU) / ETAU):+.2f} errors)")
    print("   (this is round 98's ratio fix; the amplitude is fitted here, not set by the theory)")
    print("   for comparison, averaging the masses instead adds a term c^2 (1 - J0(2 eps)) cos(2 phi) / 2: not of Koide's form")
    # 2-3. the theory's helix: the turn is read along the helix itself, so no wobble; read in a frame tilted by alpha
    print("2. the theory's helix read along its own axis: wobble 0 (the lift's turn is its coordinate)")
    print("3. read in a frame tilted by alpha (the helix's own pitch angle, for a reader riding the helix):")
    for a in (0.01, 0.03, 0.06, 0.1):
        print(f"   alpha = {a:.2f} rad: largest wobble {tilt_wobble(a):.4e} rad (alpha^2/4 = {a * a / 4:.4e})")
    # the tilt that would give the needed eps: eps ~ alpha^2 / 4 for small alpha
    alpha_need = float(sqrt(4 * eps))
    print(f"   tilt that would give the needed eps: about {alpha_need:.4f} rad ({alpha_need * 180 / np.pi:.2f} degrees);")
    print("   for the lift's helix that is a rise of about tan(alpha) arm per radian, the held level, which the theory doesn't set in grid units")
    return float(eps), alpha_need


def figure(eps, alpha_need):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from figure_save import save_small
    fig, ax = plt.subplots(1, 2, figsize=(11, 4))
    f = np.linspace(0, 2 * np.pi, 400)
    for a, c in ((0.0, "0.5"), (0.3, "tab:blue"), (0.6, "tab:orange")):
        read = np.arctan2(np.sin(f) * np.cos(a), np.cos(f))
        ax[0].plot(f, np.angle(np.exp(1j * (read - f))), color=c, label=f"frame tilted {a:g} rad")
    ax[0].set_xlabel("true turn of the hand (rad)"); ax[0].set_ylabel("read turn minus true turn (rad)")
    ax[0].set_title("A helix read off its axis wobbles twice a turn"); ax[0].legend(fontsize=8)
    e = np.logspace(-5, -1, 100)
    from scipy.special import j0
    ax[1].loglog(e, (1 - j0(e) ** 2) / 3, color="tab:blue", label="drop in Koide's ratio from a wobble")
    ax[1].axhline(1.42e-7, color="tab:red", ls=":", label="drop the electron and muon need")
    ax[1].axvline(eps, color="0.4", ls="--", lw=0.8)
    ax[1].set_xlabel("wobble amplitude (rad)"); ax[1].set_ylabel("two thirds minus Koide's ratio")
    ax[1].set_title("A wobble of about a thousandth of a radian would do it"); ax[1].legend(fontsize=8)
    fig.tight_layout()
    save_small(fig, "figures/helix_wobble.png", dpi=110, bbox_inches="tight")


if __name__ == "__main__":
    figure(*main())
