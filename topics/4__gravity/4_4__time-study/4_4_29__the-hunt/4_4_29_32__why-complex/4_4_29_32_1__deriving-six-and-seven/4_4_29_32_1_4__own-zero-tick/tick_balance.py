"""Round 99: one radian per tick from a balance of moving and staying (method fixed before computing; see README).
Length slack eps: walk = (1 - eps) arm. Koide's amplitude c = sqrt2 (1 - eps), phase = (2/9)(1 - eps).
Equipartition reading: (1 - eps)^2 = moving energy / staying energy in a link's ground state, H = p^2/4 + 2s(1 - cos phi)."""
import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
import numpy as np
from mpmath import mp, mpf, sqrt, cos, pi, findroot

mp.dps = 30
ME, MMU, MTAU = mpf("0.51099895000"), mpf("105.6583755"), mpf("1776.93")
EMU, ETAU = mpf("0.0000023"), mpf("0.09")


def ground(s, nmax=80):
    n = np.arange(-nmax, nmax + 1)
    H = np.diag(n**2 / 4.0 + 2 * s) + np.diag(-s * np.ones(2 * nmax), 1) + np.diag(-s * np.ones(2 * nmax), -1)
    w, v = np.linalg.eigh(H)
    g = v[:, 0]
    kin = float(np.sum(g**2 * n**2 / 4.0))
    pot = float(w[0] - kin)
    return kin, pot


def masses(eps):
    c = sqrt(2) * (1 - eps); ph = mpf(2) / 9 * (1 - eps)
    s = sorted(1 + c * cos(ph + 2 * pi * k / 3) for k in range(3))
    return (s[1] / s[0]) ** 2, (s[2] / s[0]) ** 2


def joint(eps):
    rm, rt = masses(eps)
    zm = (ME * rm - MMU) / EMU; zt = (ME * rt - MTAU) / ETAU
    return float(zm), float(zt), float(ME * rt)


def main():
    s = 1.0
    kin, pot = ground(s)
    ratio = kin / pot
    eps = 1 - np.sqrt(ratio)
    print(f"link ground state at strength {s}: moving {kin:.6f}, staying {pot:.6f}, ratio {ratio:.6f}")
    print(f"   length slack eps = 1 - sqrt(ratio) = {eps:.6f} (moving falls short of staying: {ratio < 1})")
    zm, zt, tau = joint(mpf(eps))
    print(f"   joint test: muon off by {zm:+.3e} errors, tau off by {zt:+.3e} errors (tau {tau:.2f} MeV); passes: False")
    e0 = joint(mpf(0))
    print(f"exact principle (eps = 0): muon off by {e0[0]:+.1f} errors, tau {e0[2]:.3f} MeV ({e0[1]:+.2f} errors)")
    ef = findroot(lambda e: masses(e)[0] - MMU / ME, mpf("1e-7"))
    zf = joint(ef)
    print(f"eps left free, fitted to the electron and muon: eps = {float(ef):.4e}; tau {zf[2]:.4f} MeV ({zf[1]:+.2f} errors)")
    print(f"   the link's own eps is {eps / float(ef):.2e} times the eps the muon needs")
    return eps, float(ef)


def figure(eps_link, eps_need):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from figure_save import save_small
    ss = np.logspace(-1, 3.5, 40)
    ee = [1 - np.sqrt(ground(x, nmax=120)[0] / ground(x, nmax=120)[1]) for x in ss]
    fig, ax = plt.subplots(figsize=(6.8, 4.2))
    ax.loglog(ss, ee, color="tab:blue", label="how far moving falls short of staying, link ground state")
    ax.axhline(eps_need, color="tab:red", ls=":", label="the shortfall the muon would need")
    ax.plot(1.0, eps_link, "o", color="tab:blue")
    ax.annotate("the pull's own strength, one", (1.0, eps_link), xytext=(1.6, eps_link * 1.6), fontsize=8)
    ax.set_xlabel("pull strength"); ax.set_ylabel("length slack (fraction)")
    ax.set_title("Balance of moving and staying: right sign, far too large")
    ax.legend(fontsize=8, loc="lower left"); ax.set_ylim(1e-8, 1)
    fig.tight_layout()
    save_small(fig, "figures/tick_balance.png", dpi=110, bbox_inches="tight")


if __name__ == "__main__":
    figure(*main())
