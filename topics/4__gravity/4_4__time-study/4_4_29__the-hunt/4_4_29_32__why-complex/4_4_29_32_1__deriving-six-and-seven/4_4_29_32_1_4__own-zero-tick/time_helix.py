"""Round 101: a small helix for time itself (method fixed before computing; see README)."""
import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
import numpy as np
from mpmath import mp, mpf, sqrt, cos, pi, acos

mp.dps = 30
ME, MMU, MTAU = mpf("0.51099895000"), mpf("105.6583755"), mpf("1776.93")
EMU, ETAU = mpf("0.0000023"), mpf("0.09")
F = np.linspace(0, 2 * np.pi, 200001)[:-1]


def wobble(alpha, offset=0.0):
    f = F + offset
    read = np.arctan2(np.sin(f) * np.cos(alpha), np.cos(f))
    return np.angle(np.exp(1j * (read - f)))


def shrink(alpha, offset=0.0):
    return float(np.mean(np.cos(wobble(alpha, offset))))


def joint(sh):
    c = sqrt(2) * mpf(sh)
    s = sorted(1 + c * cos(mpf(2) / 9 + 2 * pi * k / 3) for k in range(3))
    rm, rt = (s[1] / s[0]) ** 2, (s[2] / s[0]) ** 2
    ppm = (rm / (MMU / ME) - 1) * 10**6
    return float(ppm), float((ME * rm - MMU) / EMU), float(ME * rt), float((ME * rt - MTAU) / ETAU)


def main():
    print("1. own-helix reading: pitch 0.061 per grid step of each lepton's reduced Compton length")
    lam = {"electron": 3.8615926744e-13, "muon": 1.867594306e-15, "tau": 1.1106e-16}   # metres, hbar/(m c)
    limits = {"electron": 2.8e-19, "muon": 2.4e-19, "tau": 4.0e-19}                    # LEP form-factor limits, 95% CL
    for k in lam:
        step = 0.0608 * lam[k]
        print(f"   {k:8s}: grid step {step:.2e} m, size limit {limits[k]:.1e} m, ratio {step / limits[k]:.1e}")
    print("   three different grid steps, and each far above the measured size limits")
    print("2. shared pitch, own starting points: the shrink over a whole turn doesn't depend on the start")
    for off in (0.0, 0.7, 2.1, 4.0):
        print(f"   offset {off:.1f} rad: shrink at a 3.5 degree tilt = {shrink(0.0608, off):.12f}")
    print("   a pair of cells read together at different points of the turn:")
    for d in (0.0, 0.5, 1.0, np.pi / 2):
        pair = float(np.mean(np.cos(wobble(0.0608, 0.0) - wobble(0.0608, d))))
        print(f"   offset {d:.2f} rad between them: pair shrink {pair:.12f}")
    cands = [("A light's speed one", 45.0), ("B the cone", 45.0), ("C the slots", 15.0),
             ("D the tetrahedral gap", float(np.degrees(2 * np.pi - 5 * np.arccos(1 / 3)))),
             ("E slots minus the phase", 15.0 - float(np.degrees(2 / 9)))]
    strict = float(EMU / MMU * 1e6)
    print(f"3. candidates (strict bar: muon ratio within {strict:.4f} ppm and tau within {float(ETAU)} MeV)")
    out = []
    for name, deg in cands:
        sh = shrink(np.radians(deg))
        ppm, zm, tau, zt = joint(sh)
        ok = abs(ppm) <= strict and abs(zt) <= 1
        out.append((name, deg, sh, ppm, tau))
        print(f"   {name:24s} {deg:7.3f} deg: shrink {sh:.8f}, muon ratio {ppm:+12.3f} ppm ({zm:+.2e} errors), tau {tau:9.3f} MeV ({zt:+.1f}), passes {ok}")
    print("   F, the grain, needs a count n the theory doesn't set: not scored")
    print("   tilt the electron and muon need: 3.48 degrees (round 100)")
    return out


def figure(out):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from figure_save import save_small
    fig, ax = plt.subplots(figsize=(7, 4))
    degs = np.logspace(-0.5, 1.8, 200)
    ax.loglog(degs, [1 - shrink(np.radians(d)) for d in degs], color="tab:blue", label="shrink of the cosine, time's helix tilted")
    ax.axhline(1 - float(mp.besselj(0, mpf("9.2345e-4"))), color="tab:red", ls=":", label="shrink the electron and muon need")
    for name, deg, sh, ppm, tau in out:
        ax.plot(deg, 1 - sh, "o", color="tab:orange")
        ax.annotate(name.split()[0], (deg, 1 - sh), xytext=(4, -10), textcoords="offset points", fontsize=8)
    ax.set_xlabel("pitch of time's helix (degrees)"); ax.set_ylabel("one minus the shrink")
    ax.set_title("The theory's angles miss on both sides; none sits on the line")
    ax.legend(fontsize=8, loc="upper left")
    fig.tight_layout()
    save_small(fig, "figures/time_helix.png", dpi=110, bbox_inches="tight")


if __name__ == "__main__":
    figure(main())
