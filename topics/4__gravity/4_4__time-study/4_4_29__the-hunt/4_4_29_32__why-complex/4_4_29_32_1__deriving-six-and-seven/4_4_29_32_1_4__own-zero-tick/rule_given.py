"""Round 98: what the measured lepton masses allow under Koide's form (method fixed before computing; see README)."""
import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from mpmath import mp, mpf, sqrt, cos, sin, atan2, pi, findroot

mp.dps = 40
ME, MMU, MTAU = mpf("0.51099895000"), mpf("105.6583755"), mpf("1776.93")
EMU, ETAU = mpf("0.0000023"), mpf("0.09")


def fit(me, mmu, mtau):
    """sqrt(m_n) = M (1 + c cos(delta + 2 pi n / 3)); n chosen so the electron is lightest. Returns Q, delta, c."""
    s = [sqrt(me), sqrt(mmu), sqrt(mtau)]
    M = sum(s) / 3
    # Fourier component over the three slots; slot order tau (n=0), electron (n=1)? choose to match the page's convention:
    best = None
    import itertools
    for perm in itertools.permutations(range(3)):
        a = [s[perm[k]] / M - 1 for k in range(3)]
        X = sum(a[k] * cos(2 * pi * k / 3) for k in range(3)) * 2 / 3
        Y = -sum(a[k] * sin(2 * pi * k / 3) for k in range(3)) * 2 / 3
        c = sqrt(X**2 + Y**2); d = atan2(Y, X)
        d = d % (2 * pi / 3)
        if best is None or abs(d - mpf(2) / 9) < abs(best[1] - mpf(2) / 9):
            best = ((1 + c**2 / 2) / 3, d, c)
    return best


def main():
    Q, d, c = fit(ME, MMU, MTAU)
    dQ = (fit(ME, MMU, MTAU + ETAU)[0] - fit(ME, MMU, MTAU - ETAU)[0]) / 2
    dd = (fit(ME, MMU, MTAU + ETAU)[1] - fit(ME, MMU, MTAU - ETAU)[1]) / 2
    print("1. All three masses, Q and the phase free:")
    print(f"   Q = {float(Q):.9f} +- {float(abs(dQ)):.9f};  Q - two thirds = {float(Q - mpf(2)/3):+.3e} = {float((Q - mpf(2)/3) / abs(dQ)):+.2f} errors")
    print(f"   phase = {float(d):.9f} +- {float(abs(dd)):.9f};  phase - two ninths = {float(d - mpf(2)/9):+.3e} = {float((d - mpf(2)/9) / abs(dd)):+.2f} errors")
    # Q exact: phase from electron and muon alone
    r = MMU / ME
    def ratio(ph):
        s = sorted(1 + sqrt(2) * cos(ph + 2 * pi * k / 3) for k in range(3))
        return (s[1] / s[0]) ** 2, (s[2] / s[0]) ** 2
    ph = findroot(lambda x: ratio(x)[0] - r, mpf(2) / 9)
    rerr = r * sqrt((EMU / MMU) ** 2)       # electron error negligible
    ph_hi = findroot(lambda x: ratio(x)[0] - (r + rerr), mpf(2) / 9)
    dph = abs(ph_hi - ph)
    tau = ME * ratio(ph)[1]
    print("2. Q exactly two thirds, electron and muon alone:")
    print(f"   phase = {float(ph):.12f} +- {float(dph):.2e};  phase - two ninths = {float(ph - mpf(2)/9):+.4e}"
          f" = {float((ph - mpf(2)/9) / dph):+.0f} errors (relative {float((ph - mpf(2)/9) / (mpf(2)/9)):+.3e})")
    print(f"   tau predicted {float(tau):.4f} MeV, measured {float(MTAU)} +- {float(ETAU)}: {float((tau - MTAU) / ETAU):+.2f} errors")
    # phase two ninths exact: Q from electron and muon alone
    def ratioQ(cc):
        s = sorted(1 + cc * cos(mpf(2) / 9 + 2 * pi * k / 3) for k in range(3))
        return (s[1] / s[0]) ** 2, (s[2] / s[0]) ** 2
    cc = findroot(lambda x: ratioQ(x)[0] - r, sqrt(2))
    Qe = (1 + cc**2 / 2) / 3
    print("3. Phase exactly two ninths, electron and muon alone:")
    print(f"   Q - two thirds = {float(Qe - mpf(2)/3):+.4e}; tau predicted {float(ME * ratioQ(cc)[1]):.4f} MeV")
    s0 = sorted(1 + sqrt(2) * cos(mpf(2) / 9 + 2 * pi * k / 3) for k in range(3))
    print("4. The exact rule (two thirds and two ninths), scale from one lepton:")
    print(f"   tau scaled to the electron {float(ME * (s0[2] / s0[0])**2):.4f} MeV; scaled to the muon {float(MMU * (s0[2] / s0[1])**2):.4f} MeV")
    print("   the two differ by the muon's gap; a joint test of all three masses rules the exact rule out by the 452 errors of step 2,")
    print("   since the tau's error runs along the electron-muon line and the exact rule sits off it")
    return dict(Q=Q, d=d, dQ=abs(dQ), dd=abs(dd), ph=ph, Qe=Qe)


def figure(v):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from figure_save import save_small
    fig, ax = plt.subplots(figsize=(6.8, 4.6))
    x0, y0 = float(mpf(2) / 3), float(mpf(2) / 9)
    sc = 1e6
    pts = [fit(ME, MMU, MTAU + k * ETAU) for k in (-2, -1, 0, 1, 2)]
    xs = [(float(q) - x0) * sc for q, _, _ in pts]; ys = [(float(d) - y0) * sc for _, d, _ in pts]
    ax.plot(xs, ys, "-", color="tab:blue", lw=1, label="all three masses, tau moved by up to two errors")
    ax.plot(xs[2], ys[2], "o", color="tab:blue")
    ex = [(float(v["Qe"]) - x0) * sc, 0.0]; ey = [0.0, (float(v["ph"]) - y0) * sc]
    slope = (ey[1] - ey[0]) / (ex[1] - ex[0])
    gx = [-8, 3]
    ax.plot(gx, [ey[0] + slope * (g - ex[0]) for g in gx], ":", color="tab:green", lw=1,
            label="every pair the electron and muon allow")
    ax.plot(0, 0, "*", ms=14, color="tab:red", label="the rule: two thirds, two ninths")
    ax.plot(0, (float(v["ph"]) - y0) * sc, "s", color="tab:green", label="two thirds exact: electron and muon")
    ax.plot((float(v["Qe"]) - x0) * sc, 0, "D", color="tab:purple", label="two ninths exact: electron and muon")
    ax.axhline(0, color="0.8", lw=0.8); ax.axvline(0, color="0.8", lw=0.8)
    ax.set_xlim(-8, 3); ax.set_xlabel("Koide's ratio minus two thirds (millionths)")
    ax.set_ylabel("phase minus two ninths (millionths of a radian)")
    ax.set_title("The tau slides along the electron-muon line; the exact rule sits off it")
    ins = ax.inset_axes([0.62, 0.62, 0.35, 0.33])
    ins.plot(gx, [ey[0] + slope * (g - ex[0]) for g in gx], ":", color="tab:green")
    ins.plot(0, 0, "*", ms=12, color="tab:red"); ins.plot(0, ey[1], "s", color="tab:green"); ins.plot(ex[0], 0, "D", color="tab:purple")
    ins.set_xlim(-0.3, 0.1); ins.set_ylim(-0.3, 0.1); ins.tick_params(labelsize=6); ins.set_title("close up", fontsize=7)
    ax.legend(fontsize=8, loc="lower left")
    fig.tight_layout()
    save_small(fig, "figures/rule_given.png", dpi=110, bbox_inches="tight")


if __name__ == "__main__":
    figure(main())
