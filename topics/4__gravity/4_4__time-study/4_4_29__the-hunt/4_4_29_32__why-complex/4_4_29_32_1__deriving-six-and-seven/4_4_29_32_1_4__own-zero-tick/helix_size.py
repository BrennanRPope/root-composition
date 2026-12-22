"""Round 102: what could set the size of time's helix? (method fixed before computing; see README)."""
import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
import numpy as np
from fractions import Fraction
from mpmath import mp, mpf, sqrt, cos, pi

mp.dps = 30
ME, MMU, MTAU = mpf("0.51099895000"), mpf("105.6583755"), mpf("1776.93")
EMU, ETAU = mpf("0.0000023"), mpf("0.09")
STRICT = float(EMU / MMU * 1e6)
F = np.linspace(0, 2 * np.pi, 400001)[:-1]


def shrink(alpha):
    """Round 101's exact shrink: the hand read in a frame tilted by the pitch, cosine averaged over a turn."""
    read = np.arctan2(np.sin(F) * np.cos(alpha), np.cos(F))
    return float(np.mean(np.cos(np.angle(np.exp(1j * (read - F))))))


def joint(sh, delta=mpf(2) / 9):
    c = sqrt(2) * mpf(sh)
    s = sorted(1 + c * cos(delta + 2 * pi * k / 3) for k in range(3))
    rm, rt = (s[1] / s[0]) ** 2, (s[2] / s[0]) ** 2
    ppm = (rm / (MMU / ME) - 1) * 10**6
    return float(ppm), float(ME * rt), float((ME * rt - MTAU) / ETAU)


def score(name, deg, counted=True):
    ppm, tau, zt = joint(shrink(np.radians(deg)))
    ok = abs(ppm) <= STRICT and abs(zt) <= 1
    tag = "" if counted else "  [after-look, not counted]"
    print(f"   {name:44s} {deg:8.3f} deg: muon ratio {ppm:+13.3f} ppm ({ppm / STRICT:+.1e} errors), tau {tau:9.3f} MeV, passes {ok}{tag}")
    return (name, deg, ppm, counted)


def needed():
    lo, hi = 0.03, 0.1
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if joint(shrink(mid))[0] > 0 else (lo, mid)
    a = (lo + hi) / 2
    # window: |ppm| <= strict
    def edge(sign):
        l, h = a, a + sign * 0.01
        for _ in range(60):
            m = (l + h) / 2
            if abs(joint(shrink(m))[0]) <= STRICT: l = m
            else: h = m
        return l
    return a, edge(-1), edge(+1)


def main():
    out = []
    a, a_lo, a_hi = needed()
    globals()['a'] = a
    print(f"0. pitch the electron and muon need (fixed by round 101, used only in step 4): {np.degrees(a):.4f} deg "
          f"= {a:.6f} rad, window {np.degrees(a_lo):.4f} to {np.degrees(a_hi):.4f} deg; arm in ticks 1/tan = {1 / np.tan(a):.3f}")
    print("   joint test at the needed pitch:", joint(shrink(a)))

    print("\n1. A BALANCE")
    print("   B1 axiom 8's principle, arc per tick = rise per tick: tan(alpha) = 1, alpha = 45 deg (round 101's A)")
    print("   B2 kept quantity per tick, arc^2 + rise^2 = R^2 + 1 (rise one tick per radian):")
    R = np.linspace(0, 40, 4001); kq = R**2 + 1
    print(f"      derivative 2R vanishes only at R = 0; least value {kq.min():.1f} at R = {R[kq.argmin()]:.1f} (no turn at all)")
    print("      axiom 3c's floor keeps the update's kept quantity from running away for any strength up to its bound;")
    print("      it is kept, not stationary at one value, so it bounds the turn per tick (at most a half turn) and picks none")
    print("   B3 a cell's own balance (round 81), balanced radii from round 92's four tension routes (wall_tension_output.txt):")
    for name, sig, Rc in (("mirror cell", 1.5708, 0.430), ("sixth-turn cell", 1.0472, 0.492), ("one link", 0.5, 0.630), ("wall's own level", 3.9374, 0.399)):
        print(f"      {name:18s} sigma {sig:.4f}: radius {Rc:.3f}, pitch {np.degrees(np.arctan(1 / Rc)):.1f} deg")
    print("   in general, A R^p against B R^-q balances at R = (qB/(pA))^(1/(p+q)); ratio B/A each pair needs for R = 1/tan(needed):")
    Rn = 1 / np.tan(a)
    for p, q in ((2, 1), (2, 2), (3, 1), (3, 2), (2, 3)):
        print(f"      p={p} q={q}: B/A = {p * Rn**(p + q) / q:.3e}")
    print("   the theory's ratios are of order one (round 92), so a balance gives an order-one pitch")
    out += [("B1", 45.0, "balance"), ("B3", float(np.degrees(np.arctan(1 / (1 / (8 * 0.5)) ** (1 / 3)))), "balance")]

    print("\n2. A FIT")
    best = min(((abs(k - round(k / (2 * np.pi)) * 2 * np.pi), k) for k in range(1, 100001)))
    print(f"   F1 one radian per tick never closes (pi irrational); closest return in 100000 ticks misses by {best[0]:.2e} rad at {best[1]} ticks")
    print(f"   F2 rise per whole turn = 2 pi ticks = {2 * np.pi:.6f}, never a whole number of ticks")
    tlo, thi = np.tan(a_lo), np.tan(a_hi)
    q = 1
    while True:
        p = int(np.ceil(tlo * q))
        if p / q <= thi: break
        q += 1
    print(f"   F3 a helix along a grid direction has tan = p/q; the axioms pick no p, q; the simplest, 1/1, is 45 deg")
    print(f"      window for tan: {tlo:.6f} to {thi:.6f}; smallest fraction inside it: {p}/{q}")
    for qq in (16, 17):
        score(f"F3 bound check tan = 1/{qq} (whole arm)", float(np.degrees(np.arctan(1 / qq))))

    print("\n3. A LEFTOVER")
    out.append(("L1", score("L1 tetrahedral gap round an edge (round 101 D)", float(np.degrees(2 * np.pi - 5 * np.arccos(1 / 3)))) [1], "leftover"))
    out.append(("L2", score("L2 slots minus the phase (round 101 E)", 15.0 - float(np.degrees(2 / 9)))[1], "leftover"))
    lhs = lambda n: 1 - n * np.arctan(1 / n)
    lo, hi = 1.0, 50.0
    for _ in range(80):
        m = (lo + hi) / 2
        lo, hi = (m, hi) if lhs(m) > a else (lo, m)
    print(f"   L3 finite tick leftover 1 - n arctan(1/n) = needed pitch at n = {lo:.4f} (not whole)")
    for n in (1, 2, 3, 4):
        r = score(f"L3 n = {n}", float(np.degrees(lhs(n))))
        out.append((f"L3 n={n}", r[1], "leftover"))
    out.append(("L4", score("L4 sixth of a turn minus one radian", 60 - float(np.degrees(1)), counted=False)[1], "after"))
    out.append(("L5", score("L5 icosahedral shell gap, arctan 2 - 60 deg", float(np.degrees(np.arctan(2))) - 60, counted=False)[1], "after"))

    print("\n6. THE HUNCHES")
    Rh, b = 2.0, 0.7
    kap, tau = Rh / (Rh**2 + b**2), b / (Rh**2 + b**2)
    print(f"   H1 helix arm {Rh}, rise {b} per radian: curvature {kap:.4f}, torsion {tau:.4f}, torsion/curvature {tau / kap:.4f} = tan(pitch) {b / Rh:.4f}")
    print("      light speed one fixes arc^2 + rise^2 per tick; the split (torsion against curvature) is the pitch itself;")
    print("      the theory's only statement on the split is axiom 8's moving as much as staying: torsion = curvature, 45 deg")
    print("      if the arm is a length in space: one radian per tick moves the tip R steps per tick, and light's speed one")
    print("      needs R <= 1, so tan(pitch) = 1/R >= 1: a helix traced in space is never flatter than 45 deg")
    print(f"      the needed arm, {1 / np.tan(a):.2f} steps, would move the tip at {np.sqrt(1 / np.tan(a)**2):.2f} times light's speed: it can't be in space")
    print("   H2 triple helix read along one line at one height: x_k = O + R cos(theta + 2 pi k/3)")
    O, Rr, th = 1.0, np.sqrt(2), 2 / 9
    xs = [O + Rr * np.cos(th + 2 * np.pi * k / 3) for k in range(3)]
    ks = [1 + np.sqrt(2) * np.cos(2 / 9 + 2 * np.pi * k / 3) for k in range(3)]
    print(f"      with R/O = sqrt 2 and theta = two ninths: {np.round(xs, 6)}  = the rule's square roots {np.round(ks, 6)}")
    print("      so the rule is a triple helix with the cone's arm (round 53) read at height two ninths: a restatement")
    print("      rigid triangle: strands with different pitches drift apart in height by (b1 - b2) per radian:")
    for d in (0.0, 0.001):
        drift = [d * t for t in (0, 10, 100)]
        print(f"         pitch difference {d}: height drift after 0, 10, 100 radians {drift}")
    print("      a triangle that keeps its shape (C66) needs one pitch for all three strands: one shared shrink follows")
    print("      if the reading height moved with time, one radian per tick, the masses would cycle each tick:")
    for t in (0, 1, 2):
        s = sorted((1 + np.sqrt(2) * np.cos(2 / 9 + t + 2 * np.pi * k / 3)) ** 2 for k in range(3))
        print(f"         tick {t}: mass ratios to the lightest {s[1] / s[0]:.2f}, {s[2] / s[0]:.2f}")
    print("      so the reader must ride with the strands: two ninths is a fixed offset between reader and strand")
    print("   H3 strands one step thick, one tick of rise per radian: neighbours along the axis 2 pi / N apart,")
    for N in (2, 3):
        ang = float(np.degrees(np.arccos(N / (2 * np.pi))))
        out.append((f"H3 N={N}", score(f"H3 touching, {N} strands", ang)[1], "hunch"))
    print("   H4 rope and packing angles (known), strands as thick as the arm:")
    for name, deg in (("H4 single tight", 21.8), ("H4 single close-packed", 18.1), ("H4 double close-packed", 32.5),
                      ("H4 double tight", 45.0), ("H4 double zero-twist", 39.4), ("H4 triple zero-twist", 42.8)):
        out.append((name, score(name, deg)[1], "hunch"))
    return out, a


def figure(out, a):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from figure_save import save_small
    fig, (ax, bx) = plt.subplots(1, 2, figsize=(11, 4.2))
    degs = np.logspace(0, 1.9, 160)
    ax.loglog(degs, [1 - shrink(np.radians(d)) for d in degs], color="tab:blue", lw=1, label="shrink, by pitch")
    ax.axvline(np.degrees(a), color="tab:red", ls=":", label=f"needed, {np.degrees(a):.2f} deg")
    cols = {"balance": "tab:green", "leftover": "tab:orange", "after": "tab:gray", "hunch": "tab:purple"}
    seen = set()
    for name, deg, kind in out:
        lab = {"balance": "balance", "leftover": "leftover", "after": "after-look, not counted", "hunch": "helix strands and ropes"}[kind] if kind not in seen else None
        seen.add(kind)
        ax.plot(deg, 1 - shrink(np.radians(deg)), "o", color=cols[kind], ms=5, label=lab)
    ax.set_xlabel("pitch of time's helix (degrees)"); ax.set_ylabel("one minus the shrink")
    ax.set_title("Balances and strands give steep pitches;\nleftovers fall on both sides of the line")
    ax.legend(fontsize=7, loc="upper left")
    t = np.linspace(-0.6, 2 * np.pi + 0.6, 400)
    for k, c in enumerate(("tab:blue", "tab:orange", "tab:green")):
        bx.plot(1 + np.sqrt(2) * np.cos(t + 2 * np.pi * k / 3), t, color=c, label=f"strand {k + 1}")
    bx.axhline(2 / 9, color="k", ls="--", lw=1)
    for k in range(3):
        x = 1 + np.sqrt(2) * np.cos(2 / 9 + 2 * np.pi * k / 3)
        bx.plot(x, 2 / 9, "ko", ms=4)
    bx.axvline(0, color="gray", lw=0.6)
    bx.text(2.5, 0.35, "read at\ntwo ninths", fontsize=8)
    bx.set_xlabel("position along the reading line (square root of mass)"); bx.set_ylabel("height on the helix (radians)")
    bx.set_title("Three strands a third apart, read at one height,\ngive the leptons' rule")
    bx.legend(fontsize=7, loc="upper right")
    fig.tight_layout()
    save_small(fig, "figures/helix_size.png", dpi=110, bbox_inches="tight")


if __name__ == "__main__":
    figure(*main())
