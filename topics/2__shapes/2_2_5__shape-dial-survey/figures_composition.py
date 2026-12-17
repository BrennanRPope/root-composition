"""Figures 53-55 for N3, composition count.  Reads composition_check.json (run composition_check.py first)."""
import io, json, math
from PIL import Image
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from flint import arb, acb_poly, ctx

D = json.load(open("composition_check.json"))
R = D["results"]
BLUE, RED, GREY, ORANGE, GREEN = "#2b6cb0", "#c53030", "#888888", "#dd6b20", "#2f855a"
plt.rcParams.update({"font.size": 10})


def save_small(fig, path, **kw):
    """Save a figure as a 256-colour palette PNG (the repo's figure rule)."""
    buf = io.BytesIO()
    fig.savefig(buf, format="png", **kw)
    Image.open(buf).convert("RGB").quantize(256).save(path, optimize=True)


def traj_panel(ax, key, p, title):
    for row in D["traj"][key]:
        a = row["a"]
        for re, im in row["z"]:
            off = abs(im) > 1e-8
            ax.plot(a, re, ".", ms=3 if not off else 4, color=RED if off else BLUE)
    ax.axvline(p, color="k", ls="--", lw=1)
    lo, hi = D["traj"][key][0]["a"], D["traj"][key][-1]["a"]
    for w in range(math.ceil(lo), math.floor(hi) + 1):
        ax.axvline(w, color=GREY, ls=":", lw=1)
    ax.set_xlabel("a  (number of compositions of −xᵖ)")
    ax.set_ylabel("real part of each zero s")
    ax.set_title(title)


fig, axs = plt.subplots(2, 2, figsize=(12, 9))
traj_panel(axs[0, 0], "1.5", 1.5, "A. p = 1.5: blue on the line, red off it")
axs[0, 0].text(1.51, 46, "a = p", fontsize=9)
axs[0, 0].text(2.01, 46, "whole a", fontsize=9, color=GREY)
ax = axs[0, 1]
cols = {"1.45": BLUE, "1.6": GREEN, "1.8": ORANGE, "2.0": RED}
for a, zs in D["snap"].items():
    z = np.array(zs)
    ax.plot(z[:, 0], z[:, 1], "o", ms=4, color=cols[a], label=f"a = {a}")
    ax.plot(z[:, 0], -z[:, 1], "o", ms=4, color=cols[a])
ax.axhline(0, color="k", lw=0.8)
ax.set_xlabel("Re s"); ax.set_ylabel("Im s")
ax.set_title("B. p = 1.5, zeros in |s| < 60: they leave in pairs, far ones first")
ax.legend(fontsize=8)
traj_panel(axs[1, 0], "3.0", 3.0, "C. p = 3: the same, zeros in |s| < 70")
ax = axs[1, 1]
pal = {1.25: "#6b46c1", 1.5: BLUE, 1.75: GREEN, 2.5: ORANGE, 3.0: RED}
Rs = np.linspace(30, 400, 120)
for row in R["Q4"]["rows"]:
    p = row["p"]
    from scipy.optimize import brentq
    f = lambda a, RR: (a - p) * math.log(RR) - (a * math.log(p) + math.lgamma(a + 1)
                                               - math.log(a * math.gamma(p + 1) * abs(math.sin(math.pi * p / 2))))
    pred = [brentq(f, p + 1e-9, p + 8, args=(RR,)) for RR in Rs]
    ax.plot(Rs, pred, color=pal[p], lw=1.2)
    for RR, b in row["breaks"].items():
        if b is not None:
            ax.plot(float(RR), b, "o", color=pal[p])
    ax.axhline(p, color=pal[p], ls=":", lw=1)
    ax.text(402, p, f"p = {p}", fontsize=8, va="center", color=pal[p])
ax.set_xlabel("radius R searched")
ax.set_ylabel("first a with a zero off the line in |s| < R")
ax.set_title("D. The break: measured (dots), two-part picture (lines), a = p dotted")
ax.set_xlim(25, 440)
fig.suptitle("Figure 53. Zeros of G_a as the composition count a crosses p", fontsize=12)
fig.tight_layout()
save_small(fig, "figures/fig53-lee-yang-composition-zeros.png", dpi=130)
plt.close(fig)

# ---------------------------------------------------------------- figure 32
fig, axs = plt.subplots(1, 3, figsize=(16, 5))
ax = axs[0]
acol = {1: "#2b6cb0", 2: "#2f855a", 3: "#000000", 4: "#dd6b20", 5: "#c53030"}
for a in (1, 2, 3, 4, 5):
    q = D["q3"][f"3.0_{a}"]
    c = np.array(q["centres"]); amp = np.array(q["amp"])
    s = np.array(q["s"]); mean = np.abs(np.array(q["mean"]))
    ax.loglog(c, amp, color=acol[a], lw=1.8, label=f"a = {a} wave")
    ax.loglog(s, mean, color=acol[a], lw=1.2, ls="--")
ax.set_xlabel("s"); ax.set_ylabel("size")
ax.set_title("A. p = 3: wave (solid) drops one power per composition;\ncentre term (dashed) keeps slope −4, only grows ×(a+1)/a")
ax.legend(fontsize=8, loc="lower left")
ax = axs[1]
aa = np.linspace(0, 6, 200)
ax.plot(aa, -(aa + 1), color=BLUE, lw=2, label="wave: s^−(a+1)")
for p, colr in ((1.5, GREEN), (2.5, GREY), (3.0, RED)):
    ax.plot(aa[aa > 0], np.full((aa > 0).sum(), -(p + 1)), color=colr, lw=2, ls="--", label=f"centre term, p = {p}: s^−(p+1)")
    ax.plot(p, -(p + 1), "o", color=colr)
for r in R["Q3"]["rows"]:
    ax.plot(r["a"], r["wave_slope"], "x", color=BLUE)
    if "mean_slope" in r:
        ax.plot(r["a"], r["mean_slope"], "x", color=RED if r["p"] == 3.0 else GREY)
ax.text(3.3, -1.6, "p even (2, 4, …): no centre term,\nso the wave always wins", fontsize=9)
ax.text(0.15, -5.2, "left of each crossing the wave\nis the bigger term: zeros stay\nreal; right of it they leave", fontsize=9)
ax.set_xlabel("a, the composition count"); ax.set_ylabel("power of s, far out")
ax.set_title("B. The two powers; they cross at a = p\n(x: measured slopes, p = 2.5, 3, 4)")
ax.legend(fontsize=8, loc="upper right", bbox_to_anchor=(1.0, 0.86))
ax = axs[2]
for a in (4, 5):
    q = D["q3"][f"3.0_{a}"]
    s = np.array(q["s"]); g = np.array(q["g"])
    ax.plot(s, g * s ** 4, color=acol[a], lw=0.8, label=f"a = {a}")
    ax.axhline(-6 * a, color=acol[a], ls="--", lw=1)
ax.axhline(0, color="k", lw=0.8)
ax.set_ylim(-55, 15)
ax.set_xlabel("s"); ax.set_ylabel("s⁴ · G_a(s)")
ax.set_title("C. p = 3 at the centre term's scale (dashed −6a): a = 4 still\nreaches zero until s ≈ 80; a = 5 never does in view")
ax.legend(fontsize=8)
fig.suptitle("Figure 54. Why the cutoff is a = p: each composition is one averaging", fontsize=12)
fig.tight_layout()
save_small(fig, "figures/fig54-lee-yang-composition-mechanism.png", dpi=130)
plt.close(fig)

# ---------------------------------------------------------------- figure 33
ctx.prec = 600
fig, axs = plt.subplots(1, 3, figsize=(16, 5))
ax = axs[0]
for beta, colr in ((1.0, BLUE), (2.0, GREEN), (4.0, RED)):
    c = [arb(1) / (arb(n + 1).gamma() * (n + arb(beta))) for n in range(200)]
    zs = [complex(float(x.real.mid()), float(x.imag.mid())) for x in acb_poly(c).roots()]
    zs = np.array([z for z in zs if abs(z) < 45])
    ax.plot(zs.real, zs.imag, "o", ms=4, color=colr, label=f"step up, β = {beta:g}: no real zeros")
    ax.plot(-beta, 0, "s", ms=8, mfc="none", color=colr, label=f"step down, β = {beta:g}: one real zero, −β")
ax.axhline(0, color="k", lw=0.8)
ax.set_xlabel("Re x"); ax.set_ylabel("Im x")
ax.set_title("A. Pólya–Schur test functions. Composing (step up)\nfails; un-composing (step down, squares) passes")
ax.legend(fontsize=8)
ax = axs[1]
lv = ["real", "complex", "quaternions", "octonions", "sedenions"]
pr = ["ordered", "commute", "group", "alternative", "sizes_multiply"]
lab = ["ordered", "commute", "group (assoc.)", "two at a time (alt.)", "sizes multiply"]
lad = R["Q6"]["ladder"]
M = np.array([[1 if lad[l][q] else 0 for l in lv] for q in pr])
ax.imshow(M, cmap="Blues", vmin=-0.4, vmax=1.2, aspect="auto")
ax.set_xticks(range(5)); ax.set_xticklabels(["ℝ", "ℂ", "ℍ", "𝕆", "𝕊"])
ax.set_yticks(range(5)); ax.set_yticklabels(lab)
for i in range(5):
    for j in range(5):
        ax.text(j, i, "kept" if M[i, j] else "lost", ha="center", va="center", fontsize=8,
                color="white" if M[i, j] else "k")
ax.set_xlabel("doubling step")
ax.set_title("B. Cayley–Dickson: one property per whole step\n(checked with exact fractions)")
ax = axs[2]
pp = np.linspace(1, 6, 300)
ax.fill_between(pp, 0, pp, color=BLUE, alpha=0.25, label="all zeros real (a ≤ p)")
ax.fill_between(pp, pp, 7, color=RED, alpha=0.15, label="some leave the line (a > p)")
for pe in (2, 4, 6):
    ax.plot([pe, pe], [0, 7], color=BLUE, lw=3, alpha=0.6)
for w in range(1, 7):
    ax.axhline(w, color=GREY, ls=":", lw=1)
ax.plot(pp, pp, "k", lw=1.5)
ax.text(4.05, 6.3, "even p: never", fontsize=8, color=BLUE)
ax.set_xlim(1, 6); ax.set_ylim(0, 7)
ax.set_xlabel("p (roundness)"); ax.set_ylabel("a (compositions)")
ax.set_title("C. Lee–Yang: the edge a = p is a slope,\nnot a stair at whole a (dotted)")
ax.legend(fontsize=8, loc="upper left")
fig.suptitle("Figure 55. Composition steps against doubling steps", fontsize=12)
fig.tight_layout()
save_small(fig, "figures/fig55-lee-yang-composition-vs-doubling.png", dpi=130)
plt.close(fig)
print("figures 53-55 written")
