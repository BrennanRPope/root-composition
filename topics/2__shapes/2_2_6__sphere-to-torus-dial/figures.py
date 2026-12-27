"""DRAFT pictures for the sphere-to-doughnut dial: f1_stages.png, f2_euler_along_dial.png, f3_law_reading.png."""
import os, math, json
import numpy as np
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle, FancyArrowPatch, Circle
HERE = os.path.dirname(os.path.abspath(__file__)); FIG = os.path.join(HERE, "figures")
R = json.load(open(os.path.join(HERE, "results.json")))
GREY, BLUE, ORANGE, RED, PURPLE, GREEN = "#777777", "#1f6fc5", "#e08a1e", "#c8372d", "#7b4fa8", "#2e9e4f"
def chi_curv(t): return 2 * math.sqrt(1 - t * t) if t < 1 else 0.0

# ---------- f1: the stages ----------
stages = [(0.0, "t = 0\nround sphere", 2), (0.5, "t = 0.5\napple, two shallow dimples", 2),
          (math.sqrt(3) / 2, "t = 0.866\ndimples at half a turn", 2), (0.97, "t = 0.97\ndimples nearly closed", 2),
          (1.0, "t = 1\nhorn torus: the pinch", 1), (1.6, "t = 1.6\ndoughnut", 0)]
fig = plt.figure(figsize=(22, 8.2))
fig.suptitle("f1 (DRAFT). The dial: slide a circle's centre away from the axis (distance t) and spin it.  Top: the surface, cut open.  Bottom: the circle and the axis.",
             fontsize=15)
for i, (t, lab, chit) in enumerate(stages):
    ax = fig.add_subplot(2, 6, i + 1, projection="3d")
    if t < 1: u0 = math.acos(-t); u = np.linspace(-u0, u0, 90)
    else: u = np.linspace(-math.pi, math.pi, 120)
    v = np.linspace(0.15 * np.pi, 1.85 * np.pi, 90)        # cut a wedge out so the inside shows
    U, V = np.meshgrid(u, v); rho = t + np.cos(U)
    col = BLUE if t < 1 else (PURPLE if t == 1 else GREEN)
    ax.plot_surface(rho * np.cos(V), rho * np.sin(V), np.sin(U), color=col, alpha=0.75, linewidth=0, shade=True)
    ax.plot([0, 0], [0, 0], [-1.4, 1.4], color=GREY, lw=1.2, ls="--")
    lim = 1 + t; ax.set_xlim(-lim, lim); ax.set_ylim(-lim, lim); ax.set_zlim(-1.2, 1.2)
    ax.set_box_aspect((1, 1, 1.2 / lim)); ax.set_axis_off(); ax.view_init(18, -60)
    ax.set_title(lab, fontsize=13)
    ax2 = fig.add_subplot(2, 6, 7 + i)
    th = np.linspace(0, 2 * np.pi, 300)
    ax2.plot(t + np.cos(th), np.sin(th), color=GREY, lw=0.8, ls=":")
    if t < 1:
        u0 = math.acos(-t); uu = np.linspace(-u0, u0, 200)
        ax2.plot(t + np.cos(uu), np.sin(uu), color=col, lw=3)
        ax2.plot(-(t + np.cos(uu)), np.sin(uu), color=col, lw=3)
        zt = math.sin(u0); ax2.plot([0, 0], [zt, -zt], "o", color=RED, ms=8)
        ax2.text(0.08, zt + 0.1, "dimple", color=RED, fontsize=10.5)
    else:
        ax2.plot(t + np.cos(th), np.sin(th), color=col, lw=3); ax2.plot(-(t + np.cos(th)), np.sin(th), color=col, lw=3)
        if t == 1: ax2.plot([0], [0], "o", color=RED, ms=8); ax2.text(0.1, 0.12, "pinch point", color=RED, fontsize=10.5)
    ax2.axvline(0, color=GREY, lw=1, ls="--")
    ax2.set_xlim(-2.8, 2.8); ax2.set_ylim(-1.4, 1.4); ax2.set_aspect("equal"); ax2.set_xticks([]); ax2.set_yticks([])
    ax2.set_xlabel(f"curvature Euler number {chi_curv(t):.2f}\ntopological Euler number {chit}", fontsize=12, color=col)
fig.text(0.5, 0.015, "Blue: a sphere with two dimples (the apple; the inner 'lemon' part of the spun circle is left out).  Purple: the horn torus, where the dimples meet.  Green: the doughnut.  "
         "Dotted circle: the spun circle.  Red: the singular points.", ha="center", fontsize=12, color=GREY)
plt.subplots_adjust(hspace=-0.25, wspace=0.08)
plt.savefig(os.path.join(FIG, "f1_stages.png"), dpi=110, bbox_inches="tight"); plt.close()

# ---------- f2: the Euler number along the dial ----------
fig, axs = plt.subplots(1, 2, figsize=(20, 7.5), gridspec_kw={"width_ratios": [1.5, 1]})
fig.suptitle("f2 (DRAFT). Along the dial, the curvature Euler number slides smoothly from 2 to 0; the topological one only jumps", fontsize=15)
ax = axs[0]; tt = np.linspace(0, 2, 801); cc = [chi_curv(t) for t in tt]
ax.fill_between(tt[tt < 1], [chi_curv(t) for t in tt[tt < 1]], 2, color=PURPLE, alpha=0.15)
ax.plot(tt, cc, color=BLUE, lw=3.5, label="curvature Euler number = (1/2π)∫K dA over the smooth part")
pts = R["dial_numeric"]; ax.plot([p["t"] for p in pts], [p["chi_curv"] for p in pts], "o", color="black", ms=6, label="numeric integral from the surface itself (C1, C2)")
ax.step([0, 1, 1, 2], [2, 2, 0, 0], where="post", color=ORANGE, lw=2.5, ls="--", label="topological Euler number (V − E + F)")
ax.plot([1], [1], "s", color=ORANGE, ms=10); ax.text(1.03, 1.03, "horn torus: 1", color=ORANGE, fontsize=12)
ax.text(0.35, 1.93, "carried by the two dimples (angle defects, C4)", color=PURPLE, fontsize=12, va="top")
ax.axvline(math.sqrt(3) / 2, color=GREEN, lw=1.2, ls=":"); ax.text(math.sqrt(3) / 2 - 0.02, 0.35, "t = √3/2:\nlaw's identity 0", color=GREEN, fontsize=12, ha="right")
ax.set_xlabel("dial t = distance of the circle's centre from the axis (circle radius 1)", fontsize=12)
ax.set_ylabel("Euler number", fontsize=12); ax.set_ylim(-0.15, 2.3); ax.set_xlim(0, 2)
sec = ax.secondary_yaxis("right", functions=(lambda y: y - 1, lambda y: y + 1)); sec.set_ylabel("the law's reduced number a = χ − 1", fontsize=12, color=PURPLE)
for y, lab in [(2, "+1 sphere"), (1, "0 identity"), (0, "−1 absorber, −1/k")]:
    ax.text(1.98, y + 0.04, lab, ha="right", color=PURPLE, fontsize=11.5)
ax.legend(fontsize=11, loc="lower left"); ax.grid(alpha=0.3)
ax = axs[1]
tt = np.linspace(0, 0.9999, 400); ax.plot(tt, np.sqrt(1 - tt**2), color=RED, lw=3, label="cone angle at each dimple (turns)")
ax.plot(tt, 1 - np.sqrt(1 - tt**2), color=PURPLE, lw=3, label="angle defect at each dimple (turns)")
cs = R["cones"]; ax.plot([c["t"] for c in cs], [c["cone_angle_over_2pi"] for c in cs], "o", color="black", ms=6, label="measured on the surface (C4)")
ax.axhline(0.5, color=GREEN, lw=1, ls=":")
ax.set_xlabel("dial t", fontsize=12); ax.set_ylabel("fraction of a full turn", fontsize=12); ax.set_xlim(0, 1); ax.set_ylim(0, 1.05)
ax.set_title("Where the missing curvature goes: each dimple is a cone", fontsize=13); ax.legend(fontsize=11, loc="center left"); ax.grid(alpha=0.3)
ax.text(0.03, 0.18, "curvature number + both defects = 2 at every t:\nthe apple is still a sphere until t = 1", fontsize=11.5, color=GREY, transform=ax.transAxes)
plt.savefig(os.path.join(FIG, "f2_euler_along_dial.png"), dpi=110, bbox_inches="tight"); plt.close()

# ---------- f3: the law's reading ----------
fig, axs = plt.subplots(1, 3, figsize=(21, 7))
fig.suptitle("f3 (DRAFT). The law a + b + ab is the doughnut's cell count; the sphere is its last term; the fractional heights can't reach the doughnut", fontsize=15)
ax = axs[0]
ax.add_patch(Rectangle((0, 0), 3, 3, facecolor=GREEN, alpha=0.25, edgecolor="none"))
for (x0, y0, x1, y1, c, l) in [(0, 0, 3, 0, BLUE, "a"), (0, 3, 3, 3, BLUE, "a"), (0, 0, 0, 3, ORANGE, "b"), (3, 0, 3, 3, ORANGE, "b")]:
    ax.add_patch(FancyArrowPatch((x0, y0), (x1, y1), arrowstyle="-|>", mutation_scale=22, color=c, lw=3))
    ax.text((x0 + x1) / 2 + (0.25 if x0 == x1 else 0) * (1 if x0 > 0 else -1), (y0 + y1) / 2 + (0 if x0 == x1 else (0.25 if y0 > 0 else -0.35)), l, color=c, fontsize=20, ha="center", fontweight="bold")
for p in [(0, 0), (3, 0), (0, 3), (3, 3)]: ax.plot(*p, "o", color="black", ms=9)
ax.text(1.5, 1.5, "ab", fontsize=26, ha="center", va="center", color=GREEN, fontweight="bold")
ax.text(1.5, -1.0, "doughnut = 1 point, 2 circles (a, b), 1 face (a × b)\nreduced: a = b = −1, so  a + b + ab = −1 − 1 + 1 = −1", ha="center", fontsize=12.5)
ax.set_xlim(-1, 4); ax.set_ylim(-1.8, 3.8); ax.set_aspect("equal"); ax.axis("off"); ax.set_title("The doughnut's cells are the law's three terms (C9)", fontsize=13)
ax = axs[1]
th = np.linspace(0, 2 * np.pi, 200)
ax.plot(-1 + np.cos(th), np.sin(th), color=BLUE, lw=3); ax.plot(1 + np.cos(th), np.sin(th), color=ORANGE, lw=3); ax.plot(0, 0, "o", color="black", ms=8)
ax.text(0, -1.5, "a + b:  figure eight (wedge), reduced −2", ha="center", fontsize=12.5)
ax.add_patch(Circle((0, -4), 1.1, facecolor=BLUE, alpha=0.3, edgecolor=BLUE, lw=2)); ax.plot(0, -2.9, "o", color="black", ms=8)
ax.text(0, -5.6, "ab:  squash both circles to one point (smash)\n→ the sphere, reduced +1", ha="center", fontsize=12.5)
ax.text(0, 1.6, "doughnut = figure eight + sphere\n(product = wedge + smash)", ha="center", fontsize=13, color=GREEN, fontweight="bold")
ax.set_xlim(-3, 3); ax.set_ylim(-6.3, 2.5); ax.set_aspect("equal"); ax.axis("off")
ax.set_title("So sphere → doughnut means switching on a and b", fontsize=13)
ax = axs[2]
ax.axhspan(-0.2, 0.2, xmin=(0 + 2.5) / 5, xmax=1, color=GREEN, alpha=0.25)
ax.plot([-2.5, 2.5], [0, 0], color="black", lw=1)
for x, lab, c in [(-1, "doughnut\n−1", RED), (0, "identity\n0", GREY), (1, "sphere\n+1", BLUE), (-2, "figure eight\n−2", RED)]:
    ax.plot(x, 0, "o", color=c, ms=12); ax.text(x, 0.35, lab, ha="center", fontsize=12, color=c)
ax.text(1.25, -0.55, "where the fractional heights B_s\nare built (inputs ≥ 0)", ha="center", color=GREEN, fontsize=12)
ax.text(-1.5, -1.05, "E⁻¹(−1) = ln 0 = −∞: the heights\nnever see the doughnut (C10)", ha="center", color=RED, fontsize=12)
ax.set_xlim(-2.6, 2.6); ax.set_ylim(-1.5, 1.2); ax.axis("off"); ax.set_title("The fractional heights can't be the dial here", fontsize=13)
plt.savefig(os.path.join(FIG, "f3_law_reading.png"), dpi=110, bbox_inches="tight"); plt.close()
print("ok")

# ---------- f4: the fractional rung alone ----------
fig, axs = plt.subplots(1, 3, figsize=(24, 7.2), gridspec_kw={"width_ratios": [1, 1, 1.35]})
fig.suptitle("f4 (DRAFT). The fractional rung alone, as a dimension dial: it slides the sphere toward the 3-sphere, not toward the doughnut", fontsize=15)
ax = axs[0]; n = np.linspace(1.6, 3.4, 400)
ax.plot(n, 1 + np.cos(np.pi * n), color=BLUE, lw=3, label="1 + cos(πn): sphere Euler number with dimension slid")
for x, y, lab, c in [(2, 2, "2-sphere", BLUE), (3, 0, "3-sphere\n(a 3D shape)", BLUE), (2, 0, "doughnut\n(also 2D)", GREEN)]:
    ax.plot(x, y, "o", color=c, ms=13); ax.text(x + 0.06, y + 0.1, lab, color=c, fontsize=12.5)
ax.add_patch(FancyArrowPatch((2, 1.85), (2, 0.18), arrowstyle="-|>", mutation_scale=22, color=RED, lw=2, ls="--"))
ax.text(2.45, 1.75, "what we need: same n,\nχ 2 → 0 (red arrow).\nNo dimension dial\ncan do this.", color=RED, fontsize=11.5)
for xx in [2, 3]: ax.axvline(xx, color=GREY, lw=0.8, ls=":")
ax.set_xlabel("dimension n (the rung's setting)", fontsize=12); ax.set_ylabel("Euler number", fontsize=12); ax.set_ylim(-0.3, 2.4)
ax.set_title("A. The rung moves the dimension, so it lands on the 3-sphere (C11)", fontsize=13); ax.legend(fontsize=11, loc="upper right"); ax.grid(alpha=0.3)
ax = axs[1]; H = R["heat"]
tt = np.array([h["t"] for h in H])
ax.plot(tt, [h["sphere_const"] for h in H], "o-", color=BLUE, lw=3, ms=8, label="sphere: wave count minus area term")
ax.plot(tt, [h["torus_const"] for h in H], "o-", color=GREEN, lw=3, ms=8, label="doughnut (same area): wave count minus area term")
ax.axhline(1 / 3, color=BLUE, lw=1, ls=":"); ax.text(0.0105, 1 / 3 + 0.015, "χ/6 = 1/3", color=BLUE, fontsize=12)
ax.axhline(0, color=GREEN, lw=1, ls=":"); ax.text(0.0105, 0.015, "χ/6 = 0", color=GREEN, fontsize=12)
ax.set_xlabel("heat time t (small = fine waves)", fontsize=12); ax.set_ylabel("Z(t) − A/(4πt)", fontsize=12); ax.set_ylim(-0.05, 0.45)
ax.set_title("B. In the waves, dimension is the leading term,\nthe Euler number is the constant left over (C12)", fontsize=13); ax.legend(fontsize=11, loc=(0.25, 0.40)); ax.grid(alpha=0.3)
ax.text(0.03, 0.60, "The plane-to-volume dial keeps or drops waves,\nwhich changes the leading term (dimension).\nSphere and doughnut differ only in the constant.", transform=ax.transAxes, fontsize=11.5, color=GREY)
ax = axs[2]; ax.axis("off"); ax.set_xlim(0, 10); ax.set_ylim(0, 10)
rowsT = [("Dimension rung (n, or\nthe plane-to-volume D)", "2-sphere → 3-sphere", "doesn't reach the doughnut", RED),
         ("Height ladder B_s on\nreduced Euler numbers", "figure eight → doughnut,\nnumbers only", "starts at the wrong shape;\nnot defined at −1", ORANGE),
         ("Spin-the-circle dial t\n(f1, f2)", "sphere → doughnut,\nreal surfaces", "works; in-between values\nare real curvature", GREEN)]
ax.text(0.2, 9.5, "dial", fontsize=13, fontweight="bold"); ax.text(3.5, 9.5, "what it moves", fontsize=13, fontweight="bold"); ax.text(6.6, 9.5, "verdict", fontsize=13, fontweight="bold")
for i, (a, b, c, col) in enumerate(rowsT):
    y = 7.8 - 2.9 * i
    ax.text(0.2, y, a, fontsize=12, va="center"); ax.text(3.5, y, b, fontsize=12, va="center"); ax.text(6.6, y, c, fontsize=12, va="center", color=col, fontweight="bold")
    ax.plot([0, 10], [y - 1.45, y - 1.45], color=GREY, lw=0.6)
ax.set_title("C. What each dial moves", fontsize=13)
plt.savefig(os.path.join(FIG, "f4_rung_alone.png"), dpi=110, bbox_inches="tight"); plt.close()
print("f4 ok")

# ---------- f5: two rungs, one per direction ----------
cnt = lambda n: 1 + np.cos(np.pi * n)
fig, axs = plt.subplots(1, 3, figsize=(24, 7.6), gridspec_kw={"width_ratios": [1.1, 1, 1.1]})
fig.suptitle("f5 (DRAFT). Two rungs, one per direction: the law multiplies their counts exactly, which lands on the doughnut; the sphere is the law's ab term at the same setting", fontsize=15)
ax = axs[0]; g = np.linspace(0, 3, 301); N1, N2 = np.meshgrid(g, g); Z = cnt(N1) * cnt(N2)
im = ax.contourf(N1, N2, Z, levels=np.linspace(0, 4, 17), cmap="Blues"); fig.colorbar(im, ax=ax, label="count1 × count2 (Euler number of the product)")
ax.contour(N1, N2, Z, levels=[2], colors=[ORANGE], linewidths=2)
gg = np.linspace(0, 2, 50); ax.plot(gg, 2 - gg, color=RED, lw=2, ls="--"); ax.text(0.35, 1.25, "2D shapes:\nn1 + n2 = 2", color=RED, fontsize=12)
ax.set_xlim(0, 3); ax.set_ylim(0, 3)
for (a, b, lab, c) in [(1, 1, "doughnut\n0", GREEN), (2, 2, "S²×S²\n4", BLUE), (2, 0, "two spheres\n4", BLUE), (0, 2, "two spheres\n4", BLUE), (1, 2, "S¹×S²\n0", GREY), (2, 1, "S²×S¹\n0", GREY)]:
    ax.plot(a, b, "o", color=c, ms=12, mec="black"); ax.text(a + 0.07, b + 0.07, lab, fontsize=11.5, color="black")
ax.plot(np.linspace(1, 2, 50), np.linspace(1, 2, 50), color=PURPLE, lw=3); ax.text(1.55, 1.3, "same rate", color=PURPLE, fontsize=12)
ax.text(0.05, 2.85, "orange: where the product equals 2.\nIt never meets the red line at a whole setting.", fontsize=11, color=ORANGE, va="top")
ax.set_xlabel("rung 1 (direction a)", fontsize=12); ax.set_ylabel("rung 2 (direction b)", fontsize=12); ax.set_aspect("equal")
ax.set_title("A. Product grid: doughnut yes, sphere no (C13, C15)", fontsize=13)
ax = axs[1]; n = np.linspace(0, 2, 400)
ax.plot(n, cnt(n) * cnt(2 - n), color=RED, lw=3, label="along n1 + n2 = 2 (2D shapes)")
nn = np.linspace(1, 2, 200); ax.plot(nn, cnt(nn) ** 2, color=PURPLE, lw=3, label="same rate, (1,1) → (2,2)")
ax.axhline(2, color=ORANGE, lw=1.5, ls=":"); ax.text(0.02, 2.08, "the sphere's 2", color=ORANGE, fontsize=12)
for x, y, lab in [(1, 0, "doughnut"), (0, 4, "two spheres"), (2, 4, "S²×S²")]:
    ax.plot(x, y, "o", color="black", ms=8); ax.text(x + 0.04, y + 0.12, lab, fontsize=11.5)
ax.set_xlabel("rung 1", fontsize=12); ax.set_ylabel("Euler number", fontsize=12); ax.set_ylim(-0.3, 4.6); ax.grid(alpha=0.3)
ax.legend(fontsize=11, loc="upper center"); ax.set_title("B. Two paths: neither ends on the sphere (C15, C17)", fontsize=13)
ax = axs[2]; w = np.linspace(0, 1, 200)
ax.plot(w, 1 - 2 * w, color=GREEN, lw=3, label="w(a + b) + ab with a = b = −1")
tt = np.linspace(0, 0.9999, 60); ww = 1 - np.sqrt(1 - tt**2)
ax.plot(ww, 2 * np.sqrt(1 - tt**2) - 1, "o", color=BLUE, ms=5, label="spun-circle dial (f2) read as this weight\n(w chosen to match, so on the line by construction)")
for x, y, lab, c in [(0, 1, "sphere: ab only\n(both circles squashed)", BLUE), (0.5, 0, "identity 0", GREY), (1, -1, "doughnut:\na + b + ab", GREEN)]:
    ax.plot(x, y, "o", color=c, ms=13, mec="black"); ax.text(x + (0.04 if x < 1 else -0.04), y + 0.1, lab, fontsize=12, ha="left" if x < 1 else "right")
ax.set_xlabel("weight w on the a + b part (how much the two circles stay circles)", fontsize=12); ax.set_ylabel("reduced count", fontsize=12)
ax.set_ylim(-1.4, 1.5); ax.grid(alpha=0.3); ax.legend(fontsize=11, loc="lower left")
ax.set_title("C. At the same rungs (1, 1), a third knob, the weight on a + b,\nruns sphere → doughnut (C16)", fontsize=13)
plt.savefig(os.path.join(FIG, "f5_two_rungs.png"), dpi=110, bbox_inches="tight"); plt.close()
print("f5 ok")
