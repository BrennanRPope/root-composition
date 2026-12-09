"""Fig 31: why a must stay at or below p (the wall test). Reads wall_check.json. Run: python3 figures_wall.py"""
import os, json, numpy as np
import matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
HERE = os.path.dirname(os.path.abspath(__file__))
d = json.load(open(os.path.join(HERE, "wall_check.json")))
fig, ax = plt.subplots(1, 3, figsize=(17, 5.4))
# Left: the weight near the rim and near the centre
x = np.linspace(0, 1, 600); p = 1.5
for a, c in [(0.5, '#4C78A8'), (1.5, '#54A24B'), (3.0, '#E45756')]:
    ax[0].plot(x, (1 - x**p)**a, color=c, lw=2, label=f"a = {a}")
ax[0].annotate("centre kink:\n1 − a·|x|^p", (0.02, 0.97), (0.18, 0.55), arrowprops=dict(arrowstyle='->'), fontsize=10)
ax[0].annotate("rim: vanishes\nlike (1 − x)^a", (0.98, 0.02), (0.55, 0.25), arrowprops=dict(arrowstyle='->'), fontsize=10)
ax[0].set_title("The weight (1 − x^p)^a at p = 1.5\nEach composition adds one order of vanishing at the rim")
ax[0].set_xlabel("x"); ax[0].legend(frameon=False)
# Middle: the decoupling map, rim order a + b against kink p
for p, mk in [(1.5, 'o'), (3.0, 's')]:
    pts = [r for r in d["W3"] if r["p"] == p]
    for r in pts:
        bad = r["nonreal"] > 0 or (r["p"], r["a"], r["b"]) == (1.5, 1.0, 1.0)
        ax[1].scatter(r["a"], r["b"], marker=mk, s=80, color='#E45756' if bad else '#4C78A8', edgecolor='k', zorder=3)
    t = np.linspace(0, p, 50); ax[1].plot(t, p - t, '--', color='gray')
    ax[1].text(p*0.55, p*0.45 + 0.15, f"a + b = {p}", color='gray', rotation=-45)
ax[1].set_xlabel("a  (compositions with −x^p: kink and rim)"); ax[1].set_ylabel("b  (smooth factor (1 − x²)^b: rim only)")
ax[1].set_title("Weight (1 − x^p)^a (1 − x²)^b\nblue: all zeros real; red: zeros leave the line")
ax[1].scatter([], [], marker='o', color='w', edgecolor='k', label='p = 1.5'); ax[1].scatter([], [], marker='s', color='w', edgecolor='k', label='p = 3')
ax[1].legend(frameon=False, loc='upper right'); ax[1].set_xlim(0, 3.3); ax[1].set_ylim(0, 6.5)
# Right: stopping short of the wall blurs the cutoff (p = 1.5)
for k, c in [(1.0, '#E45756'), (0.9, '#F58518'), (0.5, '#4C78A8')]:
    rows = [r for r in d["W2"] if r["p"] == 1.5 and r["k"] == k]
    ax[2].plot([r["a"] for r in rows], [r["nonreal"]/r["total"] for r in rows], 'o-', color=c, lw=2, label=f"k = {k}")
ax[2].axvline(1.5, color='gray', ls='--'); ax[2].text(1.55, 0.9, "a = p", color='gray')
ax[2].set_xlabel("a"); ax[2].set_ylabel("share of zeros off the line (|s| < 40)")
ax[2].set_title("Path stopped short of the wall (k < 1, p = 1.5)\nthe weight jumps at the rim and the cutoff moves")
ax[2].legend(frameon=False)
plt.tight_layout(); plt.savefig(os.path.join(HERE, "figures", "fig31-lee-yang-wall-race.png"), dpi=110)
