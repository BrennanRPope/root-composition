"""Pictures for 9.2.5.3.9, proof golf: Russell's paradox in moves. Run: python3 figures.py (needs matplotlib).

russell.png
  Left: a membership table, row s, column x, entry 1 when x is a member of s (any table will do; this one is fixed so
  the picture repeats). The diagonal (gold) says which sets contain themselves. Russell's R wants its row to be the
  flipped diagonal (green). Add R as a column too, and its own cell must equal its own flip.
  Right: the flip m -> m + 1 - 2m = 1 - m (the operation on dial -2 with 1) against the line "stay put". They cross
  only at m = 1/2: half a member, which is no bit.
"""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"
OUT.mkdir(exist_ok=True)
GOLD, RED, GREEN, GREY = "#c99a06", "#c0392b", "#1e8449", "#9aa0a6"
N = 6
names = [f"s{i}" for i in range(N)]
tab = [[(r * 5 + c * 3 + r * c) % 4 % 2 for c in range(N)] for r in range(N)]
diag = [tab[i][i] for i in range(N)]
flip = [1 + d - 2 * d for d in diag]
assert all(flip != row for row in tab)

fig, (a1, a2) = plt.subplots(1, 2, figsize=(14, 6.2), gridspec_kw={"width_ratios": [1.1, 1]})
for r in range(N):
    for c in range(N):
        on = r == c
        a1.add_patch(plt.Rectangle((c, -r), 1, 1, facecolor=GOLD if on else ("#e8f4ec" if tab[r][c] else "white"),
                                   edgecolor=GREY))
        a1.text(c + 0.5, -r + 0.5, str(tab[r][c]), ha="center", va="center", fontsize=13,
                color="white" if on else "black", weight="bold" if on else "normal")
    a1.text(-0.3, -r + 0.5, names[r], ha="right", va="center", fontsize=12, color=GREY)
    a1.add_patch(plt.Rectangle((N + 0.3, -r), 1, 1, facecolor="white", edgecolor=GREY, ls=":"))
    a1.text(N + 0.8, -r + 0.5, "·", ha="center", va="center", fontsize=13, color=GREY)
for c in range(N):
    a1.text(c + 0.5, 1.25, names[c], ha="center", fontsize=12, color=GREY)
    a1.add_patch(plt.Rectangle((c, -N - 0.4), 1, 1, facecolor=GREEN, edgecolor=GREY))
    a1.text(c + 0.5, -N + 0.1, str(flip[c]), ha="center", va="center", fontsize=13, color="white", weight="bold")
a1.text(N + 0.8, 1.25, "R", ha="center", fontsize=12, color=RED, weight="bold")
a1.add_patch(plt.Rectangle((N + 0.3, -N - 0.4), 1, 1, facecolor="white", edgecolor=RED, lw=2.5))
a1.text(N + 0.8, -N + 0.1, "½ ?", ha="center", va="center", fontsize=13, color=RED, weight="bold")
a1.text(-0.3, -N + 0.1, "R", ha="right", va="center", fontsize=12, color=RED, weight="bold")
a1.text(N / 2, -N - 1.0, "R's row = the flipped diagonal; R's own cell must equal its own flip",
        ha="center", fontsize=11, color=GREY)
a1.set_xlim(-1.2, N + 1.6); a1.set_ylim(-N - 1.3, 1.8); a1.set_aspect("equal"); a1.axis("off")
a1.set_title("\"the sets that don't contain themselves\" as a row", fontsize=13)

xs = [-0.25, 1.25]
a2.plot(xs, xs, color=GREY, lw=1.5, label="stay put: m")
a2.plot(xs, [1 - x for x in xs], color=GOLD, lw=2.5, label="flip: m + 1 − 2m = 1 − m")
for m in (0, 1):
    a2.plot(m, m, "o", color=GREEN, ms=10); a2.plot(m, 1 - m, "o", color=GOLD, ms=10)
a2.plot(0.5, 0.5, "o", color=RED, ms=13)
a2.annotate("the only match: m = 1/2,\nhalf a member", (0.5, 0.5), (0.62, 0.86), fontsize=12, color=RED,
            arrowprops=dict(arrowstyle="->", color=RED))
a2.set_xticks([0, 0.5, 1]); a2.set_xticklabels(["0\n(not in)", "½", "1\n(in)"], fontsize=11)
a2.set_yticks([0, 0.5, 1]); a2.set_yticklabels(["0", "½", "1"], fontsize=11)
a2.set_xlabel("is R in R?", fontsize=12)
for side in ("top", "right"):
    a2.spines[side].set_visible(False)
a2.legend(loc="lower left", fontsize=11, frameon=False)
a2.set_title("R in R exactly when R not in R: the flip's fixed point", fontsize=13)
fig.tight_layout()
fig.savefig(OUT / "russell.png", dpi=110)
print("diagonal:", diag)
print("R's row (flipped):", flip)
print("R's row is no row of the table:", all(flip != row for row in tab))
print("flip fixed point: 1 - m = m only at m = 1/2")
print("wrote russell.png")
