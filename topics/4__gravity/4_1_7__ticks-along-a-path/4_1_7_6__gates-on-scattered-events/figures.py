"""Pictures for 4.1.7.6 (gates on scattered events), from the saved runs. Run by hand: python3 figures.py (needs matplotlib)."""
import json, pathlib, sys
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.colors import LinearSegmentedColormap
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
ROOT = pathlib.Path(__file__).parent; HERE = ROOT / "figures"; HERE.mkdir(exist_ok=True); RUNS = ROOT / "runs"
BLUE = LinearSegmentedColormap.from_list("blue", ["#ffffff", "#9cc6f5", "#257de0", "#0b2f5e"]); INK, GREY, RUST = "#191919", "#666666", "#c2410c"
plt.rcParams.update({"font.size": 12, "text.color": INK, "axes.labelcolor": GREY, "xtick.color": GREY, "ytick.color": GREY, "axes.edgecolor": "#e7e7e7"})
got = lambda name: json.loads((RUNS / f"{name}.json").read_text()); WAIT, GATE = 64 * np.arctan2(3, 4), 16 * np.arctan2(3, 4)


def pair(name, grids, wide, low, titles, foot):
    fig, axes = plt.subplots(1, 2, figsize=(11, 6.6), sharey=True)
    for ax, m, title in zip(axes, grids, titles):
        ax.imshow(m, origin="lower", extent=(-wide, wide, low, low + .9 * len(m)), cmap=BLUE, vmin=0, vmax=1.3, aspect="auto", interpolation="nearest")
        for q in range(1, 5):
            for side in (-1, 1): ax.plot([side * GATE, side * wide], [q * GATE] * 2, color=INK, lw=2)
        ax.plot([0, 0], [0, WAIT], color=RUST, lw=1.5, ls=(0, (4, 3))); ax.set_title(title, loc="left", fontsize=12.5); ax.set_xlabel("Place"); ax.set_xlim(-wide, wide); ax.set_ylim(low, WAIT + 2.4)
    axes[0].set_ylabel("Time, one unit is one radian of the clock's arrow"); axes[0].text(.65 * wide, 1.08 * GATE, "gate", ha="center", fontsize=11)
    fig.text(.01, .005, foot, fontsize=10.5, color=GREY); fig.tight_layout(rect=(0, .03, 1, 1)); save_small(fig, HERE / name, dpi=110); plt.close(fig)


def carried():
    z = [np.load(RUNS / f"arrows_gates_{k}.npz") for k in ("loose", "dense")]
    pair("se1_carried_along.png", [q["m"] for q in z], 54, -6, [f"{w}: {r} to each square\nPaths that miss a gate come to {float(q['stray']):.0%} of the whole" for q, w, r in zip(z, ("Events lie loose", "Events lie dense"), (8, 128))],
         "One random scatter each, same start and wait. Darker blue: longer arrows. Dashed: the straight path. A square is one radian of the clock on a side.")


def compared():
    odds = [got("table_loose")["8,8"][0], got("table_dense")["8,32"][0]]; m = [np.load(RUNS / f"arrows_table_{k}.npz")["m"] for k in ("loose", "dense")]; even = got("table_smooth")["8"]["wide"]["passed"][3]
    pair("se3_later_less_earlier.png", [q / q[8:14, 33:41].mean() for q in m], 33.3, -7, [f"{w}: {r} to each square\nOdds of being found inside all four gates: {o['wide']['passed'][3]:.0%}" for o, w, r in zip(odds, ("Events lie loose", "Events lie dense"), (8, 32))],
         f"One random scatter each, same start and wait. Darker blue: longer arrows. Dashed: the straight path. For the smooth wave the odds are {even:.0%}.")


def shares():
    data = {**got("gates_main"), **got("gates_big")}; fine = got("gates_smooth"); fig, ax = plt.subplots(figsize=(9.5, 6)); rng = np.random.default_rng(0)
    for rho, color, move in ((8, "#8bbcf2", -.09), (32, "#257de0", 0), (128, "#0b2f5e", .09)):
        at = [(i, data[f"{h},{rho}"]["single"]) for i, h in enumerate((4, 8, 16)) if f"{h},{rho}" in data]
        for i, y in at: ax.plot(i + move + rng.uniform(-.03, .03, len(y)), y, "o", color=color, ms=5, alpha=.55, mec="none")
        ax.plot([i + move for i, _ in at], [np.mean(y) for _, y in at], "-", color=color, lw=2.2); i, y = at[-1]; ax.text(i + move + .07, np.mean(y), f"{rho} events to each square", va="center", fontsize=11.5)
    ax.plot([0, 1, 2], [fine["tiles"][k] for k in ("4", "8", "16")], "--s", color=RUST, lw=2, ms=7); ax.text(2.07, fine["tiles"]["16"], "Square tiles", va="center", fontsize=11.5)
    ax.plot([0, 1], [data["4,32"]["average"], data["8,128"]["average"]], "x", color=INK, ms=10, mew=2); ax.text(1.07, data["8,128"]["average"] - .01, "Arrows averaged over scatters", va="center", fontsize=11.5)
    ax.set_xticks([0, 1, 2], ["10\n16 tile steps", "41\n64 tile steps", "165\n256 tile steps"]); ax.set_xlim(-.3, 2.75); ax.set_ylim(0, 1); ax.set_yticks([0, .25, .5, .75, 1], ["0", "25%", "50%", "75%", "100%"]); ax.grid(axis="y", color="#e7e7e7"); ax.set_axisbelow(True)
    for k in ("top", "right"): ax.spines[k].set_visible(False)
    ax.set_xlabel("How long the clock waits, in radians of its arrow (the start widens with it)"); ax.set_title("Share of the whole from paths that miss a gate. Each dot is one scatter", loc="left", fontsize=13); fig.tight_layout(); save_small(fig, HERE / "se2_shares.png", dpi=110)


carried(); shares(); compared()
