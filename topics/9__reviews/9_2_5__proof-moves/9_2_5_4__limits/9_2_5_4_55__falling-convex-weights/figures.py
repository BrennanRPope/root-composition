"""Figure for page 9.2.5.4.55: falling, convex weights on a turning arrow.

Left: arrows 1, z, z², … laid end to end, and the straight line from the start to each stop. Right: weights that fall and
bend up, with the bend at each step. The printout checks the identity with exact fractions at three turns and several
weights, one of them not convex (the identity still holds; the total goes negative).
Run from this folder: python3 figures.py
"""
from fractions import Fraction as Q
import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))


def turn(u, v): return (u[0]*v[0] - u[1]*v[1], u[0]*v[1] + u[1]*v[0])


def both_sides(z, h, N):
    """The weighted total of shadows, and the bends times squared lengths plus the end term, from their definitions."""
    powers = [(Q(1), Q(0))]
    for _ in range(N): powers.append(turn(powers[-1], z))
    S = [(Q(0), Q(0))]
    for p in powers: S.append((S[-1][0] + p[0], S[-1][1] + p[1]))
    size = lambda w: w[0]**2 + w[1]**2
    total = h(0) + 2*sum(h(j)*powers[j][0] for j in range(1, N + 1))
    bends = sum((h(j) - 2*h(j + 1) + h(j + 2))*size(S[j + 1]) for j in range(N))
    end = (h(N) - h(N + 1))*size(S[N]) + h(N)*(1 + 2*turn(z, S[N])[0])
    return total, bends + end


if __name__ == "__main__":
    turns = {"3-4-5": (Q(3, 5), Q(4, 5)), "5-12-13": (Q(-5, 13), Q(12, 13)), "half turn": (Q(-1), Q(0))}
    N = 12
    weights = {"(12 - j)^2, then 0": lambda j: Q(max(N - j, 0)**2), "12 - j, then 0": lambda j: Q(max(N - j, 0)),
               "144 - j^2, then 0 (bends down)": lambda j: Q(max(N*N - j*j, 0)), "1/(j + 1), not ending at 0": lambda j: Q(1, j + 1)}
    for name, h in weights.items():
        sides = [both_sides(z, h, N) for z in turns.values()]
        print("%-32s identity exact: %s  totals: %s" % (name, all(a == b for a, b in sides), "  ".join("%.3f" % a for a, _ in sides)))

    import matplotlib; matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from figure_save import save_small
    INK, SOFT, BLUE, ORANGE = "#191919", "#666666", "#257de0", "#d9622b"
    plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10.5, "text.color": INK, "axes.labelcolor": SOFT, "xtick.color": SOFT, "ytick.color": SOFT, "axes.edgecolor": "#bbbbbb"})
    fig, (left, right) = plt.subplots(1, 2, figsize=(11, 4.7), facecolor="white")
    z = complex(0.8, 0.6); stops = [0j]
    for j in range(6): stops.append(stops[-1] + z**j)
    for j in range(6):
        left.annotate("", (stops[j + 1].real, stops[j + 1].imag), (stops[j].real, stops[j].imag), arrowprops=dict(arrowstyle="-|>", color=BLUE, lw=2, shrinkA=0, shrinkB=0))
        left.plot([0, stops[j + 1].real], [0, stops[j + 1].imag], color=ORANGE, lw=1.2, alpha=0.9)
    left.plot([0], [0], "o", color=INK, ms=6); left.text(-0.12, -0.05, "start", ha="right", va="center")
    left.text(1.75, 0.18, "each arrow is the last one, turned", color=INK); left.text(-2.05, 1.6, "orange: from the\nstart to each stop", color=INK)
    left.set_xlim(-2.1, 4.4); left.set_ylim(-0.5, 3.7); left.set_aspect("equal"); left.axis("off")
    left.set_title("The arrows laid end to end. A squared length\nis never negative", loc="left", fontsize=12)
    h = [1, 0.5, 0.24, 0.09, 0, 0]
    right.plot(range(5), h[:5], "-o", color=BLUE, lw=2, ms=8, mec="white", mew=2)
    for j in range(3):
        right.plot([j, j + 2], [h[j], h[j + 2]], color=ORANGE, lw=1.2); right.plot([j + 1]*2, [h[j + 1], (h[j] + h[j + 2])/2], color=ORANGE, lw=3)
    right.text(1.7, 0.62, "each weight sits below the line\njoining its neighbors: a bend up", color=INK)
    right.set_xticks(range(5)); right.set_xlabel("number of turns, j"); right.set_ylabel("weight"); right.set_ylim(-0.03, 1.08); right.spines[["top", "right"]].set_visible(False)
    right.set_title("The weights fall to 0 and bend up", loc="left", fontsize=12)
    fig.tight_layout(w_pad=3); save_small(fig, "figures/falling-convex-weights.png", dpi=130)
