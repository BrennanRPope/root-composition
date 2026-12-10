"""Pictures for 9.2.5.2, the showcase. Run: python3 figures.py (needs matplotlib and numpy).

fta.png: the winding proof of the fundamental theorem of algebra for p(z) = z^3 - 2z + 2.
Top row: circles of shrinking radius in the z-plane, with the three roots marked.
Bottom row: each circle's image under p, with zero marked (red cross) and the number of times the image goes round
zero, counted by unwrapping the angle (the unwrap move). The count drops from 3 to 0, and it can only change
where a circle passes through a root, which is where its image passes through zero.

odd_squares.png: 1 + 3 + 5 + 7 = 4^2, each odd number an L-shaped layer.
pythagoras.png: four copies of the triangle with legs a, b inside the square of side a + b, and the tilted square.
"""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"
OUT.mkdir(exist_ok=True)


def p(z):
    return z ** 3 - 2 * z + 2


roots = np.roots([1, 0, -2, 2])
radii = [2.4, 1.4, 0.8, 0.3]
s = np.linspace(0, 2 * np.pi, 4000)
fig, axes = plt.subplots(2, len(radii), figsize=(13, 6.8))
counts = []
for ax, axw, r in zip(axes[0], axes[1], radii):
    z = r * np.exp(1j * s)
    w = p(z)
    turns = (np.unwrap(np.angle(w))[-1] - np.unwrap(np.angle(w))[0]) / (2 * np.pi)
    counts.append(round(turns))
    ax.plot(z.real, z.imag, color="#1f5fa8", lw=2)
    ax.plot(roots.real, roots.imag, "o", color="#c0392b", ms=7)
    ax.set_xlim(-2.7, 2.7); ax.set_ylim(-2.7, 2.7); ax.set_aspect("equal"); ax.set_xticks([]); ax.set_yticks([])
    ax.set_title(f"circle of radius {r}: {sum(abs(roots) < r)} roots inside", fontsize=10)
    axw.plot(w.real, w.imag, color="#1f5fa8", lw=1.5)
    axw.plot(0, 0, "x", color="#c0392b", ms=11, mew=3)
    m = max(4, 1.1 * np.abs(w).max())
    axw.set_xlim(-m, m); axw.set_ylim(-m, m); axw.set_aspect("equal"); axw.set_xticks([]); axw.set_yticks([])
    axw.set_title(f"its image goes round zero {round(turns)} times", fontsize=10)
axes[0][0].set_ylabel("z-plane (red dots: roots)", fontsize=10)
axes[1][0].set_ylabel("image under p (red cross: zero)", fontsize=10)
fig.suptitle("p(z) = z³ − 2z + 2: shrinking the circle, the turn count falls from 3 to 0, so the image crossed zero",
             fontsize=12)
fig.tight_layout()
fig.savefig(OUT / "fta.png", dpi=120)
plt.close(fig)

fig, ax = plt.subplots(figsize=(3.6, 3.6))
cols = ["#1f5fa8", "#3c8dbc", "#7fb3d5", "#a9cce3"]
for i in range(4):
    for x in range(i + 1):
        for y in range(i + 1):
            if x == i or y == i:
                ax.add_patch(plt.Rectangle((x, y), 0.95, 0.95, color=cols[i]))
ax.set_xlim(-0.2, 4.1); ax.set_ylim(-0.2, 4.1); ax.set_aspect("equal"); ax.axis("off")
ax.set_title("1 + 3 + 5 + 7 = 4²", fontsize=11)
fig.tight_layout(); fig.savefig(OUT / "odd_squares.png", dpi=120); plt.close(fig)

a, b = 3.0, 1.6
fig, ax = plt.subplots(figsize=(3.8, 3.8))
ax.add_patch(plt.Rectangle((0, 0), a + b, a + b, fill=False, lw=2))
tris = [[(0, 0), (a, 0), (0, b)], [(a, 0), (a + b, 0), (a + b, a)], [(a + b, a), (a + b, a + b), (b, a + b)],
        [(b, a + b), (0, a + b), (0, b)]]
for t in tris:
    ax.add_patch(plt.Polygon(t, color="#f9d9a8", ec="#b9770e"))
ax.add_patch(plt.Polygon([(a, 0), (a + b, a), (b, a + b), (0, b)], color="#cfe0f3", ec="#1f5fa8", lw=2))
ax.text((a + b) / 2, (a + b) / 2, "c²", ha="center", va="center", fontsize=14)
ax.text(a / 2, -0.25, "a", ha="center"); ax.text(a + b / 2, -0.25, "b", ha="center")
ax.set_xlim(-0.4, a + b + 0.3); ax.set_ylim(-0.5, a + b + 0.3); ax.set_aspect("equal"); ax.axis("off")
ax.set_title("each side of the middle square is the last one\nturned a quarter turn", fontsize=10)
fig.tight_layout(); fig.savefig(OUT / "pythagoras.png", dpi=120); plt.close(fig)

print("roots:", np.round(roots, 3), "| |roots|:", np.round(abs(roots), 3))
print("turn counts for radii", radii, ":", counts)
