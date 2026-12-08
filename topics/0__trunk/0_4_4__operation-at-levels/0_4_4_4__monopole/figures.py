#!/usr/bin/env python3
"""Pictures for 0.4.4.4 (our own drawings, matplotlib only)."""
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

rng = np.random.default_rng(4)


def cd(x, y):
    """Cayley-Dickson product, repo convention: (a, b)(c, d) = (ac - conj(d) b, d a + b conj(c))."""
    n = len(x)
    if n == 1:
        return x * y
    h = n // 2
    a, b, c, d = x[:h], x[h:], y[:h], y[h:]
    conj = lambda v: np.concatenate([v[:1], -v[1:]])
    return np.concatenate([cd(a, c) - cd(conj(d), b), cd(d, a) + cd(b, conj(c))])


def e(i):
    v = np.zeros(8); v[i] = 1.0; return v


def assoc(x, y, z):
    return cd(cd(x, y), z) - cd(x, cd(y, z))


# 1. The volume rule on span(e1, e2, e4), and the Harvey-Lawson circle on all of space.
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.4))
dets, gaps = [], []
for _ in range(200):
    a, b, c = (rng.normal(size=3) for _ in range(3))
    X, Y, Z = (v[0] * e(1) + v[1] * e(2) + v[2] * e(4) for v in (a, b, c))
    dets.append(np.linalg.det(np.array([a, b, c]))); gaps.append(assoc(X, Y, Z)[7])
ax1.scatter(dets, gaps, s=10, color="#2a6db0", label="span(e1, e2, e4): gap's e7 part")
t = np.linspace(min(dets), max(dets), 2)
ax1.plot(t, 2 * t, color="#a33", lw=1, label="2 × volume (Q = 2 e7)")
qd = []
for _ in range(60):
    a, b, c = (rng.normal(size=3) for _ in range(3))
    X, Y, Z = (v[0] * e(1) + v[1] * e(2) + v[2] * e(3) for v in (a, b, c))
    qd.append((np.linalg.det(np.array([a, b, c])), np.linalg.norm(assoc(X, Y, Z))))
ax1.scatter(*zip(*qd), s=10, color="#999", label="quaternion plane: always 0")
ax1.set_xlabel("volume det(a, b, c) of the three steps"); ax1.set_ylabel("grouping gap")
ax1.set_title("Octonions: gap = volume × fixed charge"); ax1.legend(fontsize=8)
th = np.linspace(0, 2 * np.pi, 200)
ax2.plot(np.cos(th), np.sin(th), color="#a33", lw=1)
for _ in range(300):
    X, Y, Z = (np.concatenate([[0], rng.normal(size=7)]) for _ in range(3))
    M = np.array([X, Y, Z]); vol = np.sqrt(np.linalg.det(M @ M.T))
    phi = X @ cd(Y, Z); g = np.linalg.norm(assoc(X, Y, Z)) / 2
    ax2.scatter(abs(phi) / vol, g / vol, s=6, color="#2a6db0")
ax2.set_aspect("equal"); ax2.set_xlim(0, 1.1); ax2.set_ylim(0, 1.1)
ax2.set_xlabel("|φ(x, y, z)| / volume  (the grouped part)"); ax2.set_ylabel("|gap| / (2 × volume)  (the charge)")
ax2.set_title("Any three directions: φ² + |gap|²/4 = volume²")
fig.tight_layout(); fig.savefig("figures/volume_rule.png", dpi=130); plt.close(fig)

# 2. Where the charge sits: outside space (octonions) or inside it (3 parts, with bald spots).
fig = plt.figure(figsize=(10.5, 4.8))
ax = fig.add_subplot(1, 2, 1); ax.axis("off"); ax.set_xlim(0, 10); ax.set_ylim(0, 8)
ax.add_patch(plt.Polygon([[1, 1.5], [7, 1.5], [9, 4], [3, 4]], fc="#cfe3f7", ec="#333"))
ax.text(5, 2.6, "space: span(e1, e2, e4)", ha="center", fontsize=10)
ax.annotate("", xy=(5, 7.3), xytext=(5, 3.2), arrowprops=dict(arrowstyle="->", lw=2.5, color="#a33"))
ax.text(5.3, 6.6, "charge Q = 2 e7\n(an eighth direction)", fontsize=10, color="#a33")
ax.text(5, 0.6, "every rotation of space (G2 ⊃ so(3)) leaves Q fixed:\nno direction in space is picked, no bald spot",
        ha="center", fontsize=9)
ax.set_title("Octonions: the charge points outside space")
ax3 = fig.add_subplot(1, 2, 2, projection="3d")
u, v = np.meshgrid(np.linspace(0, 2 * np.pi, 24), np.linspace(0.05, np.pi - 0.05, 12))
x, y, z = np.cos(u) * np.sin(v), np.sin(u) * np.sin(v), np.cos(v)
ax3.plot_surface(x, y, z, color="#cfe3f7", alpha=0.25, linewidth=0)
Q = np.array([0, 0, -8.0])
P = np.stack([x.ravel(), y.ravel(), z.ravel()], 1)[::3]
F = np.cross(Q, P) / 40
ax3.quiver(P[:, 0], P[:, 1], P[:, 2], F[:, 0], F[:, 1], F[:, 2], color="#2a6db0", length=1, linewidth=0.8)
ax3.scatter([0, 0], [0, 0], [1, -1], color="#a33", s=40)
ax3.text(0, 0, 1.25, "bald spot", color="#a33"); ax3.text(0.35, 0, -1.05, "bald spot", color="#a33")
ax3.quiver(0, 0, -1.1, 0, 0, -0.5, color="#a33", linewidth=2)
ax3.text(0.15, 0, -1.6, "Q_J = −8 e3", color="#a33", fontsize=9)
ax3.set_axis_off(); ax3.set_title("3 parts: the charge lies in space, the stirring field\nx ↦ Q_J × x vanishes at its two poles")
fig.tight_layout(); fig.savefig("figures/where_the_charge_sits.png", dpi=130); plt.close(fig)

# 3. Sizes 1 to 8: what the best table of each size keeps.
props = ["groups fully", "groups two at a time", "no zero divisors", "size multiplies", "unit shell is a sphere",
         "carries a charge"]
sizes = ["1", "2", "3", "4", "5", "6", "7", "8"]
# 1 keeps, 0 loses, 0.5 partial (the 7-part cross product has no unit; charge needs no unit there)
grid = np.array([
    [1, 1, 1, 1, 0, 0, 0, 0],
    [1, 1, 1, 1, 1, 1, 0.5, 1],
    [1, 1, 0, 1, 0, 0, 0, 1],
    [1, 1, 0.5, 1, 0.5, 0.5, 0.5, 1],
    [1, 1, 0, 1, 0, 0, 0, 1],
    [0, 0, 0.5, 0, 0.5, 0.5, 1, 1]])
notes = {(1, 6): "blocks only\n(6 + 1)", (3, 6): "blocks only", (3, 2): "flat", (3, 4): "flat", (3, 5): "flat",
         (5, 2): "off the best\ntable; picks\nan axis", (5, 4): "picks an\naxis", (5, 5): "picks an\naxis",
         (5, 6): "cross product,\nno unit"}
fig, ax = plt.subplots(figsize=(10.5, 4.6))
ax.imshow(grid, cmap=matplotlib.colors.ListedColormap(["#f7dcc4", "#f5efc0", "#cfe3f7"]), vmin=0, vmax=1, aspect="auto")
ax.set_xticks(range(8)); ax.set_xticklabels([s + (" ★" if s in "1248" else "") for s in sizes])
ax.set_yticks(range(len(props))); ax.set_yticklabels(props)
for i in range(len(props)):
    for j in range(8):
        txt = notes.get((i, j), {1: "yes", 0: "no", 0.5: "partly"}[grid[i, j]])
        ax.text(j, i, txt, ha="center", va="center", fontsize=7.5 if (i, j) in notes else 9)
ax.set_xlabel("parts in the table (★ = division sizes: the only sizes whose unit shell is a closed sphere S⁰, S¹, S³, S⁷)")
ax.set_title("The best-behaved table of each size, and what it keeps (blue) or loses")
fig.tight_layout(); fig.savefig("figures/sizes.png", dpi=130); plt.close(fig)

# 4. Losing a dimension (Hopf) versus lowering k (fading, no loss).
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.2))
ax1.axis("off"); ax1.set_xlim(0, 10); ax1.set_ylim(0, 6)
for x0, lab, sub in [(0.3, "S³", "unit quaternions q"), (4.0, "S²", "directions h(q) = q i q̄"),
                     (7.4, "S¹", "turns keeping one\ndirection: cos + n sin")]:
    ax1.add_patch(plt.Circle((x0 + 1.1, 3.6), 1.0, fc="#cfe3f7", ec="#333"))
    ax1.text(x0 + 1.1, 3.6, lab, ha="center", va="center", fontsize=16)
    ax1.text(x0 + 1.1, 1.9, sub, ha="center", va="top", fontsize=8.5)
ax1.annotate("", xy=(4.1, 3.6), xytext=(2.5, 3.6), arrowprops=dict(arrowstyle="->", lw=1.5))
ax1.text(3.3, 4.0, "forget the\nturn about i\n(a frame's\nown zero)", ha="center", fontsize=7.5, color="#a33")
ax1.annotate("", xy=(7.5, 3.6), xytext=(6.2, 3.6), arrowprops=dict(arrowstyle="->", lw=1.5))
ax1.text(6.85, 4.0, "pick one\ndirection", ha="center", fontsize=7.5, color="#a33")
ax1.set_title("Losing dimensions: the Hopf reading\n(the same form as symmetry breaking)")
k = np.linspace(0.02, 1, 100)
ax2.plot(k, k, label="commutator: k × [x, y]", color="#2a6db0")
ax2.plot(k, k ** 2, label="grouping gap (the charge): k² × [x, y, z]", color="#a33")
ax2.plot(k, np.minimum(1 / k, 6) / 6, "--", color="#555", label="unit shell radius 1/|k| (scaled, capped): stays a whole S⁷")
ax2.set_xlabel("dial k"); ax2.set_ylabel("size (relative)"); ax2.legend(fontsize=8)
ax2.set_title("Lowering k: structure fades, no dimension is lost")
fig.tight_layout(); fig.savefig("figures/losing_dimensions.png", dpi=130); plt.close(fig)
print("figures written")
