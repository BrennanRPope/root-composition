"""Figures for the fuzzy-monogamy note. Every figure is saved as a 256-colour PNG (repo rule)."""
import itertools, json, math, random
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small as save_256

def save_small(fig, path, **kw):
    """This page's figures: dpi 130, closed once saved."""
    save_256(fig, path, **{"dpi": 130, **kw}); plt.close(fig)

BLUE, ORANGE, GREY, RED, GREEN = "#2a6fb0", "#e08a1e", "#9a9a9a", "#c0392b", "#2e8b57"

# ---------- Fig 1: sharp cut vs fuzzy cut on a small network ----------
# 3x3 interior grid; terminals A (left), B (top), C (right), O (bottom), unit weights.
P = {(i, j): (j, -i) for i in range(3) for j in range(3)}
term = {"A": (-1.3, -1), "B": (1, 1.3), "C": (3.3, -1), "O": (1, -3.3)}
E = []
for (i, j) in P:
    if j < 2: E.append(((i, j), (i, j + 1)))
    if i < 2: E.append(((i, j), (i + 1, j)))
for i in range(3): E.append(("A", (i, 0))); E.append(("C", (i, 2)))
for j in range(3): E.append(("B", (0, j))); E.append(("O", (2, j)))
nodes = list(P)
def configs(T, h):
    out = []
    for lab in itertools.product((1, -1), repeat=9):
        s = dict(zip(nodes, lab)); s.update({t: (1 if t in T else -1) for t in term})
        cut = sum(1 for u, v in E if s[u] != s[v]); out.append((cut, s))
    w = np.array([math.exp(-c / h) for c, _ in out]); return out, w / w.sum()
def pos(x): return term[x] if x in term else P[x]
fig, axes = plt.subplots(1, 3, figsize=(11, 3.9))
for ax, h, title in zip(axes, (0.05, 0.6, 1.5), ("h → 0: only the cheapest walls (min cut)", "h = 0.6: a few cuts share the weight", "h = 1.5: a blurred ensemble of walls")):
    out, w = configs({"A", "B"}, h)
    avg = {n: sum(wk * (s[n] > 0) for (_, s), wk in zip(out, w)) for n in nodes}
    for u, v in E:
        pu, pv = pos(u), pos(v)
        # probability the edge is cut
        pc = sum(wk for (_, s), wk in zip(out, w) if s[u] != s[v])
        ax.plot([pu[0], pv[0]], [pu[1], pv[1]], color=RED if pc > 0.02 else GREY, lw=0.8 + 5 * pc, alpha=0.35 + 0.65 * min(1, pc * 2) if pc > 0.02 else 0.6, zorder=1)
    for n in nodes:
        ax.scatter(*P[n], s=260, color=plt.cm.coolwarm(1 - avg[n]), edgecolor="k", zorder=2)
    for t, xy in term.items():
        ax.scatter(*xy, s=520, marker="s", color=BLUE if t in "AB" else ORANGE, edgecolor="k", zorder=2)
        ax.text(*xy, t, ha="center", va="center", color="white", fontsize=12, weight="bold", zorder=3)
    ax.set_title(title, fontsize=10); ax.set_aspect("equal"); ax.axis("off")
fig.suptitle("Fig 1. The entropy S(AB): A and B labelled one way, C and O the other. Red edges are cut; thicker = cut more often.\nAt h → 0 only the cheapest wall counts; for h > 0 every wall counts, weighted by exp(−length/h).", fontsize=10)
save_small(fig, "figures/fig1_sharp_vs_fuzzy.png", bbox_inches="tight")

# ---------- Fig 2: the four copies ----------
even = [(1,1,1,1),(1,1,-1,-1),(1,-1,1,-1),(1,-1,-1,1)]
odd = [(1,1,1,-1),(1,1,-1,1),(1,-1,1,1),(-1,1,1,1)]
flip = [r if c < 3 else tuple(-x for x in r) for c, r in enumerate(even)]
fig, axes = plt.subplots(1, 3, figsize=(11, 3.6))
for ax, M, t in zip(axes, (even, flip, odd), ("left side: Z(++++)Z(++−−)Z(+−+−)Z(+−−+)", "flip every spin of copy 4 (a symmetry)", "right side: Z(+++−)Z(++−+)Z(+−++)Z(−+++)")):
    M = np.array(M)
    ax.imshow(M, cmap=matplotlib.colors.ListedColormap([ORANGE, BLUE]), vmin=-1, vmax=1)
    for r in range(4):
        for c in range(4): ax.text(c, r, "+" if M[r, c] > 0 else "−", ha="center", va="center", color="white", fontsize=16, weight="bold")
    ax.set_xticks(range(4)); ax.set_xticklabels(["A", "B", "C", "O"]); ax.set_yticks(range(4)); ax.set_yticklabels([f"copy {i+1}" for i in range(4)])
    ax.set_title(t, fontsize=9)
axes[1].set_xlabel("columns now read v₁, v₂, v₃, −v₄", fontsize=9); axes[2].set_xlabel("columns read v₁, v₂, v₃, +v₄", fontsize=9)
fig.suptitle("Fig 2. Four independent copies turn each product of four partition functions into one partition function.\nThe two sides then differ only in whether terminal O is pinned at +v₄ or −v₄.", fontsize=10, y=1.08)
save_small(fig, "figures/fig2_four_copies.png", bbox_inches="tight")

# ---------- Fig 3: rotated site and the parity lean ----------
sig = list(itertools.product((1, -1), repeat=4))
V = np.array(odd)
alpha = [tuple(int(V[i] @ np.array(s)) // 2 for i in range(4)) for s in sig]
fig, axes = plt.subplots(1, 2, figsize=(11, 4))
ax = axes[0]
evens = sorted(a for a in alpha if all(abs(x) == 1 for x in a)); axs = sorted(a for a in alpha if a not in evens)
ax.axis("off")
ax.text(0, 1.0, "The 16 four-copy spins in the rotated frame (α₁, α₂, α₃, α₄):", fontsize=10, weight="bold", transform=ax.transAxes)
ax.text(0, 0.9, "8 sign vectors with α₁α₂α₃α₄ = +1:", fontsize=10, color=BLUE, transform=ax.transAxes)
for k, a in enumerate(evens):
    ax.text(0.03 + 0.48 * (k % 2), 0.8 - 0.07 * (k // 2), str(tuple(a)).replace("-", "−"), family="monospace", fontsize=10, transform=ax.transAxes)
ax.text(0, 0.47, "8 points ±2eᵢ on the axes:", fontsize=10, color=ORANGE, transform=ax.transAxes)
for k, a in enumerate(axs):
    ax.text(0.03 + 0.48 * (k % 2), 0.37 - 0.07 * (k // 2), str(tuple(a)).replace("-", "−"), family="monospace", fontsize=10, transform=ax.transAxes)
ax.text(0, 0.02, "Every average of a product of α's over these 16 points is ≥ 0\n(proved in Lean for all exponents).", fontsize=9.5, transform=ax.transAxes)
ax = axes[1]
pushes = np.linspace(0, 2, 60)
for f, col in ((0.0, GREY), (0.3, GREEN), (1.0, BLUE)):
    m = []
    for p in pushes:
        w = np.array([math.exp(p * a[0] + p * a[1] + f * a[2]) for a in alpha]); m.append(sum(wk * a[3] for wk, a in zip(w, alpha)) / w.sum())
    ax.plot(pushes, m, color=col, lw=2, label=f"push on α₁, α₂ = x, on α₃ = {f}")
ax.axhline(0, color="k", lw=0.6); ax.set_xlabel("push strength x"); ax.set_ylabel("average of α₄ on one site")
ax.set_title("A, B, C push α₁, α₂, α₃ up; the parity rule\nα₄ = α₁α₂α₃ makes α₄ lean up, never down", fontsize=10); ax.legend(fontsize=8)
fig.suptitle("Fig 3. The rotation (Ellis–Monroe–Newman 1976). After it, O's pin is a push on α₄ alone,\nand the question is only whether α₄ leans up.", fontsize=10, y=1.06)
save_small(fig, "figures/fig3_rotation.png", bbox_inches="tight")

# ---------- Fig 4: evidence and the edge of the result ----------
rng = random.Random(11)
def Zf(nint, edges, pins, h):
    vals = []
    for lab in itertools.product((1, -1), repeat=nint):
        s = list(pins) + list(lab); vals.append(-sum(w for u, v, w in edges if s[u] != s[v]) / h)
    vals = np.array(vals); m = vals.max(); return m + math.log(np.exp(vals - m).sum())
hs, Ds = [], []
for t in range(250):
    nint = rng.randint(1, 6); Vn = 4 + nint
    edges = [(u, v, rng.uniform(0.05, 3)) for u in range(Vn) for v in range(u + 1, Vn) if not (u < 4 and v < 4) and rng.random() < 0.6]
    h = 10 ** rng.uniform(-1, 1.3)
    D = sum(Zf(nint, edges, p, h) for p in odd) - sum(Zf(nint, edges, p, h) for p in even)
    hs.append(h); Ds.append(h * D)  # = -I3
fig, axes = plt.subplots(1, 2, figsize=(11, 4))
ax = axes[0]; Ds = np.array(Ds)
ax.scatter(hs, np.where(Ds > 1e-12, Ds, 1e-12), s=12, color=BLUE)
ax.set_xscale("log"); ax.set_yscale("log"); ax.set_xlabel("softness h"); ax.set_ylabel("−I₃ (monogamy margin)")
ax.set_title("250 random networks: the margin is never negative\n(points at the floor are networks where it is exactly 0)", fontsize=10)
R = json.load(open("../results3.json"))["K12b"]
ax = axes[1]
ax.bar(["2 states\n(Ising)", "3 states\n(Potts)"], [R["I3_q2"], R["I3_q3"]], color=[BLUE, RED])
ax.axhline(0, color="k", lw=0.8); ax.set_ylabel("I₃ (monogamy needs ≤ 0)")
ax.set_title("Same network, same weights: with 3 states per site\nmonogamy fails (higher Rényi analogue)", fontsize=10)
fig.suptitle("Fig 4. Where the result holds and where it stops.", fontsize=11, y=1.05)
save_small(fig, "figures/fig4_evidence_and_edge.png", bbox_inches="tight")
print("ok")
