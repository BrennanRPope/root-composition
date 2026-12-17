"""Pictures for the Fermat quotient and the first Witt step (page 7.4.7).  Run: python3 figures.py  (writes figures/*.png)

Colour key: green = works (a prime dial, a whole carry), red = breaks (a dial that isn't prime), orange = Wieferich
bases (where q(a) is a multiple of p), grey = numbers p divides.
"""
import io, os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import ListedColormap
from PIL import Image

GREEN, ORANGE, RED, GREY = "#2e7d32", "#ef6c00", "#c62828", "#9e9e9e"
HERE = os.path.dirname(os.path.abspath(__file__))
os.makedirs(os.path.join(HERE, "figures"), exist_ok=True)

def save_small(fig, path, **kw):
    """Save a figure as a 256-colour palette PNG (the repo's figure rule)."""
    buf = io.BytesIO()
    fig.savefig(buf, format="png", **kw)
    Image.open(buf).convert("RGB").quantize(256).save(path, optimize=True)

isprime = lambda n: n >= 2 and all(n % d for d in range(2, int(n**0.5) + 1))
q = lambda p, a: (a**(p - 1) - 1)//p

# Figure 1: q(a) mod p for a = 0 .. p^2 - 1, laid out as a p-by-p grid (row = a div p, column = a mod p), p = 11.
p = 11
fig, ax = plt.subplots(figsize=(6.6, 6.2))
grid = [[None]*p for _ in range(p)]
for a in range(p*p):
    r, c = divmod(a, p)
    grid[r][c] = -1 if a % p == 0 else q(p, a) % p
cmap = ListedColormap([GREY] + [plt.cm.viridis(i/(p - 1)) for i in range(p)])
ax.imshow([[v + 1 for v in row] for row in grid], cmap=cmap, vmin=0, vmax=p)
for r in range(p):
    for c in range(p):
        v = grid[r][c]
        if v == 0:
            ax.add_patch(plt.Rectangle((c - 0.5, r - 0.5), 1, 1, fill=False, edgecolor=ORANGE, lw=3))
        if v >= 0:
            ax.text(c, r, str(v), ha="center", va="center", fontsize=8, color="white" if v < 6 else "black")
ax.set_xticks(range(p)); ax.set_yticks(range(p))
ax.set_xlabel("a mod 11"); ax.set_ylabel("a div 11  (a = 11 x row + column)")
ax.set_title("q(a) mod 11 for a < 121 (grey: 11 divides a). Multiplying a\n"
             "adds q(a) mod 11, and the whole number q composes on dial 11.\n"
             "Orange boxes: Wieferich bases, q(a) = 0 mod 11 (1, 3, 9, 27, 40, ...)", fontsize=10)
fig.tight_layout()
save_small(fig, os.path.join(HERE, "figures", "fig1_fermat_quotient.png"), dpi=110)
plt.close(fig)

# Figure 2: the Witt carry ((x+y)^n - x^n - y^n)/n: share of pairs x, y < 12 where it is a whole number, n = 2 .. 30.
ns = list(range(2, 31))
share = []
for n in ns:
    good = sum(((x + y)**n - x**n - y**n) % n == 0 for x in range(12) for y in range(12))
    share.append(good/144)
fig, ax = plt.subplots(figsize=(9.5, 3.6))
ax.bar(ns, share, color=[GREEN if isprime(n) else RED for n in ns])
ax.set_xticks(ns); ax.set_xlabel("n (the dial the carry is read on)")
ax.set_ylabel("share of x, y < 12\nwith a whole carry")
ax.set_ylim(0, 1.08)
ax.set_title("The one-units (1, x) multiply on every dial, but the Witt carry ((x + y)^n - x^n - y^n)/n is whole\n"
             "for every x, y only when n is prime (green). At n = 4: (1 + 1)^4 - 1 - 1 = 14, not a multiple of 4.",
             fontsize=10)
ax.spines[["right", "top"]].set_visible(False)
fig.tight_layout()
save_small(fig, os.path.join(HERE, "figures", "fig2_witt_carry.png"), dpi=110)
plt.close(fig)
print("wrote figures/fig1_fermat_quotient.png, figures/fig2_witt_carry.png")
