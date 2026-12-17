"""The one-time pad on dial k mod p, and where it leaks (Dec 17, 2026).

Checks: the slope view turns a ∘ₖ b into multiplication mod p; the wall a = −1/k absorbs every key; every other
message is spread evenly; the leak over all p messages is the binary entropy of 1/p. Draws secret_wall.png.
"""
import io
from collections import Counter
from math import log2

p, k = 7, 1
inv = lambda x: pow(x, p - 2, p)
op = lambda a, b: (a + b + k * a * b) % p
wall = (-inv(k)) % p
slope = lambda a: (1 + k * a) % p
keys = [x for x in range(p) if x != wall]

assert all(slope(op(a, b)) == slope(a) * slope(b) % p for a in range(p) for b in range(p))
print("1. slope view: a ∘ b maps to slope(a)·slope(b) mod p: pass")
assert all(op(wall, b) == wall for b in range(p))
assert all(len({op(m, key) for m in range(p)}) == p for key in keys)
print(f"2. wall {wall} absorbs every key; every other key can be undone: pass")
for m in range(p):
    c = Counter(op(m, key) for key in keys)
    spread = sorted(c.items())
    print(f"   message {m}{' (wall)' if m == wall else ''}: cipher counts {spread}")
leak = log2(p) - (p - 1) / p * log2(p - 1)
h = -(1 / p) * log2(1 / p) - (1 - 1 / p) * log2(1 - 1 / p)
assert abs(leak - h) < 1e-12
print(f"3. leak with messages spread over all {p} values: {leak:.3f} bits = binary entropy of 1/p: pass")

try:
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from PIL import Image
except ImportError:
    print("figure skipped (matplotlib or Pillow missing)")
else:
    def save_small(fig, path, **kw):
        """Save a figure as a 256-colour palette PNG (the repo's figure rule)."""
        buf = io.BytesIO()
        fig.savefig(buf, format="png", **kw)
        Image.open(buf).convert("RGB").quantize(256).save(path, optimize=True)

    fig, ax = plt.subplots(1, 3, figsize=(13, 4.2))
    T = [[op(a, b) for b in range(p)] for a in range(p)]
    ax[0].imshow(T, cmap="viridis")
    for a in range(p):
        for b in range(p):
            ax[0].text(b, a, T[a][b], ha="center", va="center", color="w" if T[a][b] < 4 else "k")
    ax[0].set_title(f"a ∘ b = a + b + ab  (mod {p})\nrow and column {wall} (the wall) never change", fontsize=10)
    ax[0].set_xlabel("key b")
    ax[0].set_ylabel("message a")
    for m, colr, axi, lab in [(2, "tab:blue", ax[1], "message 2"), (wall, "tab:red", ax[2], f"message {wall} (the wall)")]:
        counts = [sum(op(m, key) == c for key in keys) for c in range(p)]
        axi.bar(range(p), counts, color=colr)
        axi.set_xticks(range(p))
        axi.set_ylim(0, 6.5)
        axi.set_title(f"{lab}: what an eavesdropper sees\nover all {len(keys)} usable keys", fontsize=10)
        axi.set_xlabel("cipher value")
    ax[1].set_ylabel("number of keys giving it")
    fig.tight_layout()
    save_small(fig, "secret_wall.png", dpi=110)
    print("figure: secret_wall.png")
