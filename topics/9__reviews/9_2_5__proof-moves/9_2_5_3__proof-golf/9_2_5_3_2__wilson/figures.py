"""Pictures for 9.2.5.3.2, proof golf hole three: Wilson's theorem. Run: python3 figures.py (needs matplotlib).

wilson_turn.png (p = 7)
  Left, the turn: the 7-cube's middle layers (7, 21, 35, 35, 21, 7) are in groups of 7, and each is the sum of two
  neighbouring layers of the 6-cube (1, 6, 15, 20, 15, 6, 1). So mod 7 each 6-cube layer is minus the one before,
  and with signs they all read 1.
  Right, the tally: (7 − 1)! = 720 is the 6th difference of x^6, a signed sum over the 6-cube's corners. Mod 7 each
  layer's term is 1 (sign and count by the turn, the power by Fermat) and the last corner is 0, so 720 is six ones:
  6, which is −1 mod 7 (720 = 7·103 − 1).
"""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from math import comb, factorial
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"
OUT.mkdir(exist_ok=True)
GREEN, GREY, BLUE, RED = "#1e8449", "#9aa0a6", "#2e86c1", "#c0392b"
P = 7
Q = P - 1

fig, (a1, a2) = plt.subplots(1, 2, figsize=(14, 5.6))

# Left: two rows of the triangle, the 7-cube's middle layers in groups of 7
for k in range(Q + 1):
    a1.text(k, 1, str(comb(Q, k)), ha="center", va="center", fontsize=15,
            bbox=dict(boxstyle="round", fc="white", ec=BLUE))
    sign = "+" if k % 2 == 0 else "−"
    a1.text(k, 0.55, f"{sign} → 1", ha="center", fontsize=11, color=GREEN)
for k in range(P + 1):
    x = k - 0.5
    mid = 0 < k < P
    a1.text(x, 2, str(comb(P, k)), ha="center", va="center", fontsize=15,
            bbox=dict(boxstyle="round", fc="#e8f6ec" if mid else "white", ec=GREEN if mid else GREY))
    if mid:
        a1.text(x, 2.45, f"7·{comb(P, k) // P}", ha="center", fontsize=10, color=GREEN)
        a1.plot([x, k - 1], [1.8, 1.2], color=GREY, lw=1)
        a1.plot([x, k], [1.8, 1.2], color=GREY, lw=1)
a1.text(-2.4, 2, "7-cube", fontsize=12, va="center")
a1.text(-2.4, 1, "6-cube", fontsize=12, va="center")
a1.set_xlim(-2.6, P); a1.set_ylim(0.3, 2.8); a1.axis("off")
a1.set_title("The turn: middle layers come in groups of 7,\nso the 6-cube's layers alternate ±1 mod 7", fontsize=13)

# Right: the tally
terms = [(-1) ** k * comb(Q, k) * (Q - k) ** Q for k in range(Q + 1)]
mods = [t % P for t in terms]
cols = [GREEN if m == 1 else GREY for m in mods]
a2.bar(range(Q + 1), [1 if m == 1 else 0.05 for m in mods], color=cols)
for k, (t, m) in enumerate(zip(terms, mods)):
    a2.text(k, 1.05 if m == 1 else 0.12, f"{m}", ha="center", fontsize=13)
    a2.text(k, -0.18, f"corner layer {k}", ha="center", fontsize=8, rotation=0)
a2.set_ylim(-0.3, 1.5); a2.set_yticks([]); a2.set_xticks([])
for s in ("top", "right", "left"):
    a2.spines[s].set_visible(False)
assert sum(terms) == factorial(Q)
a2.set_title(f"The tally: 6! = {factorial(Q)} = six 1s and a 0, mod 7\n6 ≡ −1, and indeed 720 = 7·103 − 1", fontsize=13)

fig.tight_layout()
fig.savefig(OUT / "wilson_turn.png", dpi=110)
print("wrote wilson_turn.png")
