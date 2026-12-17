# Dec 17, 2026 (Brennan: "secret information in game theory"). Checks with exact fractions, then draws bluffing_two_dials.png.
"""Hidden information in betting games, read through a ∘ₖ b = a + b + k·ab (exact fractions)."""
import io
from fractions import Fraction as F
from itertools import product
circ = lambda a, b, k: a + b + k * a * b
inv = lambda a, k: -a / (1 + k * a)
fs = [F(1, 4), F(1, 3), F(1, 2), F(2, 3), F(1), F(3, 2), F(2)]
for f, g in product(fs, fs):
    # 1. pot: two called bets of f then g (fractions of the pot at the time) grow the pot by slope on dial 2
    assert (1 + 2 * f) * (1 + 2 * g) == 1 + 2 * circ(f, g, 2)
    # bettor's total outlay, in starting-pot units, is the same dial-2 composite
    assert f + g * (1 + 2 * f) == circ(f, g, 2)
    # 3. caller defends each street at 1/(1+f): the chance of reaching showdown is 1/slope on dial 1
    assert 1 / ((1 + f) * (1 + g)) == 1 / (1 + circ(f, g, 1))
    # the two dials differ by exactly the corner term f·g
    assert circ(f, g, 2) - circ(f, g, 1) == f * g
for f in fs:
    # 2. bluff share that makes the caller indifferent: q(1+f) = (1-q)f, so q = f/(1+2f) = -(dial-2 inverse of f)
    q = f / (1 + 2 * f)
    assert q * (1 + f) == (1 - q) * f and q == -inv(f, 2)
    # break-even fold rate for a bluff risking f to win the pot: f/(1+f) = -(dial-1 inverse of f)
    assert f / (1 + f) == -inv(f, 1)
print("all checks pass")

import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
from PIL import Image
def save_small(fig, path, **kw):
    buf = io.BytesIO(); fig.savefig(buf, format="png", **kw)
    Image.open(buf).convert("RGB").quantize(256).save(path, optimize=True)
fig, ax = plt.subplots(1, 2, figsize=(11, 4.2))
n = range(0, 5)
ax[0].semilogy(n, [3**i for i in n], "o-", color="tab:red", label="pot size (dial 2: slope 1 + 2f = 3)")
ax[0].semilogy(n, [2**i for i in n], "o-", color="tab:blue", label="1 / chance caller reaches showdown\n(dial 1: slope 1 + f = 2)")
ax[0].fill_between(n, [2**i for i in n], [3**i for i in n], color="0.85")
ax[0].annotate("grey gap: the corner\nterm f·g each street", xy=(3, 15), xytext=(3.05, 2.2), fontsize=9, arrowprops=dict(arrowstyle="->", color="0.3"))
ax[0].set_xlabel("streets of pot-sized bets"); ax[0].set_xticks(list(n)); ax[0].legend(fontsize=8, loc="upper left")
ax[0].set_title("Same bets, two dials", fontsize=10)
x = [i / 50 for i in range(0, 301)]
ax[1].plot(x, [t / (1 + 2 * t) for t in x], color="tab:red", label="bluff share of betting range  f/(1+2f)\n(minus the dial-2 inverse of f)")
ax[1].plot(x, [t / (1 + t) for t in x], color="tab:blue", label="fold rate a bluff needs  f/(1+f)\n(minus the dial-1 inverse of f)")
ax[1].axhline(0.5, ls=":", color="0.4"); ax[1].text(4.2, 0.52, "bluff share never reaches 1/2", fontsize=8)
ax[1].set_xlabel("bet size f (fraction of the pot)"); ax[1].set_ylim(0, 1); ax[1].legend(fontsize=8, loc="lower right")
ax[1].set_title("One street: the hidden hand's best mix", fontsize=10)
fig.tight_layout(); save_small(fig, "bluffing_two_dials.png", dpi=110)
