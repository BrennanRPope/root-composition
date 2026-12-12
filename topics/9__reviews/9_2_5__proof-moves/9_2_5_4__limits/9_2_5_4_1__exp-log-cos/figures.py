"""Pictures for 9.2.5.4.1, exp, log and cos as numbers. Run: python3 figures.py (needs matplotlib).

exp-log-cos.png: each function drawn from the Lean definitions in Lean_9_2_5_4_1__ExpLogCos.lean, computed here with
exact fractions. Shaded: the bracket at step 0 (lower cut to upper cut); line: the bracket at step 3, which already
sits on the curve at this scale. The true curve (from Python's math module) is dotted for comparison.
"""
import math
from fractions import Fraction as F
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"
OUT.mkdir(exist_ok=True)
GOLD, RED, GREEN, GREY = "#c99a06", "#c0392b", "#1e8449", "#9aa0a6"

def ceil_nat(q):
    return max(0, math.ceil(q))

def alt(a, n):
    return sum((-1) ** k * a(k) for k in range(n))

def exp_term(x, k):
    t = F(1)
    for j in range(k):
        t = t * x / (j + 1)
    return t

def exp_start(x):
    return ceil_nat(2 * x) + 2

def exp_cuts(x, n):
    x = F(x)
    if x >= 0:
        m = n + exp_start(x)
        s = sum(exp_term(x, k) for k in range(m))
        return s, s + 2 * exp_term(x, m)
    y = -x
    K = exp_start(y)
    a = lambda k: exp_term(y, k)
    return alt(a, 2 * K + 2 * n), alt(a, 2 * K + 2 * n + 1)

def log_cuts(x, n):
    x = F(x)
    a = lambda k: x ** (k + 1) / (k + 1)
    return alt(a, 2 * n), alt(a, 2 * n + 1)

def cos_term(t, k):
    c = F(1)
    for j in range(k):
        c = c * t * t / ((2 * j + 1) * (2 * j + 2))
    return c

def cos_cuts(t, n):
    t = F(t)
    K = ceil_nat(t * t)
    a = lambda k: cos_term(t, k)
    return alt(a, 2 * K + 2 * n), alt(a, 2 * K + 2 * n + 1)

def grid(lo, hi, steps):
    return [F(lo) + (F(hi) - F(lo)) * i / steps for i in range(steps + 1)]

panels = [
    ("exp x, every fraction x", exp_cuts, grid(-3, 2, 50), math.exp, (-0.5, 8)),
    ("log(1 + x), 0 ≤ x ≤ 1", log_cuts, grid(0, 1, 40), lambda x: math.log1p(x), (-0.1, 1.1)),
    ("cos t, every fraction t", cos_cuts, grid(-5, 5, 60), math.cos, (-1.6, 1.6)),
]
fig, axes = plt.subplots(1, 3, figsize=(15, 4.6))
for ax, (title, cuts, xs, true, ylim) in zip(axes, panels):
    fx = [float(x) for x in xs]
    lo0 = [float(cuts(x, 0)[0]) for x in xs]
    hi0 = [float(cuts(x, 0)[1]) for x in xs]
    ax.fill_between(fx, lo0, hi0, color=GOLD, alpha=0.35, label="bracket at step 0")
    ax.plot(fx, [float(cuts(x, 3)[0]) for x in xs], color=GREEN, lw=1.5, label="lower cut, step 3")
    ax.plot(fx, [float(cuts(x, 3)[1]) for x in xs], color=RED, lw=1, ls="--", label="upper cut, step 3")
    ax.plot(fx, [true(v) for v in fx], ":", color="black", lw=1, label="the function")
    ax.set_ylim(*ylim); ax.set_title(title); ax.legend(fontsize=7, loc="best")
fig.tight_layout()
fig.savefig(OUT / "exp-log-cos.png", dpi=110)
print("wrote figures/exp-log-cos.png")
for name, cuts, x in [("exp 1", exp_cuts, 1), ("exp -1", exp_cuts, -1), ("log 1.5", log_cuts, F(1, 2)),
                      ("cos 1", cos_cuts, 1), ("cos 3", cos_cuts, 3)]:
    lo, hi = cuts(x, 3)
    print(f"{name}: step 3 bracket [{float(lo):.8f}, {float(hi):.8f}]")
