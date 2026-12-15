"""Figure for page 9.2.5.4.44: rung 4 through Gamma, the bell weighed by powers.

M_m is the area under u^m·e^(−u²) from 0 out to infinity, half of Γ((m + 1)/2). Left: the bell weighed by u^m for
m = 0, …, 6. The middle panel: the completed square λ²·M_n − 2λ·M_(n+1) + M_(n+2), never below 0, for n = 4.
Right: the Wallis ratio w(n) at n = κ², squeezed between π and (1 + 1/κ)·π.
Run from this folder: python3 figures.py
"""
import math
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt


def M(m):
    return math.gamma((m + 1) / 2) / 2


def wallis(n):
    return 16 ** n * math.factorial(n) ** 4 / (n * math.factorial(2 * n) ** 2)


fig, ax = plt.subplots(1, 3, figsize=(13, 4.2))
u = [i / 100 for i in range(0, 401)]
for m in range(0, 7):
    ax[0].plot(u, [x ** m * math.exp(-x * x) for x in u], lw=1.2, label=f"m = {m}")
ax[0].set_xlabel("u"); ax[0].set_title("The bell weighed by powers, u^m·e^(−u²)"); ax[0].legend(fontsize=7)

n = 4
ls = [i / 50 for i in range(0, 201)]
q = [l * l * M(n) - 2 * l * M(n + 1) + M(n + 2) for l in ls]
ax[1].plot(ls, q, color="#1f4e79")
ax[1].axhline(0, color="#888888", lw=0.8)
ax[1].set_xlabel("λ"); ax[1].set_title("λ²·M₄ − 2λ·M₅ + M₆ never goes below 0")

ks = list(range(1, 9))
ax[2].plot(ks, [wallis(k * k) for k in ks], "o", color="#c0504d", label="w(κ²)")
ax[2].plot(ks, [math.pi for k in ks], "-", color="#4f9d69", label="π")
ax[2].plot(ks, [(1 + 1 / k) * math.pi for k in ks], "--", color="#1f4e79", label="(1 + 1/κ)·π")
ax[2].set_xlabel("κ"); ax[2].set_title("The squeeze at n = κ²"); ax[2].legend(fontsize=8)
fig.tight_layout()
fig.savefig("figures/half-gamma-steps.png", dpi=110)

for n in range(0, 6):
    lo = min(l * l * M(n) - 2 * l * M(n + 1) + M(n + 2) for l in [i / 100 for i in range(0, 1001)])
    print(f"n={n}  least of lambda^2 M_n - 2 lambda M_(n+1) + M_(n+2) over lambda in [0, 10]: {lo:.9f}  (>= 0: {lo >= 0})")
for N in range(0, 6):
    print(f"Gamma({N} + 1) = {math.gamma(N + 1):.6f}  N! = {math.factorial(N)}")
for n in range(0, 6):
    c = math.factorial(2 * n) / (4 ** n * math.factorial(n) ** 2)
    print(f"Gamma({n} + 1/2) = {math.gamma(n + 0.5):.9f}  c_n n! Gamma(1/2) = {c * math.factorial(n) * math.sqrt(math.pi):.9f}")
for k in range(1, 9):
    w = wallis(k * k)
    print(f"kappa={k}  pi <= w(kappa^2) = {w:.9f} <= (1 + 1/kappa) pi = {(1 + 1 / k) * math.pi:.9f}  {math.pi <= w <= (1 + 1 / k) * math.pi}")
