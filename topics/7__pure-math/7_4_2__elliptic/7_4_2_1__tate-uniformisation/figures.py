"""Figure for page 7.4.2.1 (Tate's uniformisation). Run: python3 figures.py  (writes figures/tate_picture.png)"""
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

q = 0.35 * np.exp(0.5j)          # a sample Tate parameter, |q| < 1
fig, ax = plt.subplots(1, 3, figsize=(12, 4.2))
t = np.linspace(0, 2*np.pi, 400)

# 1. slopes multiply: the circle operation on dial 1 is u, v -> uv
a = ax[0]
a.plot(np.cos(t), np.sin(t), color="0.6", lw=1)
u, v = 0.8*np.exp(0.6j), 0.9*np.exp(1.3j)
for z, name, c in [(u, "u", "tab:blue"), (v, "v", "tab:orange"), (u*v, "uv", "tab:green")]:
    a.plot([0, z.real], [0, z.imag], color=c, lw=2); a.plot(z.real, z.imag, "o", color=c)
    a.annotate(name, (z.real, z.imag), textcoords="offset points", xytext=(6, 4), fontsize=12, color=c)
a.set_title("1. The operation on dial 1:\nslopes multiply (turns add, sizes multiply)", fontsize=10)
a.set_aspect("equal"); a.set_xlim(-1.2, 1.2); a.set_ylim(-1.2, 1.2); a.axis("off")

# 2. the helix lift: log turns multiplying into adding; q^Z becomes a lattice of shifts
#    (drawn as size log|u| across and turn arg(u) in whole turns up)
a = ax[1]
L = np.log(q)
P = lambda z: (z.real, z.imag/(2*np.pi))
for m in range(-1, 3):
    for n in range(-2, 3):
        x, y = P(m*2j*np.pi + n*L)
        a.plot(x, y, "o", color="0.3", ms=4)
corner = [P(c) for c in [0, L, L + 2j*np.pi, 2j*np.pi, 0]]
a.fill([c[0] for c in corner], [c[1] for c in corner], color="tab:purple", alpha=0.25)
a.annotate("log q", P(L), textcoords="offset points", xytext=(-10, -14), fontsize=10)
a.annotate("one full turn", P(2j*np.pi), textcoords="offset points", xytext=(4, 4), fontsize=10)
a.set_xlabel("size: log|u|"); a.set_ylabel("turn: arg u (whole turns)")
a.set_title("2. The helix lift (log u): multiplying is adding;\nthe shaded cell is one copy of the torus", fontsize=10)
a.set_aspect("equal")

# 3. the annulus |q| <= |u| <= 1 with its two edges glued by u -> qu: a torus, the curve E_q
a = ax[2]
r = abs(q)
rr = np.linspace(r, 1, 30)
T, RR = np.meshgrid(t, rr)
a.contourf(RR*np.cos(T), RR*np.sin(T), np.ones_like(T), colors=["tab:purple"], alpha=0.2)
a.plot(np.cos(t), np.sin(t), color="tab:red", lw=2); a.plot(r*np.cos(t), r*np.sin(t), color="tab:red", lw=2)
for ang in np.linspace(0, 2*np.pi, 7)[:-1]:
    z = np.exp(1j*ang); w = q*z
    a.annotate("", xy=(w.real, w.imag), xytext=(z.real, z.imag),
               arrowprops=dict(arrowstyle="->", color="tab:red", lw=1))
a.set_title("3. Keep one ring |q| ≤ |u| ≤ 1 and glue its edges\nby u → qu: a torus, the Tate curve", fontsize=10)
a.set_aspect("equal"); a.set_xlim(-1.2, 1.2); a.set_ylim(-1.2, 1.2); a.axis("off")

plt.tight_layout()
plt.savefig("figures/tate_picture.png", dpi=90)
