"""Figures 38-40 for the Lee-Yang ends work (Dec 10): the race, the dot test, and the centres for small s.
fig40 reads small_s_centres_output.txt, so run small_s_centres.py first."""
import re, mpmath as mp, numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
from scipy.integrate import quad
from math import gamma, sin, pi
mp.mp.dps = 15
def G(s, p, a): return quad(lambda x: (1 - x**p)**a, 0, 1, weight='cos', wvar=s, limit=400)[0]
def g(z, p, a): return a*p*mp.exp((p - 1)*mp.log(z))*mp.exp((a - 1)*mp.log(1 - mp.exp(p*mp.log(z))))
def lap(f, s): return mp.quad(lambda y: f(y)*mp.exp(-s*y), [0, 0.5/s, 2/s, 8/s, mp.inf])

# fig38: the race
p = 3; S = np.linspace(2, 140, 2500)
fig, ax = plt.subplots(1, 2, figsize=(11, 4))
for i, a in enumerate([3, 4]):
    y = np.array([G(s, p, a) for s in S])*S**(a + 1)
    A = p**a*gamma(a + 1); B = a*gamma(p + 1)*abs(sin(pi*p/2))
    ax[i].plot(S, y, color='#2b6cb0', lw=1, label='the function (scaled)')
    ax[i].plot(S, -B*S**(a - p), color='#c05621', lw=2, label='steady push from the corner at x = 0')
    ax[i].fill_between(S, -B*S**(a - p) - A, -B*S**(a - p) + A, color='#c05621', alpha=0.08)
    ax[i].axhline(0, color='k', lw=0.6)
    ax[i].set_title(f"p = 3, a = {a}: " + ("the wave always crosses zero" if a <= p else "the push wins past s ≈ 80, crossings stop"))
    ax[i].set_xlabel('s'); ax[i].legend(loc='upper left', fontsize=8)
fig.suptitle('A race between the two ends: the far end makes a wave, the corner at x = 0 makes a steady push')
fig.tight_layout(); fig.savefig('figures/fig38-lee-yang-race.png', dpi=130); plt.close(fig)

# fig39: the dot test
fig, ax = plt.subplots(1, 3, figsize=(13, 4.6)); t = np.linspace(0, 2*np.pi, 400)
for i, (p, a, smax) in enumerate([(1.5, 1.5, 40), (3, 3, 40), (3, 4, 150)]):
    S = np.concatenate([np.geomspace(0.05, 1, 60), np.linspace(1.01, smax, 1500)])
    D = np.array([complex(lap(lambda y: g(1j*y, p, a), s)/lap(lambda y: g(1 + 1j*y, p, a), s)) for s in S])
    out = np.abs(D) > 1
    ax[i].plot(np.cos(t), np.sin(t), 'k', lw=1); ax[i].plot(D.real, D.imag, color='#2b6cb0', lw=1.2)
    ax[i].plot(D.real[out], D.imag[out], '.', color='#c05621', ms=3)
    ax[i].plot(D.real[0], D.imag[0], 'go', ms=5); ax[i].plot(D.real[-1], D.imag[-1], 'ks', ms=4)
    ax[i].set_aspect('equal'); ax[i].set_xlim(-1.5, 1.5); ax[i].set_ylim(-1.5, 1.5); ax[i].set_xticks([]); ax[i].set_yticks([])
    ax[i].set_title(f"p = {p}, a = {a}: farthest {np.abs(D).max():.2f}" + ("\n(a > p: leaves for good)" if a > p else ""))
fig.suptitle("The push as a dot, after dividing by the wave's radius. Green: small s (the dot rides the rim). "
             "Square: large s. Orange: outside.", fontsize=10)
fig.tight_layout(); fig.savefig('figures/fig39-lee-yang-dot.png', dpi=130); plt.close(fig)

# fig40: which centre works where
rows = [l for l in open('small_s_centres_output.txt') if l.strip().startswith('p =')]
P, d2, d3, d4 = [], [], [], []
for l in rows:
    n = [float(x) for x in re.findall(r'[\d.]+', l)]
    P.append(n[0]); d2.append(n[1]); d3.append(n[2]); d4.append(n[3])
fig, ax = plt.subplots(figsize=(7.5, 4.3))
ax.plot(P, d2, 'o-', color='#2b6cb0', label='two-end centre (past the first half-turn)')
ax.plot(P, d3, 's--', color='#999999', label='Gamma centre (the p = ∞ shape)')
ax.plot(P, d4, '^-', color='#c05621', label='corrected Gamma centre')
ax.axhline(1, color='k', lw=1); ax.text(P[0], 1.03, 'edge of the circle: below it the centre works', fontsize=8)
ax.set_xlabel('p (with a = p, the hardest case)'); ax.set_ylabel('farthest the ratio strays from 1')
ax.set_ylim(0, min(2.2, max(d2 + d3 + d4) + 0.1)); ax.legend(fontsize=8, loc='upper right')
ax.set_title('Every p has a centre that works, but no one centre works for every p')
fig.tight_layout(); fig.savefig('figures/fig40-lee-yang-centres.png', dpi=130); plt.close(fig)
print('wrote figures 38-40')
