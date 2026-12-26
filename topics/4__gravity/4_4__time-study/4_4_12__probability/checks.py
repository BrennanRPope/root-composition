"""DRAFT probability checks. Question: does keeping probability at exactly 1 supply the "balanced for every
observer" input the shape test (../4_4_3__shape) was missing? Units c = 1, linear order, wave along z, u = t - z."""
import itertools, json, numpy as np, sympy as sp
R = {}
def ok(name, cond, info=""):
    R[name] = {"pass": bool(cond), "info": info}; print(("PASS " if cond else "FAIL ") + name, info)
idx = [(a, b) for a in range(4) for b in range(a, 4)]
H = {ab: sp.Symbol(f"H{ab[0]}{ab[1]}") for ab in idx}
Hm = sp.Matrix(4, 4, lambda a, b: H[(min(a, b), max(a, b))]); k = [1, 0, 0, -1]; eta = sp.diag(-1, 1, 1, 1)
def Rm(a, b, c, d): return sp.Rational(1, 2)*(k[b]*k[c]*Hm[a, d] + k[a]*k[d]*Hm[b, c] - k[a]*k[c]*Hm[b, d] - k[b]*k[d]*Hm[a, c])
Ric = sp.Matrix(4, 4, lambda b, d: sum(eta[a, c]*Rm(a, b, c, d) for a in range(4) for c in range(4)))
Rs = sp.expand(sum(eta[a, b]*Ric[a, b] for a in range(4) for b in range(4)))
G = sp.expand(Ric - sp.Rational(1, 2)*eta*Rs)              # what rides along has energy-momentum T = G / 8 pi G_N

# The four riding-along pieces (../4_4_3__shape D2) in plain coordinates:
a_ = -(H[(1, 1)] + H[(2, 2)])/2        # spin 0: energy flowing at c (null)
b_ = -(H[(0, 0)] + 2*H[(0, 3)] + H[(3, 3)])/2   # spin 0: a trace (needs something with mass)
cx = -(H[(0, 1)] + H[(1, 3)]); cy = -(H[(0, 2)] + H[(2, 3)])   # spin 1
vx, vy, vz = sp.symbols('vx vy vz', real=True); U = [1, vx, vy, vz]
Tuu = sp.expand(sum(U[m]*U[n]*G[m, n] for m in range(4) for n in range(4)))
form = sp.expand(a_*(1 - vz)**2 + b_*(vx**2 + vy**2) + (1 - vz)*(cx*vx + cy*vy))
ok("P0 energy seen by an observer moving at v: a(1 - vz)^2 + b(vx^2 + vy^2) + (1 - vz)(cx vx + cy vy)", sp.simplify(Tuu - form) == 0)

# P1: keeping energy and probability (conservation, d_mu T^mu_nu = 0) is automatic here: it removes nothing.
Xs = sp.symbols('t x y z'); f = sp.Function('f')
cons = [sp.simplify(sum(eta[m, m]*k[m]*G[m, n] for m in range(4))) for n in range(4)]   # d/du drops out: k^mu G_mu nu
ok("P1 conservation holds for all four riding-along pieces automatically (removes 0 of 4)", all(c == 0 for c in cons))

# P2: positive energy for every observer only bounds the sizes: a >= 0, b >= 0, c^2 <= 4ab. No piece is removed.
rng = np.random.default_rng(7); vs = rng.normal(size=(20000, 3)); vs *= (rng.random(20000)**(1/3)*0.999/np.linalg.norm(vs, axis=1))[:, None]
def min_energy(a, b, cxv, cyv):
    return np.min(a*(1 - vs[:, 2])**2 + b*(vs[:, 0]**2 + vs[:, 1]**2) + (1 - vs[:, 2])*(cxv*vs[:, 0] + cyv*vs[:, 1]))
allowed = min_energy(1, 1, 1.5, 0.0) >= 0; forbidden = min_energy(1, 1, 2.5, 0.0) < 0; dust = min_energy(1, 0, 0, 0) >= 0
ok("P2 positive energy keeps all four pieces (spin 1 allowed if c^2 <= 4ab): it bounds, doesn't remove",
   allowed and forbidden and dust, f"c=1.5 min {min_energy(1,1,1.5,0):.3f}; c=2.5 min {min_energy(1,1,2.5,0):.3f}")

# P3: anything riding along at exactly c has no mass. Plane waves of massless fields (a scalar, light) have energy-momentum
#     T = (pressure-free energy flowing at c) k k: that sets b = 0, and then positivity forces c = 0. One piece is left: a >= 0.
t, x, y, z = Xs; X = [t, x, y, z]; ph = sp.Function('phi')(t - z); A = sp.Function('A')(t - z)
dphi = [sp.diff(ph, q) for q in X]; up = lambda v: [eta[m, m]*v[m] for m in range(4)]
Tsc = sp.Matrix(4, 4, lambda m, n: dphi[m]*dphi[n] - sp.Rational(1, 2)*eta[m, n]*sum(up(dphi)[q]*dphi[q] for q in range(4)))
Amu = [0, A, 0, 0]; F = sp.Matrix(4, 4, lambda m, n: sp.diff(Amu[n], X[m]) - sp.diff(Amu[m], X[n]))
Fup = eta*F*eta; F2 = sum(F[m, n]*Fup[m, n] for m in range(4) for n in range(4))
Tem = sp.Matrix(4, 4, lambda m, n: sum(F[m, q]*F[n, r]*eta[q, r] for q in range(4) for r in range(4)) - sp.Rational(1, 4)*eta[m, n]*F2)
kk = sp.Matrix(4, 4, lambda m, n: k[m]*k[n])
rs = sp.simplify(Tsc[0, 0]); re = sp.simplify(Tem[0, 0])
ok("P3 massless scalar and light waves at c both give T = (energy) k k: only the a piece, b = c = 0",
   sp.simplify(Tsc - rs*kk) == sp.zeros(4) and sp.simplify(Tem - re*kk) == sp.zeros(4), f"scalar energy {rs}, light energy {re}")

# P4: that light keeps probability at exactly 1. Its quantum step on the d = +1 setting stays on the circle (../4_4_13__quantum Q2)
#     while it carries energy a > 0. So probability = 1 cannot remove the last piece.
two_dial = lambda p, q: (p + q)/(1 - p*q); fC = lambda s: (1 + 1j*s)/(1 - 1j*s)
w0, Tt, N = 3.0, 2.0, 50; s = 0.0; probs = []
for _ in range(N):
    s = two_dial(s, -np.tan(w0*Tt/N/2)); probs.append(abs(fC(s))**2)
ok("P4 a light mode riding along keeps probability exactly 1 at every step while carrying energy",
   max(abs(np.array(probs) - 1)) < 1e-12 and float(Tem[0, 0].replace(sp.Function('A'), sp.Lambda(sp.Symbol('q'), sp.sin(sp.Symbol('q')))).doit().subs({t: 0.3, z: 0})) > 0,
   f"max |prob - 1| = {max(abs(np.array(probs) - 1)):.1e}")

json.dump({"checks": R, "funnel": [["riding-along pieces", 4], ["after keeping probability/energy", 4], ["after positive energy", 4],
           ["after 'moves at c, so massless'", 1], ["after 'nothing here'", 0]]}, open(__file__.replace("checks.py", "results.json"), "w"), indent=1)
print(f"{sum(r['pass'] for r in R.values())} of {len(R)} pass")
