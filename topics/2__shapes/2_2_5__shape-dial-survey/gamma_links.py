"""Lee-Yang l^p, chain form: checks for links 1 to 3 (Dec 10, 2026). Numerical only (mpmath).

Notation: a = p - c, q = a - 1, z = a + is, r = |1 + is|, u* = log(1 + q/(1 + is)) = R e^{i theta},
C = cos theta, S = |sin theta|, Lambda = |z| r / q, eps = theta + atan s.

Link 1 (one hump past the saddle). Closed-form bound on the turn of V(lam) = (e^{u*}-1)/(e^{lam u*}-1)
  up to rho_e = log(1 + q/(C + sS))/C:  tau <= 2 y1 (lam_e - 1) + min((lam_e - 1) x1 y1, zeta(3) (S/C)^3),
  x1 = R C/2, y1 = R S/2, lam_e = rho_e/R. Needed: tau <= pi - eps, and |Im u| <= pi at rho_e.
  The proof of these two inequalities for all (q, s) is still open; this checks them on a grid.
Link 2 (main term from below). |m^| >= e^{Re f*} sqrt(2 pi/Lambda) exp(-1/(6(r+1)) - 1/(6(a+1)) - 1/(12a(a-1))).
Link 3 (digamma term). |ubar - u*| <= |a+1+2is|/(2|z| r) + 1/(12 r) + 1/(12 a |z|).
"""
import mpmath as mp
mp.mp.dps = 25

w1 = 0; wy = 0
for p in [50, 60, 100, 1e3, 1e4, 1e6, 1e9, 1e15, 1e30]:
    for c in [0, 1]:
        for e in mp.linspace(-4, mp.log10(1e4*p), 200):
            s = 10**e; a = p - c; q = a - 1
            us = mp.log(1 + q/(1 + 1j*s)); R = abs(us); th = mp.arg(us); C = mp.cos(th); S = abs(mp.sin(th))
            eps = th + mp.atan(s)
            rhoe = mp.log(1 + q/(C + s*S))/C; le = rhoe/R
            x1 = R*C/2; y1 = R*S/2
            tb = 2*y1*(le - 1) + min((le - 1)*x1*y1, mp.zeta(3)*(S/C)**3)
            w1 = max(w1, tb/(mp.pi - eps)); wy = max(wy, 2*le*y1/mp.pi)
print('Link 1: max of turn bound / (pi - eps) =', mp.nstr(w1, 4), '(need < 1)')
print('Link 1: max of |Im u| at rho_e / pi =', mp.nstr(wy, 4), '(need <= 1)')

w2 = mp.inf; w3 = mp.inf; x1max = 0
for p in [50, 51, 100, 1e3, 1e5]:
    for c in [0, 0.5, 1]:
        for s in [0, 1e-3, 0.1, 1, 2, 5, 20, 100, 1e3, 1e5, 1e7]:
            a = p - c; q = a - 1; z = a + 1j*s; r = abs(1 + 1j*s)
            us = mp.log(1 + q/(1 + 1j*s)); Lam = abs(z)*r/q
            f = q*mp.log(q/(1 + 1j*s)) - z*us
            M = mp.gamma(a)*mp.gamma(1 + 1j*s)/mp.gamma(1 + a + 1j*s)
            F = abs(M)/(mp.exp(mp.re(f))*mp.sqrt(2*mp.pi/Lam))
            w2 = min(w2, F/mp.exp(-1/(6*(r + 1)) - 1/(6*(a + 1)) - 1/(12*a*(a - 1))))
            ub = mp.digamma(1 + a + 1j*s) - mp.digamma(1 + 1j*s)
            bd = abs(a + 1 + 2j*s)/(2*abs(z)*r) + 1/(12*r) + 1/(12*a*abs(z))
            w3 = min(w3, bd/abs(ub - us))
            x1max = max(x1max, s*abs(us)/p*bd)
print('Link 2: min of true size / lower bound =', mp.nstr(w2, 8), '(need >= 1)')
print('Link 3: min of bound / true |ubar - u*| =', mp.nstr(w3, 6), '(need >= 1)')
print('Link 3: largest x1 bound on the grid, p >= 50 =', mp.nstr(x1max, 4))
