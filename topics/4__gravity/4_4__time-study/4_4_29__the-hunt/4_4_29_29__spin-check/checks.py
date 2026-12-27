"""4.4.29.29 The spin check: the throat's ringdown and shadow for a spinning body.

Units G = c = M = 1. The flagged exponential clock and rulers (C74): F(r) = e^(-2/r) (clock squared), rulers e^(+1/r),
area function K(r) = r^2 e^(2/r), in isotropic r. Spin a = chi M.
S1  build the spinning metric: Newman-Janis without complexification (Azreg-Ainou 2014) for F = G (true here: AB = 1).
    Checks: Kerr comes back exactly from F = 1 - 2/r, K = r^2; chi = 0 gives back the exponential metric;
    far field drags frames like Lense-Thirring (g_tphi -> -2 a sin^2 / r), the linear part that GP-B/LAGEOS test;
    the inverse metric splits into an r part and a theta part (Carter constant: separable, so a shadow can be traced).
S2  equatorial light rings, prograde and retrograde; Kerr checked against Bardeen's formula.
S3  ringdown in the eikonal limit (Cardoso et al. 2009): l = m tone = m x light-ring orbital frequency,
    damping = Lyapunov exponent; fractional shifts ours vs Kerr at the same mass and spin; at GW250114's remnant spin.
S4  shadow: photon region and image for an observer at inclination i; mean radius vs Schwarzschild's 3 sqrt3, for
    the Sgr A* bound (EHT 2022) over its spin range.
S6  read the signal with our metric: can a lighter or slower remnant absorb the gap? (tone vs sharpness)
S5  what the miss bounds: which part of the exponential frame moves the light ring (clock or rulers), and how far the
    rulers' second-order term can sit from general relativity's.
Rough where it says so: the spinning metric is one construction (Newman-Janis is a recipe, not derived from the
axioms); the eikonal limit is the tone's leading part (at chi = 0 it gave -4.4% where l = 2 WKB gave -4.1%).
"""
import json, numpy as np, sympy as sp
from scipy.optimize import brentq
out, res = [], {}
def say(s): print(s); out.append(s)

# GW250114 remnant (see README for where these are read)
CHI_GW, CHI_LO, CHI_HI = 0.68, 0.67, 0.69   # 90% interval

# ---------------- S1: the spinning metric ----------------
r, th, a, M = sp.symbols('r theta a M', positive=True)
def az_metric(F, K):
    rho2 = K + a**2*sp.cos(th)**2; Delta = F*K + a**2; f2 = K*(1 - F)       # 2 f~ in Azreg-Ainou's notation
    Sig = (K + a**2)**2 - a**2*Delta*sp.sin(th)**2
    g = sp.zeros(4); g[0, 0] = -(1 - f2/rho2); g[1, 1] = rho2/Delta; g[2, 2] = rho2
    g[0, 3] = g[3, 0] = -a*f2*sp.sin(th)**2/rho2; g[3, 3] = Sig*sp.sin(th)**2/rho2
    return g, rho2, Delta
gK, _, _ = az_metric(1 - 2*M/r, r**2)
rho2K = r**2 + a**2*sp.cos(th)**2; DK = r**2 - 2*M*r + a**2
kerr = sp.zeros(4); kerr[0, 0] = -(1 - 2*M*r/rho2K); kerr[1, 1] = rho2K/DK; kerr[2, 2] = rho2K
kerr[0, 3] = kerr[3, 0] = -2*M*a*r*sp.sin(th)**2/rho2K
kerr[3, 3] = (r**2 + a**2 + 2*M*a**2*r*sp.sin(th)**2/rho2K)*sp.sin(th)**2
dK = max(abs(sp.simplify(gK[i, j] - kerr[i, j])) for i in range(4) for j in range(4))
say(f"S1 recipe on Schwarzschild (F = 1 - 2M/r, K = r^2) gives Kerr in Boyer-Lindquist form: largest difference = {dK}")
Fe, Ke = sp.exp(-2*M/r), r**2*sp.exp(2*M/r)
gE, rho2E, DE = az_metric(Fe, Ke)
g0 = gE.subs(a, 0)
d0 = [sp.simplify(g0[0, 0] + Fe), sp.simplify(g0[1, 1] - 1/Fe), sp.simplify(g0[2, 2] - Ke), sp.simplify(g0[3, 3] - Ke*sp.sin(th)**2)]
say(f"S1 at zero spin it is the exponential metric again: differences {d0}")
far = sp.limit(gE[0, 3]*r/(sp.sin(th)**2), r, sp.oo)
say(f"S1 far field: g_t_phi x r / sin^2 -> {sp.simplify(far)} (Lense-Thirring: -2 M a; frame dragging as general relativity's at first order, J = M a)")
# separability: rho^2 g^{mu nu} = (r part) + (theta part)
gi = sp.simplify(gE.inv())
A_ = sp.simplify(rho2E*gi)
sep_ok = True
for (i, j) in [(0, 0), (0, 3), (3, 3), (1, 1), (2, 2)]:
    e = sp.simplify(A_[i, j])
    ex = sp.expand(sp.simplify(e.subs(sp.cos(th)**2, 1 - sp.sin(th)**2)))
    # a separable term is f(r) + h(theta): mixed partial derivative zero
    mixed = sp.simplify(sp.diff(e, r, th))
    sep_ok &= (mixed == 0)
say(f"S1 rho^2 x inverse metric splits into an r part plus a theta part (mixed r-theta derivatives all zero): {sep_ok}; so light has a Carter constant and the shadow can be traced exactly")
res["S1"] = {"kerr_diff": str(dK), "far": str(sp.simplify(far)), "separable": bool(sep_ok)}

# ---------------- numeric metric functions (M = 1), equatorial ----------------
def funcs(kind):
    if kind == 'kerr':
        F = lambda x: 1 - 2/x; K = lambda x: x**2
    else:
        F = lambda x: np.exp(-2/x); K = lambda x: x**2*np.exp(2/x)
    return F, K
def eq_metric(x, chi, kind):
    F, K = funcs(kind); Kx = K(x); f2 = Kx*(1 - F(x)); D = F(x)*Kx + chi**2
    gtt = -(1 - f2/Kx); gtp = -chi*f2/Kx; gpp = ((Kx + chi**2)**2 - chi**2*D)/Kx
    return gtt, gtp, gpp, D, Kx
def d(fn, x, h=1e-5): return (fn(x+h) - fn(x-h))/(2*h)
def ring(chi, kind, pro=True):
    """equatorial circular null orbit: radius, orbital frequency Omega, Lyapunov exponent"""
    def Om(x):
        gtt, gtp, gpp = [d(lambda y, k=k: eq_metric(y, chi, kind)[k], x) for k in range(3)]
        s = np.sqrt(gtp**2 - gtt*gpp); return (-gtp + s)/gpp if pro else (-gtp - s)/gpp
    def cond(x):
        gtt, gtp, gpp = eq_metric(x, chi, kind)[:3]; w = Om(x); return gtt + 2*gtp*w + gpp*w**2
    lo = 1.02 if kind == 'exp' else (1 + np.sqrt(max(1 - chi**2, 0))) + 1e-6
    xs = np.linspace(lo, 8, 4000); vals = [cond(x) for x in xs]
    for i in range(len(xs) - 1, 0, -1):            # outermost root
        if np.sign(vals[i]) != np.sign(vals[i-1]):
            x0 = brentq(cond, xs[i-1], xs[i], xtol=1e-13); break
    w = Om(x0)
    # Lyapunov: radial potential for null geodesics with E = 1, L = 1/Omega-like: use V = g^{rr} * (-(g^tt - 2 b g^tp + b^2 g^pp))
    gtt, gtp, gpp, D, Kx = eq_metric(x0, chi, kind)
    b = -(gtp + gpp*w)/(gtt + gtp*w)                # impact parameter L/E of the orbit
    def R(y):
        gtt, gtp, gpp, D, Kx = eq_metric(y, chi, kind); det = gtt*gpp - gtp**2
        itt, itp, ipp = gpp/det, -gtp/det, gtt/det
        grr_inv = D/Kx                                # g^rr on the equator (rho^2 = K)
        return -grr_inv*(itt - 2*b*itp + b**2*ipp)
    det = gtt*gpp - gtp**2; tdot = -(gpp/det) + (-gtp/det)*b   # p_t = -1, p_phi = b: tdot = g^tt p_t + g^tp p_phi
    h = 1e-4; R2 = (R(x0+h) - 2*R(x0) + R(x0-h))/h**2
    lam = np.sqrt(max(R2, 0)/(2*tdot**2))
    return x0, w, lam, b

# ---------------- S2: light rings ----------------
def bardeen(chi, pro=True):
    return 2*(1 + np.cos(2/3*np.arccos(-chi if pro else chi)))
errs = []
for chi in (0.0, 0.3, 0.68, 0.9):
    for pro in (True, False):
        x0, w, lam, b = ring(chi, 'kerr', pro); errs.append(abs(x0 - bardeen(chi, pro)))
        if pro: errs.append(abs(w - 1/(x0**1.5 + chi)))
say(f"S2 Kerr check: light-ring radius against Bardeen's formula and frequency against 1/(r^1.5 + a): worst error {max(errs):.1e}")
x0, w, lam, b = ring(0.0, 'kerr'); say(f"S2 Kerr chi = 0: Lyapunov {lam:.6f} (exact 1/(3 sqrt3) = {1/(3*np.sqrt(3)):.6f})")
chis = np.linspace(0, 0.95, 39)
tab = {}
for kind in ('kerr', 'exp'):
    tab[kind] = {'pro': [ring(c, kind, True) for c in chis], 'retro': [ring(c, kind, False) for c in chis]}
def areal(kind, x, chi):
    return np.sqrt(eq_metric(x, chi, kind)[2])                    # circumferential radius sqrt(g_phiphi)
for chi in (0.0, CHI_GW):
    i = int(np.argmin(abs(chis - chi)))
    rk, re_ = tab['kerr']['pro'][i][0], tab['exp']['pro'][i][0]
    say(f"S2 chi = {chis[i]:.2f}: prograde light ring, circumference radius Kerr {areal('kerr', rk, chis[i]):.3f}, ours {areal('exp', re_, chis[i]):.3f}"
        f" ({100*(areal('exp', re_, chis[i])/areal('kerr', rk, chis[i]) - 1):+.1f}%)")

# ---------------- S3: ringdown (eikonal) ----------------
def shifts(chi):
    k = ring(chi, 'kerr'); e = ring(chi, 'exp')
    return e[1]/k[1] - 1, k[2]/e[2] - 1, k, e          # tone shift, damping-time shift
s0 = shifts(0.0)
say(f"S3 chi = 0: eikonal tone {100*s0[0]:+.2f}%, damping time {100*s0[1]:+.2f}% (4.4.29.26: -4.4% eikonal, -4.1% at l = 2)")
row = []
for chi in chis:
    t_, tau_, k, e = shifts(chi); row.append((chi, t_, tau_))
row = np.array(row)
tg, taug, kg, eg = shifts(CHI_GW)
tl, _, _, _ = shifts(CHI_LO); th_, _, _, _ = shifts(CHI_HI)
say(f"S3 GW250114's remnant, chi = {CHI_GW} ({CHI_LO} to {CHI_HI}): tone of the (2,2) mode {100*tg:+.2f}% ({100*th_:+.2f} to {100*tl:+.2f}),"
    f" damping time {100*taug:+.2f}% against Kerr at the same mass and spin")
# scale to l = 2 the way 4.4.29.26 found at chi = 0 (eikonal -4.40, WKB l = 2 -4.06)
scale = 4.06/4.40
say(f"S3 scaled to l = 2 by the zero-spin ratio found in 4.4.29.26 ({scale:.3f}): about {100*tg*scale:+.1f}%")
# Kerr eikonal against the real 220 tone (Berti, Cardoso and Will 2006 fit) to show the eikonal is near
berti = lambda c: 1.5251 - 1.1568*(1 - c)**0.1292
say(f"S3 for scale: Kerr eikonal 2 x Omega = {2*kg[1]:.4f} at chi = {CHI_GW}, the real (2,2,0) tone {berti(CHI_GW):.4f} (Berti et al. fit)")
DF, DF_ERR = 0.02, 0.02
sig = DF_ERR/1.645
say(f"S3 GW250114: delta f_220 = {DF:+.2f} +- {DF_ERR:.2f} (credible level read as 90%); ours is {abs(tg*scale - DF)/DF_ERR:.0f} times that"
    f" half-width away (zero spin was {abs(-0.0406 - DF)/DF_ERR:.0f} times): spin widens the gap, it does not close it")
res["S3"] = {"chi0_tone": s0[0], "chi0_tau": s0[1], "gw_tone": tg, "gw_tone_l2": tg*scale, "gw_tau": taug,
             "gw_tone_range": [th_, tl], "nsigma": (DF - tg*scale)/sig}

# ---------------- S4: shadow ----------------
def shadow(chi, inc, kind, n=1200):
    F, K = funcs(kind)
    Kp = lambda x: d(K, x); Dl = lambda x: F(x)*K(x) + chi**2; Dp = lambda x: d(Dl, x)
    # photon region radii: between the equatorial pro and retro rings
    rp = ring(chi, kind, True)[0]; rr = ring(chi, kind, False)[0]
    xs = np.linspace(rp, rr, n); al, be = [], []
    for x in xs:
        X = K(x) + chi**2; c = 2*Dl(x)*Kp(x)/Dp(x)
        if chi < 1e-9:
            continue
        xi = (X - c)/chi; eta = c**2/Dl(x) - (xi - chi)**2
        bb = eta + chi**2*np.cos(inc)**2 - xi**2/np.tan(inc)**2
        if bb >= 0:
            al.append(-xi/np.sin(inc)); be.append(np.sqrt(bb))
    al = np.array(al); be = np.array(be)
    A = 2*abs(np.trapezoid(be, al))                  # area of the closed curve (upper + lower halves)
    return np.sqrt(A/np.pi), al, be
def shadow0(kind):
    F, K = funcs(kind); x0 = ring(0.0, kind)[0]; return np.sqrt(K(x0)/F(x0))
R0k, R0e = shadow0('kerr'), shadow0('exp')
say(f"S4 zero spin: shadow radius Kerr {R0k:.4f} (3 sqrt3 = {3*np.sqrt(3):.4f}), ours {R0e:.4f} (2e = {2*np.e:.4f}): {100*(R0e/R0k - 1):+.2f}%")
SH = {}
for inc in (17, 60, 90):
    for chi in (0.3, 0.68, 0.94):
        Rk = shadow(chi, np.radians(inc), 'kerr')[0]; Re = shadow(chi, np.radians(inc), 'exp')[0]
        SH[(inc, chi)] = (Rk/(3*np.sqrt(3)) - 1, Re/(3*np.sqrt(3)) - 1)
        say(f"S4 i = {inc} deg, chi = {chi}: mean shadow radius vs Schwarzschild's: Kerr {100*SH[(inc, chi)][0]:+.2f}%, ours {100*SH[(inc, chi)][1]:+.2f}%")
deltas = [v[1] for v in SH.values()] + [R0e/(3*np.sqrt(3)) - 1]
say(f"S4 Sgr A* (EHT 2022, Paper VI): delta = -0.08 +- 0.09 (VLTI prior) or -0.04 +0.09/-0.10 (Keck), 68%, for any spin 0 to 0.94;"
    f" ours runs {100*min(deltas):+.1f}% to {100*max(deltas):+.1f}% over these spins and views: at most {(max(deltas)+0.08)/0.09:.1f} sigma (VLTI) and"
    f" {(max(deltas)+0.04)/0.09:.1f} sigma (Keck) high; spin narrows the shadow, so it helps here, but the tension is mild either way")
res["S4"] = {"zero": [R0k, R0e], "table": {f"{k[0]}_{k[1]}": v for k, v in SH.items()}}

# ---------------- S5: what the miss bounds ----------------
def ring0(F, K):
    bfun = lambda x: np.sqrt(K(x)/F(x))
    xs = np.linspace(1.05, 8, 20000); bs = bfun(xs); i = int(np.argmin(bs)); return xs[i], bs[i]
U = lambda x: 1/x
GRf = lambda x: ((1 - U(x)/2)/(1 + U(x)/2))**2; GRk = lambda x: x**2*(1 + U(x)/2)**4
EXf = lambda x: np.exp(-2*U(x)); EXk = lambda x: x**2*np.exp(2*U(x))
bGR = ring0(GRf, GRk)[1]
combos = {"exponential clock, exponential rulers": (EXf, EXk), "exponential clock, Einstein's rulers": (EXf, GRk),
          "Einstein's clock, exponential rulers": (GRf, EXk)}
S5 = {}
for lab, (F, K) in combos.items():
    bb = ring0(F, K)[1]; S5[lab] = bb/bGR - 1
    say(f"S5 {lab}: tone shift (eikonal) {100*(bGR/bb - 1):+.2f}%")
say("S5 so the miss is the rulers, not the clock: as logs, Einstein's clock is -2U - U^3/6 + ..., the exponential's -2U (equal to"
    " second order); Einstein's rulers are 2U - U^2/2 + U^3/6 + ..., the exponential's 2U: they part at U^2")
cs = np.linspace(0, 1, 101); tones = []
for c in cs:
    K = lambda x, c=c: x**2*np.exp(2*U(x) - c*U(x)**2)
    tones.append(bGR/ring0(EXf, K)[1] - 1)
tones = np.array(tones)
amp = tg/s0[0]
need = brentq(lambda c: np.interp(c, cs, tones)*amp*scale - (DF - DF_ERR), 0, 1)
need0 = brentq(lambda c: np.interp(c, cs, tones)*scale - (DF - DF_ERR), 0, 1)
say(f"S5 rulers e^(2U - c U^2) with the exponential clock: c = 0 is the patch, c = 1/2 Einstein's to this order; spin multiplies the"
    f" shift by {amp:.2f} at chi = {CHI_GW}; GW250114's 90% range needs c >= {need:.2f} (at zero spin: c >= {need0:.2f}; the same, because the lower edge is zero shift, so this bound does not lean on the spinning construction)")
say("S5 the solar system can't see c: it sits at second order in the rulers (beyond the parameter gamma that light bending and Cassini fix)")
res["S5"] = {"combos": S5, "c_needed": need, "c_needed_zero_spin": need0, "spin_amp": amp}


# ---------------- S6: reading the signal with our metric (mass refit) ----------------
# The second question: LIGO's mass is read with Einstein's equations; read with ours, would the remnant come out
# different enough to close the gap? Two numbers from the ringing: its tone f and how many cycles it lasts, Q = pi f tau.
# The tone sets mass once spin is known; Q depends on spin alone (mass cancels). Eikonal: Q is proportional to Omega/lambda.
M_F, M_A, M_B = 62.7, 33.6, 32.2          # solar masses: remnant, the two holes before merging (90% intervals in README)
kK = ring(CHI_GW, 'kerr'); QK = kK[1]/kK[2]
qs, ms = [], []
for c in chis:
    e = ring(c, 'exp'); qs.append(e[1]/e[2]/QK); ms.append(e[1]/kK[1])
qs, ms = np.array(qs), np.array(ms)
say(f"S6 sharpness Q (cycles before the ringing fades), ours over Kerr's at chi = {CHI_GW}: {qs.min():.2f} to {qs.max():.2f} for any spin 0 to 0.95"
    f" (highest at chi = {chis[int(np.argmax(qs))]:.2f}); mass drops out of Q, so no mass refit changes this")
DT_LO = -0.09      # delta tau_220 lower edge (GW250114 joint fit: -0.01 +0.10/-0.09)
qlo = (1 + DF - DF_ERR)*(1 - 0.01 + DT_LO)
say(f"S6 GW250114 allows Q down to about {qlo:.2f} of Kerr's (delta f and delta tau both at their lower edges); ours reaches at most {qs.max():.2f}:"
    f" our hole rings out about {100*(1 - qs.max()):.0f}% too fast, whatever its mass and spin")
mfit = 1 + (np.interp(CHI_GW, chis, ms) - 1)*scale
erad_gr = (M_A + M_B - M_F)/(M_A + M_B); erad_us = (M_A + M_B - M_F*mfit)/(M_A + M_B)
say(f"S6 the tone alone: to ring at the observed pitch with spin {CHI_GW}, our remnant must weigh {mfit:.3f} of Einstein's reading:"
    f" {M_F*mfit:.1f} instead of {M_F} solar masses (l = 2 scaled), so the merger must radiate {100*erad_us:.0f}% of the pair's mass, not {100*erad_gr:.1f}%")
say("S6 the two holes' masses come from the slow inspiral, where our clock and rulers agree with Einstein's through the first correction"
    " (same Newton term, same 1PN, 4.4.29.27); so the inspiral reading carries over, and only the radiated energy is free")
res["S6"] = {"Q_ratio_range": [qs.min(), qs.max()], "Q_allowed_low": qlo, "mass_factor": mfit, "erad_needed": erad_us, "erad_gr": erad_gr}

say("ALL DONE")
open("checks_output.txt", "w").write("\n".join(out) + "\n")
json.dump(res, open("results.json", "w"), indent=1, default=float)
np.savez("curves.npz", chis=chis, row=row, cs=cs, tones=tones, qs=qs, ms=ms,
         rk=np.array([t[0] for t in tab['kerr']['pro']]), re=np.array([t[0] for t in tab['exp']['pro']]))
