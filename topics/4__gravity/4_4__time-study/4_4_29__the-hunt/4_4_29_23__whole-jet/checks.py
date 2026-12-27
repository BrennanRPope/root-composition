"""4.4.29.23 The whole jet on the gravity clock. One-time run (not CI).
Goal (Dec 1, 2026): look at the whole jet, not titration alone. A second question: how does the idea of strings, the vector
space of a plucked string, map onto what was already found, and does it fit already at the lower levels?
Then chain it: if a correction survives, compare it with strong-field data (binary pulsars, then gravitational waves).

Rule-it-out tests, written before the runs:
  J1  (a) a rung above multiplication (power, tetration) as the rule that composes two clock slowdowns: fails if the result
      depends on the grouping, because sync can't care what order the links were synced in.
      (b) the operation itself composing many small slowdowns: passes if every grouping gives the same total and the total
      tends to e^(-U), the lift, so the whole jet is fixed with nothing chosen.
      (c) each higher rung applied to the clock as one more lift (clock = exp(-f_h(U)), f_1 = U, f_(h+1) = e^(f_h) - 1):
      ruled out if it moves Mercury's turn by more than the measured bound.
  J2  the clock's and rulers' whole jets (lift for both) against general relativity's, order by order, with their radii of
      convergence. Ruled out if they differ at first or second order in the clock or first order in the rulers (that's the
      solar system). Also the baselines of the last report: clock 1 - 2U, rate 1 - U, lift, against Mercury.
  J3  the spacetime budget (clock rate x ruler length): lift gives exactly 1; GR's value; and whether syncing clocks across
      the stretched net (rulers fed back into the sync) keeps the lift.
  J4  sizes: GPS, Earth, Sun, Mercury, white dwarf, neutron star, black hole: the first order where the jets differ, and
      what it moves (second-order light bending, neutron star redshift, light ring, last stable orbit, horizon).
  J5  the chained test: the test-mass periastron advance written against orbital frequency (no coordinates), lift against
      GR, at the double pulsar's and Hulse-Taylor's strength.
  J6  strings: the normal modes of frame sync on a chain of clocks (eigenvectors of the sync operator), under three ways
      a clock can move toward its neighbours (relax, rotate, ring). Fits a plucked string at low levels only if the
      ringing frequencies go 1 : 2 : 3; whether statics can tell the three apart; and which one can carry a wave.
"""
import json, numpy as np, sympy as sp, mpmath as mp
out, res = [], {}
def say(s): print(s); out.append(s)
U = sp.symbols('U', positive=True)

# ---------------- J1 ----------------
pw = [(2**3)**2, 2**(3**2)]; tw = [((2**2)**2)**2, 2**(2**(2**2))]
say(f"J1a power: (2^3)^2 = {pw[0]}, 2^(3^2) = {pw[1]}; tetration-height grouping of four 2s: {tw[0]} vs {tw[1]}. "
    f"A rung above multiplication can't compose slowdowns: the answer depends on the order of syncing. "
    + ("PASS (ruled out as a composition rule)" if pw[0] != pw[1] and tw[0] != tw[1] else "FAIL"))
rng = np.random.default_rng(1); Utot = 0.3; J1b = []
for N in (10, 100, 1000, 10000):
    us = rng.random(N); us *= Utot/us.sum()
    totals = []
    for _ in range(4):                                   # random groupings: merge random neighbours with the operation
        m = list(1 - us)                                 # k = -1: element u has slope 1 - u
        while len(m) > 1:
            i = rng.integers(len(m) - 1); m[i:i+2] = [m[i]*m[i+1]]
        totals.append(m[0])
    J1b.append((N, max(totals) - min(totals), totals[0], np.exp(-Utot)))
    say(f"J1b {N:6d} slowdowns adding to U = {Utot}: groupings agree to {max(totals)-min(totals):.1e}; total slope "
        f"{totals[0]:.6f} vs e^(-U) = {np.exp(-Utot):.6f}")
ok1b = all(d < 1e-12 for _, d, _, _ in J1b) and abs(J1b[-1][2] - J1b[-1][3]) < 1e-4
say("J1b " + ("PASS: the operation composes in any order and the many-small-steps limit is the lift, e^(-U)." if ok1b else "FAIL"))
rungs = []
f = U
for h in range(1, 5):
    gtt = sp.series(sp.exp(-2*f), U, 0, 3).removeO()
    c2 = sp.nsimplify(gtt.coeff(U, 2)); beta = c2/2; merc = (2 + 2 - beta)/3
    rungs.append(dict(h=h, beta=float(beta), mercury_factor=float(merc), arcsec=float(42.98*merc)))
    say(f"J1c rung {h} (clock = exp of the potential nested {h} time(s)): beta = {beta}, Mercury x {merc} = {42.98*merc:.2f}\"/century")
    f = sp.series(sp.exp(f) - 1, U, 0, 6).removeO()
# measured: Mercury's turn agrees with GR's 42.98"; the old perihelion bound alone gives |2 gamma - beta - 1| < 3e-3 (Will 2014)
ok1c = rungs[0]['beta'] == 1.0 and all(abs(r['beta'] - 1) > 0.1 for r in rungs[1:])
say("J1c " + ("PASS: each rung above the lift adds a sixth to Mercury's turn (+7.2\"/century), hundreds of times the measured "
              "bound: the tower stops at the lift." if ok1c else "FAIL"))
res['J1'] = dict(power=pw, tower=tw, groupings=[dict(N=N, spread=float(d), total=float(t), lift=float(e)) for N, d, t, e in J1b],
                 rungs=rungs)

# ---------------- J2 ----------------
gtt_exp, gij_exp = sp.exp(-2*U), sp.exp(2*U)
gtt_gr, gij_gr = ((1 - U/2)/(1 + U/2))**2, (1 + U/2)**4
rows = []
for n in range(0, 9):
    a = [sp.series(e, U, 0, 9).removeO().coeff(U, n) for e in (gtt_exp, gtt_gr, gij_exp, gij_gr)]
    rows.append(dict(n=n, gtt_lift=str(a[0]), gtt_gr=str(a[1]), gij_lift=str(a[2]), gij_gr=str(a[3]),
                     gtt_lift_f=float(a[0]), gtt_gr_f=float(a[1]), gij_lift_f=float(a[2]), gij_gr_f=float(a[3])))
    say(f"J2 U^{n}: clock (g_tt) lift {str(a[0]):>9}  GR {str(a[1]):>7}   rulers (g_ij) lift {str(a[2]):>8}  GR {str(a[3]):>5}")
first_tt = next(r['n'] for r in rows if r['gtt_lift'] != r['gtt_gr']); first_ij = next(r['n'] for r in rows if r['gij_lift'] != r['gij_gr'])
say(f"J2 first difference: clock at U^{first_tt}, rulers at U^{first_ij}. Lift's series converge for every U (entire); "
    f"GR's clock series has radius 2 (the pole at U = -2; its zero at U = 2 is the horizon); GR's rulers are a quartic.")
ok2 = first_tt == 3 and first_ij == 2
say("J2 " + ("PASS: the whole jet agrees with GR everywhere the solar system can see (clock to U^2, rulers to U^1)." if ok2 else "FAIL"))
base = []
for name, A in [('clock 1 - 2U (last report\'s straight line)', 1 - 2*U), ('rate 1 - U', (1 - U)**2), ('the lift, e^(-U)', gtt_exp), ('GR', gtt_gr)]:
    c2 = sp.series(A, U, 0, 3).removeO().coeff(U, 2); beta = sp.nsimplify(c2/2); merc = sp.nsimplify((4 - beta)/3)
    base.append(dict(case=name, beta=str(beta), mercury=str(merc)))
    say(f"J2 baseline {name}: beta = {beta}, Mercury x {merc} (with the rulers' gamma = 1)")
res['J2'] = dict(rows=rows, first_clock=first_tt, first_rulers=first_ij, baselines=base)

# ---------------- J3 ----------------
bud_exp = sp.simplify(sp.sqrt(gtt_exp)*sp.sqrt(gij_exp)); bud_gr = sp.factor(sp.simplify((1 - U/2)/(1 + U/2)*(1 + U/2)**2))
say(f"J3 budget (clock rate x ruler length): lift = {bud_exp}; GR = {sp.expand(bud_gr)}, i.e. GR spends U^2/4 of the budget.")
r = sp.symbols('r', positive=True); Nf = sp.Function('N')(r)
# sync across the stretched net: clock N, rulers Psi^2 with Psi^4 = g_ij; the sync rest state is div(Psi^2 grad N) = 0
# (the lapse's Laplacian on the stretched space). With the budget rate x length = 1, Psi^2 = 1/N:
eq = sp.simplify(sp.diff(r**2*(1/Nf)*sp.diff(Nf, r), r))
logN_harm = sp.simplify(eq - sp.diff(r**2*sp.diff(sp.log(Nf), r), r)) == 0
say(f"J3 syncing across the stretched net with the budget kept: rest state <=> log(rate) is harmonic: {logN_harm}, "
    f"so the feedback keeps the lift. GR's lapse obeys the same stretched-net rule but with its budget leaking.")
M = sp.symbols('M', positive=True)
Ngr = (1 - M/(2*r))/(1 + M/(2*r)); Psi = 1 + M/(2*r)
gr_sync = sp.simplify(sp.diff(r**2*Psi**2*sp.diff(Ngr, r), r))
say(f"J3 check, GR's own clock on its own stretched net: div(Psi^2 grad N) = {gr_sync} (so GR is also stretched-net sync)")
ok3 = bud_exp == 1 and logN_harm and gr_sync == 0
say("J3 " + ("PASS" if ok3 else "FAIL"))
res['J3'] = dict(budget_lift=str(bud_exp), budget_gr=str(sp.expand(bud_gr)), feedback_keeps_lift=bool(logN_harm), gr_stretched_sync=str(gr_sync))

# ---------------- J4 ----------------
mp.mp.dps = 40
def A_exp(u): return mp.e**(-2*u)
def B_exp(u): return mp.e**(2*u)
def A_gr(u): return ((1 - u/2)/(1 + u/2))**2
def B_gr(u): return (1 + u/2)**4
def deflection(A, B, u0):                     # M = 1, isotropic r; u = 1/r; closest approach u0
    b2 = B(u0)/(A(u0)*u0**2)
    F = lambda u: B(u)/(b2*A(u)) - u**2
    g = lambda t: 2*u0*t/mp.sqrt(abs(F(u0*(1 - t**2)))) if t > mp.mpf('1e-12') else 2*u0/mp.sqrt(abs(u0*mp.diff(F, u0)))
    return 2*mp.quad(g, [0, 1]) - mp.pi, 1/mp.sqrt(b2)
fits = {}
for name, A, B in [('lift', A_exp, B_exp), ('GR', A_gr, B_gr)]:
    pts = [deflection(A, B, mp.mpf(u0)) for u0 in ('4e-3', '2e-3', '1e-3', '5e-4')]
    eps = [p[1] for p in pts]; dl = [p[0] for p in pts]
    Mx = mp.matrix([[e, e**2, e**3, e**4] for e in eps]); c = mp.lu_solve(Mx, mp.matrix(dl))
    fits[name] = [float(c[0]), float(c[1]/mp.pi), float(c[2])]
    say(f"J4 light bending {name}: {fits[name][0]:.6f} (M/b) + {fits[name][1]:.6f} pi (M/b)^2 + {fits[name][2]:.3f} (M/b)^3")
sun_eps = 1.476e3/6.957e8
gap_uas = (fits['lift'][1] - fits['GR'][1])*np.pi*sun_eps**2*206264.806e6
say(f"J4 grazing the Sun (M/b = {sun_eps:.3e}): second-order bending differs by {gap_uas:.2f} micro-arcseconds")
bodies = [('GPS orbit (Earth)', 4.435e-3/2.656e7), ('Earth surface', 4.435e-3/6.371e6), ('Mercury orbit (Sun)', 1476.6/5.79e10),
          ('Sun surface', 1476.6/6.957e8), ('white dwarf (Sirius B)', 1.018*1476.6/5.9e6), ('neutron star surface', 0.17)]
sizes = []
for nm, u in bodies:
    d = u**3/12                                    # clock-rate difference: sqrt(g_tt) lift vs GR differ by U^3/12 at lowest order
    sizes.append(dict(body=nm, U=u, rate_diff=d, per_day_s=d*86400))
    say(f"J4 {nm:24s} U = {u:.2e}: clock rates differ by {d:.1e} (= {d*86400:.1e} s a day)")
# neutron star: areal radius R; compactness C = M/R. GR: z = 1/sqrt(1-2C) - 1. Lift: R = r e^(M/r) so C = x e^(-x), z = e^x - 1
ns = []
for C in (0.10, 0.17, 0.25, 0.30, 0.35):
    zg = 1/np.sqrt(1 - 2*C) - 1
    x = float(mp.findroot(lambda x: x*mp.e**(-x) - C, 0.2))
    ze = np.exp(x) - 1
    ns.append(dict(C=C, z_gr=zg, z_lift=ze))
    say(f"J4 neutron star C = M/R = {C:.3f}: surface redshift GR {zg:.4f}, lift {ze:.4f} ({100*(ze/zg - 1):+.1f}%)")
def circ(A, B, r):                                # circular orbit in isotropic r: returns E^2, L^2
    a, bb = A(1/r), B(1/r); C_ = bb*r**2
    da = mp.diff(lambda s: A(1/s), r); dc = mp.diff(lambda s: B(1/s)*s**2, r)
    den = a*dc - da*C_
    return a**2*dc/den, C_**2*da/den
def isco(A, B, guess):
    L2 = lambda r: circ(A, B, r)[1]
    rr = mp.findroot(lambda r: mp.diff(L2, r), guess); return rr, rr*mp.sqrt(B(1/rr))
ri_g, Ri_g = isco(A_gr, B_gr, 5); ri_e, Ri_e = isco(A_exp, B_exp, 5)
shadow_gr, shadow_e = 3*np.sqrt(3), 2*np.e
say(f"J4 black hole: shadow radius GR 3 sqrt3 M = {shadow_gr:.4f} M, lift 2e M = {shadow_e:.4f} M ({100*(shadow_e/shadow_gr-1):+.1f}%); "
    f"last stable orbit (areal) GR {float(Ri_g):.4f} M, lift {float(Ri_e):.4f} M; GR has a horizon at areal 2M, the lift none "
    f"(a throat at areal e M = {np.e:.4f} M: Boonserm et al. 2018's wormhole).")
ok4 = abs(fits['GR'][0] - 4) < 1e-4 and abs(fits['GR'][1] - 3.75) < 1e-3 and abs(fits['lift'][0] - 4) < 1e-4 and abs(float(Ri_g) - 6) < 1e-6
say("J4 " + ("PASS (GR's known 4 M/b + 15 pi/4 (M/b)^2 and 6M recovered by the same code)" if ok4 else "FAIL"))
res['J4'] = dict(bending=fits, sun_gap_uas=gap_uas, sizes=sizes, neutron=ns, shadow_gr=shadow_gr, shadow_lift=shadow_e,
                 isco_gr=float(Ri_g), isco_lift=float(Ri_e), throat=float(np.e))

# ---------------- J5 ----------------
def K_of_x(A, B, r):                              # near-circular orbit: periastron factor K = phi-rate / radial rate; x = (M Omega)^(2/3)
    E2, L2 = circ(A, B, r)
    R = lambda s: E2/A(1/s) - 1 - L2/(B(1/s)*s**2)      # B rdot^2 = R(r)
    wr2 = -mp.diff(R, r, 2)/(2*B(1/r)); phidot = mp.sqrt(L2)/(B(1/r)*r**2)
    Om = phidot/(mp.sqrt(E2)/A(1/r)); return phidot/mp.sqrt(wr2), Om**(mp.mpf(2)/3)
kf = {}
for name, A, B in [('lift', A_exp, B_exp), ('GR', A_gr, B_gr)]:
    pts = [K_of_x(A, B, mp.mpf(r0)) for r0 in (400, 800, 1600, 3200, 6400)]
    xs = [p[1] for p in pts]; ks = [p[0] - 1 for p in pts]
    Mx = mp.matrix([[x, x**2, x**3, x**4, x**5] for x in xs]); c = mp.lu_solve(Mx, mp.matrix(ks))
    kf[name] = [float(c[0]), float(c[1]), float(c[2])]
    say(f"J5 periastron advance per orbit / 2pi, {name}: k = {kf[name][0]:.5f} x + {kf[name][1]:.4f} x^2 + {kf[name][2]:.2f} x^3")
dc = kf['lift'][1] - kf['GR'][1]
G_c3 = 4.925490947e-6                              # G M_sun / c^3 in seconds
pulsars = [('double pulsar J0737-3039', 2.587, 0.10225156248*86400), ('Hulse-Taylor B1913+16', 2.828, 0.322997448918*86400)]
pts5 = []
for nm, Mt, Pb in pulsars:
    x = (G_c3*Mt*2*np.pi/Pb)**(2/3); frac = dc*x/kf['GR'][0]
    pts5.append(dict(system=nm, x=x, frac_shift=frac))
    say(f"J5 {nm}: x = {x:.2e}; the lift moves its periastron advance by a fraction {frac:+.1e} (test-mass estimate)")
ok5 = abs(kf['GR'][0] - 3) < 1e-4 and abs(kf['GR'][1] - 13.5) < 1e-2
say("J5 " + ("PASS (GR's known k = 3x + 27/2 x^2 recovered)" if ok5 else "FAIL"))
res['J5'] = dict(k=kf, dc=dc, pulsars=pts5)

# ---------------- J6 ----------------
Nc = 120
Lap = -2*np.eye(Nc) + np.eye(Nc, k=1) + np.eye(Nc, k=-1)          # sync operator on a chain, ends held
lam, vec = np.linalg.eigh(-Lap); idx = np.argsort(lam); lam, vec = lam[idx], vec[:, idx]
n = np.arange(1, 13)
ring = np.sqrt(lam[:12]); rot = lam[:12]; relax = lam[:12]
say("J6 the chain's modes (eigenvectors of sync: shapes it only scales) are sine waves with 1, 2, 3, ... humps, as on a string.")
say("J6 ratios to the first mode, n = 1..6:")
say("    ring  (rate of change has momentum, d2/dt2 = sync):  " + " ".join(f"{v:.3f}" for v in ring[:6]/ring[0]))
say("    rotate (complex dial, d/dt = i sync):              " + " ".join(f"{v:.2f}" for v in rot[:6]/rot[0]))
say("    relax (move toward neighbours, d/dt = sync):        decay rates " + " ".join(f"{v:.2f}" for v in relax[:6]/relax[0]) + ", no oscillation")
dev = [abs(ring[k]/ring[0]/(k + 1) - 1) for k in range(len(n))]
say(f"J6 ringing vs 1:2:3: off by {100*dev[1]:.3f}% at n = 2, {100*dev[5]:.2f}% at n = 6, {100*dev[11]:.2f}% at n = 12 "
    f"(the net's grain bends the series as n nears the {Nc} clocks: top mode {np.sqrt(lam[-1])/ring[0]:.0f} x the first, not {Nc}).")
# pluck and watch one clock
x0 = np.exp(-((np.arange(Nc) - 30)/4.0)**2); dt = 0.05; T = 4000
p_relax = x0.copy(); p_ring = x0.copy(); v = np.zeros(Nc); tr_relax, tr_ring = [], []
for t in range(T):
    p_relax = p_relax + dt*(Lap @ p_relax)
    v = v + dt*(Lap @ p_ring); p_ring = p_ring + dt*v
    tr_relax.append(p_relax[30]); tr_ring.append(p_ring[30])
zc = lambda tr: int(np.sum(np.diff(np.sign(np.array(tr))) != 0))
say(f"J6 pluck one spot and watch it: relax crosses zero {zc(tr_relax)} times (it just fades); ring crosses {zc(tr_ring)} times.")
# statics: all three share the same rest shape (sync's null), so gravity's static results can't tell them apart
src = np.zeros(Nc); src[60] = 1; rest = np.linalg.solve(-Lap, src)
say(f"J6 rest shape under a held clock is the same for all three (it solves sync = source): peak {rest[60]:.2f}, "
    f"straight-line fall either side, the chain's version of Newton's 1/r.")
ok6 = dev[1] < 1e-3 and zc(tr_relax) == 0 and zc(tr_ring) > 4
say("J6 " + ("PASS: frame sync rings like a plucked string at low levels only if a clock's rate of change carries momentum; "
             "the relaxing sync used so far for gravity's statics can't ring or carry a wave." if ok6 else "FAIL"))
res['J6'] = dict(n=n.tolist(), ring=(ring/ring[0]).tolist(), rotate=(rot/rot[0]).tolist(), relax=(relax/relax[0]).tolist(),
                 modes=vec[:, :4].T.tolist(), trace_relax=tr_relax[::20], trace_ring=tr_ring[::20], dt=dt*20,
                 zero_crossings=dict(relax=zc(tr_relax), ring=zc(tr_ring)), top_over_first=float(np.sqrt(lam[-1])/ring[0]))

allok = all([ok1b, ok1c, ok2, ok3, ok4, ok5, ok6])
say("ALL PASS" if allok else "SOME FAIL")
json.dump(res, open('results.json', 'w'), indent=1, default=float)
open('checks_output.txt', 'w').write("\n".join(out) + "\n")
