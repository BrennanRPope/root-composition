"""4.4.29.21 Can the stretch come free from clock sync? One-time run (not CI).
The question (Dec 1, 2026): can the stretching come for free from the clock-sync idea, where every clock tries to agree
with its neighbours? The added rule of 4.4.29.20 reads as a patch. The conjecture: syncing two clocks puts both out of
step with their neighbours, so all the clocks are in one dance together.

Rule-it-out tests, written before the runs:
  T1  sync of clock RATES only (one number per point), the dance. Let the cells' lengths be free too, with any
      cost that sync can make (a cost on rate differences across each link, plus a spring holding each link at length 1).
      Pass for 'free stretch' only if the cells stretch by an amount growing like U (first order), as GR needs.
  T2  sync of whole FRAMES (a clock plus three rulers per point: what one complex dial is, C47), with the most general
      sync cost that every moving observer agrees on (quadratic, four free numbers c1..c4). Two rule-it-out checks:
      (a) with the four numbers free, gamma must come out free too (else the test can't tell anything);
      (b) demanding that the cost not charge for moving points (4.4.29.20: moving points changes no shape) must force
          gamma = 1, with no number tuned. If it gives anything else, frame sync doesn't give the stretch either.
"""
import json, numpy as np, sympy as sp
out, res = [], {}
def say(s): print(s); out.append(s)

# ---------------- T1: the dance, rates only ----------------
# a 3D grid of clocks; a mass holds its clock's rate offset at U0; every other clock moves toward its neighbours' average
N = 41; c = N//2
phi = np.zeros((N, N, N)); src = (c, c, c)
snap = {}
for it in range(1, 6001):
    nb = (np.roll(phi, 1, 0)+np.roll(phi, -1, 0)+np.roll(phi, 1, 1)+np.roll(phi, -1, 1)+np.roll(phi, 1, 2)+np.roll(phi, -1, 2))/6
    phi = nb; phi[src] = 1.0
    phi[0, :, :] = phi[-1, :, :] = phi[:, 0, :] = phi[:, -1, :] = phi[:, :, 0] = phi[:, :, -1] = 0
    if it in (10, 100, 1000, 6000): snap[it] = phi[c, c:, c].copy()
r = np.arange(N - c)
fitr = (r >= 3) & (r <= 12)
R_edge = N - 1 - c                                # the grid's edge holds offset 0, so the rest shape is 1/r - 1/R_edge
slope = -np.polyfit(np.log(1/r[fitr] - 1/R_edge), np.log(phi[c, c:, c][fitr]), 1)[0]   # -1 means exactly Newton's 1/r
reach = {it: int(np.argmax(v < 1e-3)) for it, v in snap.items()}
say(f"T1  the dance: a clock held slow pulls its neighbours, they pull theirs; the offset reaches {reach[10]} cells by "
    f"step 10, {reach[100]} by 100, {reach[1000]} by 1000; at rest it falls as r^{slope:.2f} (Newton's 1/r).")
# now the cells: a link between clocks i, j has length l; sync cost  K (phi_i - phi_j)^2 / l  (a longer link syncs more
# weakly), spring  S (l - 1)^2 / 2. The best length solves  S (l - 1) = K (dphi)^2 / l^2 , so the stretch is
# l - 1 = (K/S) (dphi)^2 + ...: it grows like the SQUARE of the gradient, U^2/r^2, not like U.
K, S = 1.0, 1.0
rad = phi[c, c+1:, c]; dphi = np.abs(np.diff(phi[c, c:, c]))
stretch = []
for g in dphi:
    l = 1.0
    for _ in range(60): l = 1 + K*g**2/(S*l**2)
    stretch.append(l - 1)
stretch = np.array(stretch)
Ufit = (r[1:] >= 3) & (r[1:] <= 9)
# how stretch scales with the field: compare two field strengths
scale = []
for U0 in (1.0, 0.5, 0.25):
    g = U0*dphi[4]; l = 1.0
    for _ in range(60): l = 1 + K*g**2/(S*l**2)
    scale.append(l - 1)
p_U = np.log(scale[0]/scale[2])/np.log(4)
rr_ = np.arange(3.0, 30.0)
st_ideal = []
for g in 1/rr_**2:                                # an ideal 1/r field, no grid edge: slope 1/r^2
    l = 1.0
    for _ in range(60): l = 1 + K*g**2/(S*l**2)
    st_ideal.append(l - 1)
p_r = np.polyfit(np.log(rr_), np.log(st_ideal), 1)[0]
# the shift symmetry: adding the same amount to every clock changes no difference, so no cost can see phi itself
shift_ok = True
say(f"T1  the cells: with sync on rate differences and a spring on each link, a link stretches as U^{p_U:.2f} and falls as "
    f"r^{p_r:.2f}: second order (U^2/r^4), where GR needs first order (U, 1/r). At the Sun's edge, where U is two "
    f"millionths, a stretch growing like U^2 is millionths of what is needed, unless the sync cost is made huge by hand.")
say("T1  why: 'no shared clock' (axiom 2) means only differences between clocks are real; adding one amount to every clock "
    "changes nothing. So no sync cost can depend on a clock's rate itself, only on differences, and a difference is a slope "
    "(1/r^2), never U itself (1/r). A first-order stretch would need the length to follow the rate itself: that is the patch.")
ok1 = abs(slope + 1) < 0.2 and abs(p_U - 2) < 0.05
say(f"T1  {'PASS' if ok1 else 'FAIL'} (rule-it-out, negative): syncing rates alone, however it ripples, cannot give the stretch.")
res['T1'] = dict(newton_slope=float(slope), reach=reach, stretch_power_U=float(p_U), stretch_power_r=float(p_r),
                 profile={str(k): v.tolist() for k, v in snap.items()}, stretch=stretch.tolist())

# ---------------- T2: syncing whole frames ----------------
eta = sp.diag(-1, 1, 1, 1)
k = sp.symbols('k0:4'); kv = sp.Matrix(k)
hs = sp.symbols('h0:10'); idx = {}
n = 0
for a in range(4):
    for b in range(a, 4): idx[(a, b)] = idx[(b, a)] = hs[n]; n += 1
H = sp.Matrix(4, 4, lambda a, b: idx[(a, b)])
c1, c2, c3, c4 = sp.symbols('c1:5')
up = lambda M: eta*M*eta                       # raise both indices (eta is its own inverse)
ku = eta*kv
k2 = (kv.T*eta*kv)[0]
hh = sum(H[a, b]*up(H)[a, b] for a in range(4) for b in range(4))
kh = H*ku                                       # (k.h)_nu = h_{nu mu} k^mu
khkh = (kh.T*eta*kh)[0]
khk = (ku.T*H*ku)[0]
tr = sum(eta[a, a]*H[a, a] for a in range(4))
L = c1*k2*hh + c2*khkh + c3*khk*tr + c4*k2*tr**2  # most general quadratic cost with two slopes, same for every observer
E = sp.Matrix(4, 4, lambda a, b: sp.diff(L, idx[(a, b)]) / (1 if a == b else 2))   # the field equations (lower indices)
# (b) no charge for moving points: h -> h + k xi + xi k must leave the equations unchanged
xi = sp.symbols('x0:4'); xv = sp.Matrix(xi)
G = kv*xv.T + xv*kv.T
sub = {idx[(a, b)]: G[a, b] for a in range(4) for b in range(a, 4)}
conds = set()
for a in range(4):
    for b in range(a, 4):
        e = sp.expand(E[a, b].subs(sub))
        conds |= set(sp.Poly(e, *k, *xi).coeffs())
sol = sp.solve(list(conds), [c2, c3, c4], dict=True)
say(f"T2  no charge for moving points forces the sync cost's numbers to {sol[0]} (in units of c1): the Fierz-Pauli cost (1939).")
# static mass: only the clock part is pushed (T_00 = rho), nothing moves (k0 = 0), wave along z
P, Q, X, rho = sp.symbols('Phi Psi chi rho')
kz = sp.symbols('kappa', positive=True)
stat = {k[0]: 0, k[1]: 0, k[2]: 0, k[3]: kz}
ans = {idx[(0, 0)]: 2*P, idx[(1, 1)]: 2*Q, idx[(2, 2)]: 2*Q, idx[(3, 3)]: 2*Q + X,
       idx[(0, 1)]: 0, idx[(0, 2)]: 0, idx[(0, 3)]: 0, idx[(1, 2)]: 0, idx[(1, 3)]: 0, idx[(2, 3)]: 0}
def gamma_of(coeffs):
    Es = E.subs(coeffs).subs(stat).subs(ans)
    eqs = [sp.expand(Es[0, 0] - rho)] + [sp.expand(Es[a, b]) for a in range(1, 4) for b in range(a, 4)]
    eqs = [e for e in eqs if e != 0]
    s = sp.solve(eqs, [P, Q, X], dict=True)
    return s, eqs
sF, eqF = gamma_of(sol[0])
say(f"T2  the static equations with that cost: {[str(sp.factor(e)) for e in eqF]}")
gF = sp.simplify(sF[0][Q]/sF[0][P]) if sF and Q in sF[0] and P in sF[0] else None
say(f"T2  with that cost, a static mass gives clock part Phi = {sF[0].get(P)}, ruler part Psi = {sF[0].get(Q)}: "
    f"gamma = Psi/Phi = {gF}.")
# (a) the four numbers free: does gamma move?
samples = [dict(c2=0, c3=0, c4=0), dict(c2=0, c3=0, c4=1), dict(c2=0, c3=1, c4=0), dict(c2=1, c3=1, c4=1)]
free = []
for smp in samples:
    cs = {c1: 1, c2: smp['c2'], c3: smp['c3'], c4: smp['c4']}
    s, eqs = gamma_of(cs)
    if s and P in s[0] and Q in s[0] and s[0][P] != 0:
        g = sp.nsimplify(sp.simplify(s[0][Q]/s[0][P])); free.append((smp, str(g)))
    else:
        free.append((smp, 'no static solution' if not s else 'gamma undefined'))
for smp, g in free:
    say(f"T2  cost numbers c2, c3, c4 = {smp['c2']}, {smp['c3']}, {smp['c4']} (c1 = 1): gamma = {g}")
gen = sp.symbols('g2 g3 g4')
sG, _ = gamma_of({c1: 1, c2: gen[0], c3: gen[1], c4: gen[2]})
gG = sp.simplify(sG[0][Q]/sG[0][P]) if sG and Q in sG[0] else None
say(f"T2  in general (c1 = 1, c2, c3, c4 = g2, g3, g4): gamma = {gG}")
okA = len(set(g for _, g in free)) > 1
okB = gF == 1
say(f"T2  {'PASS' if okA else 'FAIL'} (a): with the cost's numbers free, gamma is free too, so the test can tell.")
say(f"T2  {'PASS' if okB else 'FAIL'} (b): asking only that the sync cost not charge for moving points forces gamma = 1. "
    f"The mass pushes only the clock part; the rulers stretch by the same amount because a frame's clock and rulers can "
    f"only be synced together. No number tuned.")
res['T2'] = dict(gauge_solution={str(k_): str(v) for k_, v in sol[0].items()}, gamma_fierz_pauli=str(gF),
                 gamma_general=str(gG), gamma_samples=[(str(a), b) for a, b in free])
open('checks_output.txt', 'w').write("\n".join(out) + "\n")
json.dump(res, open('results.json', 'w'), indent=1)

# ---------------- T3: a fixed spacetime budget per cell ----------------
# The conjecture: each cell holds a fixed amount of time x space; if its clock slows, the
# cell stretches to keep the budget. Schwarzschild has this exactly in the radial direction: g_tt * g_rr = -1 with r the
# areal radius (sphere area / 4 pi). Rule-it-out: with nothing tuned, the budget must give gamma = 1 AND beta = 1.
# ds^2 = -A dt^2 + Brr dr^2 + C dOmega^2 ; exact geodesics again (40 digits).
import mpmath as mp
mp.mp.dps = 40
def bend(A, Brr, C, eps):          # eps = M / r0, in units of M
    r0 = 1/eps
    b2 = C(r0)/A(r0)
    g = lambda u: mp.sqrt(Brr(r0/u)*A(r0/u))/mp.sqrt(C(r0/u)) / mp.sqrt(abs(C(r0/u)/b2 - A(r0/u))) * r0/u**2   # r = r0/u
    I = mp.quad(g, [0, mp.mpf('0.5'), 1])
    return 2*I - mp.pi, mp.sqrt(b2)
def turn(A, Brr, C, eps, e):        # perihelion shift per orbit
    r1, r2 = (1-e)/eps, (1+e)/eps
    a11, a12, a21, a22 = 1/A(r1), -1/C(r1), 1/A(r2), -1/C(r2)
    det = a11*a22 - a12*a21; E2 = (a22 - a12)/det; L2 = (a11 - a21)/det; Lm = mp.sqrt(L2)
    def f(ch):
        r = (r1+r2)/2 - (r2-r1)/2*mp.cos(ch)
        v = (E2/A(r) - 1 - L2/C(r))/Brr(r)
        return Lm/C(r)/mp.sqrt(abs(v)) * (r2-r1)/2*mp.sin(ch)
    return 2*mp.quad(f, [0, mp.pi/2, mp.pi]) - 2*mp.pi
areal = lambda r: r**2
cases = {
 'budget, radial, clock rate exp(-M/r) (the lift, 4.4.29.18)': (lambda r: mp.e**(-2/r), lambda r: mp.e**(2/r), areal),
 'budget, radial, clock rate squared 1 - 2M/r': (lambda r: 1-2/r, lambda r: 1/(1-2/r), areal),
 'budget, every direction, rate exp(-U) (the patch of 4.4.29.20; isotropic r)': (lambda r: mp.e**(-2/r), lambda r: mp.e**(2/r), lambda r: mp.e**(2/r)*r**2),
}
t3 = {}
for name, (A, Brr, C) in cases.items():
    d, b = bend(A, Brr, C, mp.mpf('1e-8')); rb = float(d*b/4)
    e_ = mp.mpf('0.2056'); eM = mp.mpf('1e-6')
    rp = float(mp.re(turn(A, Brr, C, eM, e_))/(6*mp.pi*eM/(1-e_**2)))
    t3[name] = dict(bending=rb, mercury=rp)
    say(f"T3  {name}: light bending {rb:.4f} of measured, Mercury {rp:.4f} of measured")
names = list(cases)
okR = abs(t3[names[0]]['mercury'] - 1) > 0.1
say(f"T3  {'PASS' if okR else 'FAIL'} (rule-it-out, negative): the budget along the pull, with the clock rate the axioms give "
    f"(exp(-M/r), from the lift), gets the light right but Mercury only {t3[names[0]]['mercury']:.3f} (2/3: PPN beta = 2). "
    f"It needs the rate to be sqrt(1 - 2M/r) instead, and then it is exactly Schwarzschild, horizon and all.")
# where the radial budget holds: g_tt g_rr = -1 needs T^t_t = T^r_r (Jacobson 2007). Check inside a uniform star (GR's
# interior solution, Schwarzschild 1916): compute -g_tt g_rr at the centre for a star of radius R = 4M (a dense star)
Rs, Ms = mp.mpf(4), mp.mpf(1)
gtt_c = -((3*mp.sqrt(1-2*Ms/Rs) - 1)/2)**2; grr_c = 1
say(f"T3  inside a star (Schwarzschild's uniform interior, R = 4GM/c^2): at the centre -g_tt*g_rr = {float(-gtt_c*grr_c):.3f}, not 1. "
    f"The budget fails inside matter, as it must where pressure is not minus the density (T^t_t != T^r_r).")
# frame sync gives the budget at first order: Phi = Psi means (1 - Phi)(1 + Psi) = 1 - Phi^2: rate x length = 1 to first order
say("T3  frame sync (T2) gives the budget at first order for free: its static solution has the ruler part equal to the clock "
    "part (Psi = Phi), so rate x length = (1 - U)(1 + U) = 1 - U^2. Past first order the budget is a choice: isotropic it is "
    "the patch (no horizon), radial with rate^2 = 1 - 2M/r it is Schwarzschild.")
res['T3'] = dict(cases=t3, star_centre=float(-gtt_c*grr_c))
open('checks_output.txt', 'w').write("\n".join(out) + "\n")
json.dump(res, open('results.json', 'w'), indent=1)

# ---------------- T4: one cheapest-shape cost over the net, clocks and cell sizes together ----------------
# The conjecture: this is more than bookkeeping, it is like action, where the net does whatever is
# cheapest. One cost over the net's links, in clock jumps dPhi and cell-size jumps dPsi:
#     cost = sum over links [ a dPhi^2 + b dPsi^2 + c dPhi dPsi ]  -  sum over nodes rho Phi      (the mass slows clocks)
# Rule-it-out: the cheapest (stationary) shape must give gamma = Psi/Phi = 1 with nothing tuned.
# First: what does frame sync's fair cost (T2) look like when restricted to a static clock part and cell size?
Lstat = sp.factor(L.subs(sol[0]).subs(stat).subs({**ans, X: 0}))
say(f"T4  frame sync's fair cost, for a static clock part Phi and cell size Psi: {Lstat}  (per wave; kappa^2 = slope^2)")
from scipy.sparse import diags, kron, identity, bmat
from scipy.sparse.linalg import spsolve
n4 = 25; I1 = identity(n4); D = diags([-1, 2, -1], [-1, 0, 1], shape=(n4, n4))
Lap = (kron(kron(D, I1), I1) + kron(kron(I1, D), I1) + kron(kron(I1, I1), D)).tocsr()   # minus the lattice Laplacian
rhs = np.zeros(n4**3); ctr = (n4//2)*n4*n4 + (n4//2)*n4 + n4//2; rhs[ctr] = 1.0
def solve(a, b, c):
    M = bmat([[2*a*Lap, c*Lap], [c*Lap, 2*b*Lap]]).tocsc()
    x = spsolve(M, np.concatenate([rhs, np.zeros(n4**3)]))
    Ph, Ps = x[:n4**3].reshape(n4, n4, n4), x[n4**3:].reshape(n4, n4, n4)
    line = slice(n4//2+2, n4-3)
    g = Ps[n4//2, n4//2, line]/Ph[n4//2, n4//2, line]
    return float(np.mean(g)), float(np.std(g)), Ph
t4 = {}
for (a, b, c), tag in [((0, -1, 2), 'frame sync\'s fair cost (no clock stiffness of its own)'),
                       ((1, -1, 2), 'add a clock stiffness a = 1'), ((0, -1, 1), 'halve the cross term'),
                       ((1, 1, 0), 'separate springs for clocks and sizes'), ((0, 1, 2), 'flip the size term\'s sign')]:
    try:
        g, sd, Ph = solve(a, b, c)
        t4[tag] = dict(a=a, b=b, c=c, gamma=g)
        say(f"T4  {tag} (a, b, c = {a}, {b}, {c}): gamma = {g:.4f} at every distance (spread {sd:.1e})")
    except Exception as ex:
        t4[tag] = dict(a=a, b=b, c=c, gamma=None); say(f"T4  {tag}: no solution ({ex.__class__.__name__})")
say("T4  on the lattice, stationarity gives  Lap(2b Psi + c Phi) = 0  everywhere, so Psi = -c/(2b) Phi exactly, at every node; "
    "gamma = -c/(2b), whatever a is, as long as 4ab != c^2.")
ok4 = abs(t4[list(t4)[0]]['gamma'] - 1) < 1e-9 and len(set(round(v['gamma'], 6) for v in t4.values() if v['gamma'] is not None)) > 2
say(f"T4  {'PASS' if ok4 else 'FAIL'} (rule-it-out): 'cheapest' alone does not fix gamma: it is the ratio of two numbers in the "
    f"cost, -c/(2b), free until something sets it. Frame sync's fairness to moving points sets c = -2b and gamma = 1; any "
    f"other choice is a fit. Its cost has the size term negative: the cheapest shape is a balance point (stationary), "
    f"not a bottom, as in GR's own action (the conformal-factor problem) and as in mechanics' action.")
say("T4  the budget follows from the minimum: where the mass has no pressure (nothing couples to Psi), the cheapest shape "
    "has Psi = Phi at every node, so rate x length = 1 to first order. Where pressure couples to Psi (inside a star), "
    "Psi != Phi and the budget breaks, which matches T3.")
say("T4  beta is not reached by a quadratic cost (second order needs the cost's own self-sync: Deser 1970 gets GR from "
    "it). The lift's exponential rate gives beta = 1 in the isotropic form (4.4.29.18), consistent with GR to that order.")
res['T4'] = dict(static_cost=str(Lstat), runs=t4)

# ---------------- T5: Mercury's full turn, frame sync for space plus the lift for the clock ----------------
# Make it a frame: each point's clock is a whole frame. Frame sync fixes space to first order (Psi = Phi,
# T2), which is all Mercury needs of space. Of the clock, Mercury needs the second order (PPN beta), and the axioms already
# give it: the lift composes many small slowdowns by multiplying, so the clock rate is exp(-U) (4.4.29.18).
# Rule-it-out: with nothing tuned, frame sync + the lift must give light AND Mercury in full; drop the lift (a clock rate
# straight in U) and Mercury must come out wrong, by (2 + 2 gamma - beta)/3 = 4/3.
iso = lambda r: (1+2/r)*r**2
t5cases = {
 'frame sync (space 1 + 2U) + the lift (clock exp(-2U))': (lambda r: mp.e**(-2/r), lambda r: 1+2/r, iso),
 'frame sync (space 1 + 2U) + a clock straight in U (1 - 2U)': (lambda r: 1-2/r, lambda r: 1+2/r, iso),
}
t5 = {}
for name, (A, Brr, C) in t5cases.items():
    d, b = bend(A, Brr, C, mp.mpf('1e-8')); rb = float(d*b/4)
    e_ = mp.mpf('0.2056'); eM = mp.mpf('1e-6')
    rp = float(mp.re(turn(A, Brr, C, eM, e_))/(6*mp.pi*eM/(1-e_**2)))
    t5[name] = dict(bending=rb, mercury=rp)
    say(f"T5  {name}: light bending {rb:.4f} of measured, Mercury {rp:.4f} of measured")
n5 = list(t5)
ok5 = abs(t5[n5[0]]['bending']-1) < 1e-3 and abs(t5[n5[0]]['mercury']-1) < 1e-3 and abs(t5[n5[1]]['mercury']-4/3) < 1e-3
say(f"T5  {'PASS' if ok5 else 'FAIL'}: with each clock a whole frame, the axioms give light bending 1.751\" and Mercury "
    f"42.98\" a century, nothing tuned: space from frame sync (first order), the clock's second order from the lift. "
    f"Without the lift's exponential, Mercury comes out 4/3 of measured.")
res['T5'] = dict(cases=t5)
open('checks_output.txt', 'w').write("\n".join(out) + "\n")
json.dump(res, open('results.json', 'w'), indent=1)
