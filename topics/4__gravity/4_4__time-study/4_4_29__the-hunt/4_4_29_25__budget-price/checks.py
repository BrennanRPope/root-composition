"""4.4.29.25 The price of the cell budget. One-time run (not CI); about a minute; numpy and scipy.

Goal (Dec 1, 2026): use game theory and economics on particle interactions, with the field as the game and the particles as
the players, and economic tools such as supply and demand to look for things that have a price. The price is of the
overall supply. Prices can differ between players, and differ from the universal price, because a player doesn't know the
universal price until it arrives: each one checks only its neighbours' prices, not every price in the universe.

Every price below is the Lagrange multiplier (shadow price) of a budget: how much the best total cost changes if one cell
gets one more unit. Every update is nearest-neighbour only: no global price anywhere in the model.

Rule-it-out tests, written before the runs:
  T1  the supply budget (mass-energy, kept fixed by the axioms' shift symmetry, Gauss). Sync is a network flow: the pull's
      flux J on links, with supply rho at each cell. Its shadow price at a cell must equal the clock offset there
      (Newton's potential), checked by adding one unit at a cell and redoing the whole problem (envelope theorem), and for
      gravity's sign the price of one more unit of energy must be 1 + Phi, the clock rate. Fail if the price is anything
      else, or depends on cells far away beyond what the potential already carries.
  T2  the frame budget (rate x length = 1, 4.4.29.21). (a) On the lattice, with frame sync's fair cost and the budget
      imposed at every cell, its price must be zero where nothing pushes on the rulers; where something does push, the
      price must be found and named. A control with an unfair cost must give a nonzero, spread-out price, or the test
      can't tell. (b) In a dense star (exact GR), the budget's leak rate must be set by a local quantity; name it.
  T3  local prices of heat, neighbours only (the conjecture above). Cells with their own clocks (rate N = e^(-U), the lift)
      trade energy only with neighbours; a packet's energy is redshifted by the ratio of clock rates. Two candidate
      'one prices': the same local temperature everywhere, or the same temperature times clock rate (Tolman 1930). The
      right one must maximise total entropy with the conserved energy fixed; the other must leave a trade that both sides
      would take (an arbitrage), or the test can't tell.
  T4  news of a price travels: a supply appears at t = 0; with neighbour-only updates, no cell farther than the news can
      have reached may change at all (exactly zero), and behind the front the prices must settle toward Newton's 1/r.
  T5  what can't settle: exchange rates on links, repriced only by neighbour arbitrage. Every loop's product must be
      unchanged by any repricing (else 'held turns' are not real), the gradient part must go to zero, and a held turn
      must stay.
  T6  game theory: each cell a player choosing its own clock offset to cut its own cost (neighbours only). With mutual
      sync, every selfish move must lower one shared potential and the Nash equilibrium must be the cheapest state
      (price of anarchy zero). With one-sided sync, Nash must differ from the cheapest state, or game theory adds nothing
      anywhere.
"""
import json, time, sys, numpy as np, scipy.sparse as sps, scipy.sparse.linalg as spl
_t0 = time.time()
out, res = [], {}
def say(s): print(s, flush=True); out.append(s); print(f'   [{time.time()-_t0:.0f}s]', file=sys.stderr, flush=True)
pics = {}

def lap3(n):
    """graph Laplacian of an n^3 grid of cells; the grid is surrounded by cells held at 0 (the far market)."""
    e = np.ones(n); D = sps.diags([-e[:-1], 2*e, -e[:-1]], [-1, 0, 1])
    I = sps.identity(n)
    return (sps.kron(sps.kron(D, I), I) + sps.kron(sps.kron(I, D), I) + sps.kron(sps.kron(I, I), D)).tocsc()

def incidence3(n):
    """links between neighbouring cells (and from edge cells out to the held far market): node x link matrix A."""
    idx = np.arange(n**3).reshape(n, n, n); rows, cols, vals = [], [], []; m = 0
    for ax in range(3):
        for s in range(-1, n):                      # link from layer s to s+1 along ax; s=-1 and s=n-1 touch the boundary
            for a in range(n):
                for b in range(n):
                    def node(t):
                        if t < 0 or t >= n: return None
                        p = [a, b]; p.insert(ax, t); return idx[tuple(p)]
                    i, j = node(s), node(s+1)
                    if i is not None: rows.append(i); cols.append(m); vals.append(1.0)
                    if j is not None: rows.append(j); cols.append(m); vals.append(-1.0)
                    m += 1
    return sps.csc_matrix((vals, (rows, cols)), shape=(n**3, m))

# ---------------- T1: the supply budget and its price ----------------
n = 21; c = n//2; A = incidence3(n); L = (A @ A.T).tocsc()
assert abs(L - lap3(n)).max() < 1e-12
rho = np.zeros(n**3); ctr = np.ravel_multi_index((c, c, c), (n, n, n)); rho[ctr] = 1.0
def solve_flow(rho):
    # min 1/2 |J|^2 subject to A J = rho (supply = net outflow at every cell): KKT gives J = A^T lam, L lam = rho
    lam = spl.spsolve(L, rho); J = A.T @ lam
    return lam, J, 0.5*J @ J
lam, J, V = solve_flow(rho)
flow_err = np.abs(A @ J - rho).max()
# envelope theorem: price = change of the best cost when one cell gets eps more supply, the whole problem redone
env = []
for off in [(0, 0, 0), (1, 0, 0), (3, 2, 0), (6, 0, 0), (9, 9, 9)]:
    k = np.ravel_multi_index((c+off[0], c+off[1], c+off[2]), (n, n, n)); eps = 1e-3
    rp = rho.copy(); rp[k] += eps; rm = rho.copy(); rm[k] -= eps
    env.append(((solve_flow(rp)[2] - solve_flow(rm)[2])/(2*eps)) / lam[k] - 1)
r = np.array([np.linalg.norm(np.array(np.unravel_index(i, (n, n, n))) - c) for i in range(n**3)])
lam3 = lam.reshape(n, n, n); prof = lam3[c, c:, c]; rr = np.arange(n - c)
newton = 1/(4*np.pi*rr[2:7]); fit_ratio = prof[2:7]/newton
say(f"T1  the supply budget as a market: flux J on links, supply = net outflow at every cell (worst mismatch {flow_err:.1e}). "
    f"Its shadow prices obey the clock-sync equation (Lap lam = rho), so each cell's price is its clock offset; one unit "
    f"added and the whole problem re-solved changes the best cost by the price there to within "
    f"{max(abs(e) for e in env):.1e} (five cells, centre to corner). Goods flow from high price to low: J = price difference "
    f"on every link (worst {np.abs(J - A.T@lam).max():.1e}).")
say(f"T1  the price falls like Newton's potential: lam(r) x 4 pi r = {', '.join(f'{x:.3f}' for x in fit_ratio)} at r = 2..6 "
    f"(1 is Newton's 1/(4 pi r); it dips below toward the edge, where the far market is held at 0).")
# gravity's sign: like supplies attract, so the field's share of the total enters with a minus sign
G = 1e-3; masses = rho*1.0; masses[np.ravel_multi_index((c+4, c, c), (n, n, n))] = 0.5
def total_energy(m):
    Phi = -4*np.pi*G*spl.spsolve(L, m)                 # clock offset (Phi = log of the clock rate, to first order)
    return m.sum() + 0.5*m @ Phi, Phi
E0, Phi0 = total_energy(masses); pr = []
for off in [(0, 0, 0), (4, 0, 0), (2, 1, 0), (8, 8, 0)]:
    k = np.ravel_multi_index((c+off[0], c+off[1], c+off[2]), (n, n, n)); eps = 1e-7
    m2 = masses.copy(); m2[k] += eps; E2, _ = total_energy(m2)
    pr.append(((E2 - E0)/eps, 1 + Phi0[k]))
say("T1  gravity's sign (like supplies attract): adding one unit of energy at a cell adds (price, clock rate 1 + Phi) = "
    + "; ".join(f"({a:.7f}, {b:.7f})" for a, b in pr) + " to the total. The price of energy at a cell is its clock rate.")
ok1 = flow_err < 1e-10 and max(abs(e) for e in env) < 1e-4 and all(abs(a - b) < 1e-8 for a, b in pr)
# the measured side: the price of energy at height h relative to the ground is the clock-rate ratio
c_ = 299792458.0; g = 9.80665; GM = 3.986004418e14; Re = 6.371e6; rgps = 26561.75e3
pr_pound = g*22.5/c_**2
gps = GM*(1/Re - 1/rgps)/c_**2*86400e6
say(f"T1  measured: a unit of energy 22.5 m up is worth 1 + {pr_pound:.3e} of one on the ground (Pound and Rebka's tower; "
    f"Pound and Snider 1965 measured 0.9990 +/- 0.0076 of this). At GPS height the clocks run fast by {gps:.1f} microseconds "
    f"a day from this alone (the GPS correction is 45.7). Gravity Probe A (1976) matched to about 1 part in 10^4.")
say(f"T1  {'PASS' if ok1 else 'FAIL'}: the supply budget's price at each cell is the clock offset there; for gravity the "
    "price of one more unit of energy is 1 + Phi, the clock rate, which the lift makes e^Phi. Measured as gravitational "
    "redshift. (Known: in GR's own bookkeeping, ADM 1959-62, the clock rate (lapse) is the Lagrange multiplier of the "
    "energy budget per cell.)")
res["T1"] = dict(envelope_rel_err=float(max(abs(e) for e in env)), newton_ratio=[float(x) for x in fit_ratio],
                 energy_price=[[float(a), float(b)] for a, b in pr], pound_rebka=pr_pound, gps_us_per_day=gps, passed=bool(ok1))
pics["T1_lam_slice"] = lam3[:, :, c]; pics["T1_prof"] = prof

# ---------------- T2a: the frame budget on the lattice ----------------
n2 = 19; c2 = n2//2; L2 = lap3(n2); N2 = n2**3; I2 = sps.identity(N2)
def frame_budget(b, cc, rho, sig):
    # E = b Psi'L Psi + cc Phi'L Psi - rho.Phi - sig.Psi + lam.(Psi - Phi); unknowns (Phi, Psi, lam)
    Z = sps.csc_matrix((N2, N2))
    K = sps.bmat([[Z, cc*L2, -I2], [cc*L2, 2*b*L2, I2], [-I2, I2, Z]]).tocsc()
    sol = spl.spsolve(K, np.concatenate([rho, sig, np.zeros(N2)]))
    return sol[:N2], sol[N2:2*N2], sol[2*N2:]
rho2 = np.zeros(N2); rho2[np.ravel_multi_index((c2, c2, c2), (n2,)*3)] = 1.0
sig = np.zeros(N2)
for off in [(4, 0, 0), (4, 1, 0), (5, 0, 0)]:
    sig[np.ravel_multi_index((c2+off[0], c2+off[1], c2+off[2]), (n2,)*3)] = 0.3     # a push on the rulers in three cells
b = -1.0; fair = -2*b
_, _, lam_free = frame_budget(b, fair, rho2, np.zeros(N2))
_, _, lam_push = frame_budget(b, fair, rho2, sig)
_, _, lam_unfair = frame_budget(b, 0.75*fair, rho2, np.zeros(N2))
say(f"T2a frame budget imposed at every cell, fair cost, nothing pushing on the rulers: largest price {np.abs(lam_free).max():.1e}. "
    f"The budget is free: the cheapest state already keeps it, so holding it costs nothing (complementary slackness).")
say(f"T2a push on the rulers in three cells (strength 0.3): price = push at every cell, worst gap {np.abs(lam_push - sig).max():.1e}; "
    f"cells with no push have price {np.abs(lam_push[sig == 0]).max():.1e}. The price is local: it sits exactly where the push is.")
spread = int((np.abs(lam_unfair) > 1e-9).sum())
say(f"T2a control, unfair cost (cross term at three quarters): price {np.abs(lam_unfair).max():.2f} with nothing pushing on "
    f"the rulers, nonzero in {spread} cell(s), the mass's own: the test can tell. (In every case the lattice operator "
    f"cancels and the price is local: lam = c/(2(b+c)) x push + (c/(2(b+c)) - 1) x supply.)")
ok2a = np.abs(lam_free).max() < 1e-10 and np.abs(lam_push - sig).max() < 1e-10 and np.abs(lam_unfair).max() > 1e-3
res["T2a"] = dict(price_free=float(np.abs(lam_free).max()), price_minus_push=float(np.abs(lam_push - sig).max()),
                  unfair_price=float(np.abs(lam_unfair).max()), unfair_cells=int(spread), passed=bool(ok2a))
pics["T2_push"] = lam_push.reshape((n2,)*3)[:, :, c2]; pics["T2_unfair"] = lam_unfair.reshape((n2,)*3)[:, :, c2]
say(f"T2a {'PASS' if ok2a else 'FAIL'}: the frame budget's price is zero where nothing pushes on the rulers and equals the "
    "push (the stress) where something does. It is a price that never needs paying in empty space.")

# ---------------- T2b: the frame budget in a dense star (exact GR) ----------------
M, R = 1.0, 4.0                                   # 2M/R = 0.5, Schwarzschild's uniform-density interior
rho0 = 3*M/(4*np.pi*R**3); C = 2*M/R
rg = np.linspace(1e-4, R, 4001); hh = 1 - 2*M*rg**2/R**3
f = (1.5*np.sqrt(1 - C) - 0.5*np.sqrt(hh))**2
p = rho0*(np.sqrt(hh) - np.sqrt(1 - C))/(3*np.sqrt(1 - C) - np.sqrt(hh))
budget = f/hh                                      # rate^2 x radial length^2 = -g_tt g_rr
leak = 8*np.pi*rg*(rho0 + p)/hh
from scipy.integrate import cumulative_trapezoid
pred = np.exp(-(cumulative_trapezoid(leak[::-1], rg[::-1], initial=0)[::-1]*-1))   # integrate from R inward
err2b = np.abs(np.log(budget) - np.log(pred)).max()
say(f"T2b dense star (2GM/Rc^2 = 0.5): rate x length at the centre = {np.sqrt(budget[0]):.3f}^2 = {budget[0]:.3f} (the 0.31 of 4.4.29.21). "
    f"Its leak obeys d ln(-g_tt g_rr)/dr = 8 pi G r (rho + p)/h exactly (worst gap over the star {err2b:.1e}); outside, rho + p = 0 "
    f"and nothing leaks.")
say("T2b so the price of holding the budget inside matter is rho + p, the enthalpy density, which thermodynamics splits as "
    "rho + p = T s + mu n (Euler's relation): temperature per unit entropy plus chemical potential per particle.")
# check the split on two textbook gases
a_rad = 1.0; T = 2.0; rho_r = a_rad*T**4; p_r = rho_r/3; s_r = 4/3*a_rad*T**3
kF = 1.7; m_e = 1.0                                # cold relativistic Fermi gas (units hbar = c = 1, two spin states)
k = np.linspace(0, kF, 200001); Ek = np.sqrt(k**2 + m_e**2)
n_f = kF**3/(3*np.pi**2); rho_f = np.trapezoid(Ek*k**2, k)/np.pi**2; p_f = np.trapezoid(k**4/Ek, k)/(3*np.pi**2)
mu_f = np.sqrt(kF**2 + m_e**2)
say(f"T2b check of the split: light (mu = 0): rho + p = {rho_r + p_r:.6f}, T s = {T*s_r:.6f}. Cold Fermi gas (T = 0): "
    f"rho + p = {rho_f + p_f:.6f}, mu n = {mu_f*n_f:.6f}.")
ok2b = err2b < 1e-5 and abs(rho_r + p_r - T*s_r) < 1e-12 and abs(rho_f + p_f - mu_f*n_f) < 1e-6
say(f"T2b {'PASS' if ok2b else 'FAIL'}: in a real star the budget leaks at a rate set by rho + p alone, at each radius; "
    "its price is temperature for heat and chemical potential for particles. For ordinary matter mu is almost all rest "
    "energy (mc^2), so the price per particle is about its mass.")
res["T2b"] = dict(centre_budget=float(budget[0]), identity_err=float(err2b), passed=bool(ok2b))
pics["T2b_r"] = rg; pics["T2b_budget"] = budget; pics["T2b_price"] = (rho0 + p)/rho0

# ---------------- T3: local prices of heat, neighbours only ----------------
ncell = 40; x = np.arange(ncell); U = 0.7*x/(ncell - 1)      # cell 0 at the top, cell 39 deep in the well
Nc = np.exp(-U)                                               # clock rate from the lift
Cv = 1.0
rng = np.random.default_rng(1); E_init = rng.uniform(0.5, 2.0, ncell)
def run(rule, steps=200000, kappa=0.2):
    E = E_init.copy(); drops = 0
    for t in range(steps):
        for parity in (0, 1):
            T = E/Cv                                   # read the neighbours' current temperatures
            i = np.arange(parity, ncell - 1, 2); j = i + 1
            if rule == "naive": d = kappa*(T[i] - T[j])          # equalise local temperatures
            else: d = kappa*(T[i]*Nc[i] - T[j]*Nc[j])/Nc[i]       # equalise temperature x clock rate
            send_i = d > 0
            # i -> j: leaves i as d (i's units), arrives in j as d*N_i/N_j; j -> i: leaves j as |d|*N_i/N_j, arrives as |d|
            out_i = np.where(send_i, d, 0.0); out_j = np.where(send_i, 0.0, -d*Nc[i]/Nc[j])
            dS = (-out_i/E[i] + out_i*Nc[i]/Nc[j]/E[j]) + (-out_j/E[j] + out_j*Nc[j]/Nc[i]/E[i])
            drops += int((dS < -1e-12*np.abs(out_i + out_j)).sum())
            E[i] += -out_i + out_j*Nc[j]/Nc[i]; E[j] += -out_j + out_i*Nc[i]/Nc[j]
        if t > 1000 and t % 1000 == 0:
            T = E/Cv; target = (T*Nc) if rule != "naive" else T
            if np.ptp(target)/target.mean() < 1e-12: break
    return E, drops
Q = (Nc*E_init).sum()                                         # conserved: energy counted on the far clock
def entropy(E): return (Cv*np.log(E)).sum()
E_max = Q/Nc/ncell                                            # max entropy at fixed Q: Cv/E_i = beta N_i  ->  T_i N_i equal
E_a, drops_a = run("naive"); E_b, drops_b = run("tolman")
TN_a, TN_b = E_a/Cv*Nc, E_b/Cv*Nc
say(f"T3  {ncell} cells down a well, clock rates {Nc[0]:.2f} at the top to {Nc[-1]:.2f} at the bottom; each trades heat only "
    f"with its neighbours, and a packet arrives redshifted by the ratio of their clocks. Energy on the far clock is kept: "
    f"{Q:.9f} -> {(Nc*E_a).sum():.9f} (same local T) and {(Nc*E_b).sum():.9f} (same T x rate).")
say(f"T3  rule 'same local temperature': settles with T spread {np.ptp(E_a)/E_a.mean():.1e}, entropy {entropy(E_a):.6f}; "
    f"{drops_a} trades lowered the total entropy on the way (a perpetual-motion leak).")
say(f"T3  rule 'same temperature x clock rate': settles with T x rate spread {np.ptp(TN_b)/TN_b.mean():.1e}, entropy "
    f"{entropy(E_b):.6f}; the most any state with the same kept energy can have is {entropy(E_max):.6f}; trades that lowered "
    f"entropy: {drops_b}. Local temperatures run from {E_b[0]:.3f} at the top to {E_b[-1]:.3f} at the bottom: hotter where "
    f"clocks are slow.")
# an arbitrage left by the naive rule: move a bit of heat between the top and its neighbour
i0 = 0; dE = 1e-4
gain = (-dE/E_a[i0] + dE*Nc[i0]/Nc[i0+1]/E_a[i0+1]) if Nc[i0] > Nc[i0+1] else 0
gain2 = -dE/E_a[i0+1] + dE*Nc[i0+1]/Nc[i0]/E_a[i0]
gain_down = -dE/E_a[0] + dE*Nc[0]/Nc[1]/E_a[1]
say(f"T3  the 'same local temperature' state leaves an arbitrage: let {dE} of heat fall from cell 0 to cell 1 (it arrives "
    f"blueshifted) and total entropy rises by {gain_down:.2e}; in the Tolman state the same trade changes it by "
    f"{(-dE/E_b[0] + dE*Nc[0]/Nc[1]/E_b[1]):.1e}.")
ok3 = abs(entropy(E_b) - entropy(E_max)) < 1e-9 and drops_b == 0 and drops_a > 0 and entropy(E_a) < entropy(E_max) - 1e-6 and gain_down > 0
say(f"T3  {'PASS' if ok3 else 'FAIL'}: prices differ between players and settle to the same price only once each is read "
    "on the far clock: local temperature x clock rate is the one price (Tolman 1930); the local price of energy, 1/T, is "
    "proportional to the clock rate. Neighbour-only trading reaches it with no global price anywhere.")
res["T3"] = dict(Q=float(Q), S_naive=float(entropy(E_a)), S_tolman=float(entropy(E_b)), S_max=float(entropy(E_max)),
                 entropy_drops_naive=drops_a, entropy_drops_tolman=drops_b, passed=bool(ok3))
pics["T3_N"] = Nc; pics["T3_Ea"] = E_a; pics["T3_Eb"] = E_b; pics["T3_E0"] = E_init

# ---------------- T4: news of a price travels ----------------
n4 = 61; c4 = n4//2; P = np.zeros((n4,)*3); src4 = (c4, c4, c4)
ii = np.indices((n4,)*3); taxi = np.abs(ii - c4).sum(0); eucl = np.sqrt(((ii - c4)**2).sum(0))
def nbsum(Z):
    s = np.zeros_like(Z)
    s[1:] += Z[:-1]; s[:-1] += Z[1:]; s[:, 1:] += Z[:, :-1]; s[:, :-1] += Z[:, 1:]; s[:, :, 1:] += Z[:, :, :-1]; s[:, :, :-1] += Z[:, :, 1:]
    return s
src = np.zeros((n4,)*3); src[src4] = 1.0
snaps, cone_leak = {}, 0.0
for t in range(1, 241):
    P = (nbsum(P) + src)/6                      # best response: my price = neighbours' average + my own supply
    cone_leak = max(cone_leak, np.abs(P[taxi > t]).max() if (taxi > t).any() else 0.0)
    if t in (10, 30, 80, 240): snaps[t] = P[:, :, c4].copy()
steady = spl.cg(lap3(n4), src.ravel(), rtol=1e-12, maxiter=20000)[0].reshape((n4,)*3)
say(f"T4  a supply appears at the centre at t = 0; each tick every cell looks only at its six neighbours. Largest change "
    f"anywhere the news can't have reached yet: {cone_leak:.1e}. The news front is a diamond, not a sphere: on a cubic net "
    f"news moves one link per tick, so its reach is a taxicab distance.")
rows = []
for t in (10, 30, 80, 240):
    sl = snaps[t][c4, c4:]; st = steady[c4, c4:, c4]
    rows.append(f"t={t}: r=3 {sl[3]/st[3]:.2f}, r=8 {sl[8]/st[8]:.2f}")
say("T4  averaging only (no momentum), price / settled price behind the front: " + "; ".join(rows) + ". It settles, but "
    "slowly, like heat spreading: the near cells first.")
# with momentum (a wave): prices overshoot and keep moving, like a market with inertia
dt = 0.5; damp = 0.15; Pw = np.zeros((n4,)*3); Pold = Pw.copy(); front_amp = []; wsn = {}
for t in range(1, 121):
    lapP = nbsum(Pw) - 6*Pw
    Pnew = (2*Pw - (1 - damp*dt/2)*Pold + dt**2*(lapP + src))/(1 + damp*dt/2)
    Pold, Pw = Pw, Pnew
    tt = t*dt
    if (eucl > tt + 3).any(): front_amp.append(np.abs(Pw[eucl > tt + 3]).max())
    if t in (20, 60, 120): wsn[t] = Pw[:, :, c4].copy()
inside = (eucl[:, :, c4] >= 3) & (eucl[:, :, c4] <= 0.5*120*dt)
wratio = (wsn[120][inside]/steady[:, :, c4][inside])
say(f"T4  with momentum (prices that keep moving, a wave at one cell per unit time, lightly damped): by t = 60, behind the "
    f"front (3 <= r <= 30) price / settled price = {wratio.mean():.3f} +/- {wratio.std():.3f}; ahead of the light front the "
    f"largest price is {max(front_amp):.1e} (the lattice's own spread past c, tiny).")
ok4 = cone_leak == 0.0 and abs(wratio.mean() - 1) < 0.05
say(f"T4  {'PASS' if ok4 else 'FAIL'}: with neighbour-only updates no cell knows a price before the news can reach it, and "
    "behind the front the prices settle to Newton's 1/r. A price with momentum (a wave) gets there right behind the front, "
    "which is how a retarded field behaves.")
res["T4"] = dict(cone_leak=float(cone_leak), wave_ratio_mean=float(wratio.mean()), wave_ratio_std=float(wratio.std()),
                 passed=bool(ok4))
for t, v in snaps.items(): pics[f"T4_avg_{t}"] = v
for t, v in wsn.items(): pics[f"T4_wave_{t}"] = v
pics["T4_steady"] = steady[:, :, c4]

# ---------------- T5: what can't settle: loops ----------------
m5 = 24; rng = np.random.default_rng(7)
H = rng.normal(0, 0.3, (m5, m5 - 1)); Vv = rng.normal(0, 0.3, (m5 - 1, m5))   # log exchange rates on links
def plaq(H, Vv): return H[:-1, :] + Vv[:, 1:] - H[1:, :] - Vv[:, :-1]
def reprice(H, Vv, sweeps=6000):
    q = np.zeros((m5, m5))
    for s in range(sweeps):
        for parity in (0, 1):
            acc = np.zeros((m5, m5)); cnt = np.zeros((m5, m5))
            acc[:, :-1] += q[:, 1:] - H; cnt[:, :-1] += 1        # right neighbour: q_j - rate
            acc[:, 1:] += q[:, :-1] + H; cnt[:, 1:] += 1          # left
            acc[:-1, :] += q[1:, :] - Vv; cnt[:-1, :] += 1
            acc[1:, :] += q[:-1, :] + Vv; cnt[1:, :] += 1
            mask = ((np.indices((m5, m5)).sum(0) % 2) == parity)
            q[mask] = (acc/cnt)[mask]
    return H - (q[:, 1:] - q[:, :-1]), Vv - (q[1:, :] - q[:-1, :])
Hr, Vr = reprice(H, Vv)
loop_err = np.abs(plaq(Hr, Vr) - plaq(H, Vv)).max()
# a pure gradient: rates that come from prices
qtrue = rng.normal(0, 1, (m5, m5)); Hg = qtrue[:, 1:] - qtrue[:, :-1]; Vg = qtrue[1:, :] - qtrue[:-1, :]
Hgr, Vgr = reprice(Hg, Vg)
grad_left = max(np.abs(Hgr).max(), np.abs(Vgr).max())
# one held turn: a whole turn (2 pi) held around one plaquette at the centre
Hh = np.zeros((m5, m5 - 1)); Vh = np.zeros((m5 - 1, m5)); cc5 = m5//2
Hh[:cc5, cc5 - 1] = 2*np.pi                                   # a cut from the top edge down to the centre loop: only that loop holds the turn
Hhr, Vhr = reprice(Hh, Vh)
held = plaq(Hhr, Vhr)
resid = np.sqrt((np.pad(Hhr, ((0, 0), (0, 1)))**2 + np.pad(Vhr, ((0, 1), (0, 0)))**2))
say(f"T5  random exchange rates on {2*m5*(m5-1)} links, repriced only by neighbour arbitrage: every loop's product is "
    f"unchanged (worst change {loop_err:.1e}); rates that came from prices are traded down to {grad_left:.1e}.")
say(f"T5  a turn held around one loop: after repricing that loop still holds {held[cc5-1, cc5-1]/(2*np.pi):.6f} of a turn and "
    f"every other loop holds {np.abs(np.delete(held.ravel(), (cc5-1)*(m5-1)+cc5-1)).max():.1e}; the mispricing it leaves "
    f"spreads around it and falls with distance (like a whirl).")
ok5 = loop_err < 1e-9 and grad_left < 1e-6 and abs(held[cc5-1, cc5-1] - 2*np.pi) < 1e-9
say(f"T5  {'PASS' if ok5 else 'FAIL'}: what local prices can't settle is exactly the turns held around loops: a permanent "
    "arbitrage cycle that no repricing removes. These are the kept turn counts of 4.4.29.14 and 4.4.29.18's loop "
    "invariant. (Known: arbitrage as the curvature of exchange rates, Ilinski 1997, Malaney 1996.)")
res["T5"] = dict(loop_change=float(loop_err), gradient_left=float(grad_left), held_turn=float(held[cc5-1, cc5-1]/(2*np.pi)),
                 passed=bool(ok5))
pics["T5_resid"] = resid

# ---------------- T6: game theory ----------------
m6 = 21; c6 = m6//2; rng = np.random.default_rng(3)
src6 = np.zeros((m6, m6)); src6[c6, c6] = 1.0
def costs(x, wR, wL, wU, wD):
    xp = np.pad(x, 1)                              # outside the board, offsets are 0 (the far market)
    return (wR*(x - xp[1:-1, 2:])**2 + wL*(x - xp[1:-1, :-2])**2 + wU*(x - xp[:-2, 1:-1])**2 + wD*(x - xp[2:, 1:-1])**2
            - src6*x)
def potential(x):                                   # mutual sync: one link counted once
    xp = np.pad(x, 1)
    return ((x - xp[1:-1, 2:])**2).sum() + ((xp[1:-1, 1:2] - x[:, :1])**2).sum() + ((x - xp[2:, 1:-1])**2).sum() \
        + ((xp[1:2, 1:-1] - x[:1, :])**2).sum() - (src6*x).sum()
def best_response(wR, wL, wU, wD, sweeps=4000, track=False):
    x = rng.normal(0, 0.05, (m6, m6)); P_hist = []; rises = 0; checked = 0
    colour = np.indices((m6, m6)).sum(0) % 2
    for s_ in range(sweeps):
        for par in (0, 1):
            xp = np.pad(x, 1)
            num = wR*xp[1:-1, 2:] + wL*xp[1:-1, :-2] + wU*xp[:-2, 1:-1] + wD*xp[2:, 1:-1] + src6/2
            P0 = potential(x) if track else None
            x = np.where(colour == par, num/(wR + wL + wU + wD), x)
            if track: checked += 1; rises += int(potential(x) > P0 + 1e-13)
        if track: P_hist.append(potential(x))
    return x, P_hist, rises
x_nash, P_hist, rises = best_response(1, 1, 1, 1, sweeps=1500, track=True)
Lg = (sps.kron(sps.diags([-np.ones(m6-1), 2*np.ones(m6), -np.ones(m6-1)], [-1, 0, 1]), sps.identity(m6))
      + sps.kron(sps.identity(m6), sps.diags([-np.ones(m6-1), 2*np.ones(m6), -np.ones(m6-1)], [-1, 0, 1]))).tocsc()
x_opt = spl.spsolve(2*Lg, src6.ravel()).reshape(m6, m6)         # min of the potential
gap_sym = np.abs(x_nash - x_opt).max()
say(f"T6  mutual sync as a game: each cell picks its own clock offset to cut its own cost, looking only at its four "
    f"neighbours. Rounds of selfish moves that raised the shared potential: {rises} (of {2*1500} rounds). Best responses settle "
    f"on the cheapest state: worst gap {gap_sym:.1e}. Nash equilibrium = cheapest state; nothing is wasted.")
def social_matrix(wR, wL, wU, wD):
    # sum of every player's cost = x'Qx - rho.x; each player's own terms counted with that player's weights
    idx = np.arange(m6*m6).reshape(m6, m6); rows, cols, vals = [], [], []
    def add(i, j, w):
        rows.append(i); cols.append(i); vals.append(w)
        if j is not None:
            rows.extend([j, i, j]); cols.extend([j, j, i]); vals.extend([w, -w, -w])
    for a_ in range(m6):
        for b_ in range(m6):
            i = idx[a_, b_]
            add(i, idx[a_, b_+1] if b_ + 1 < m6 else None, wR); add(i, idx[a_, b_-1] if b_ > 0 else None, wL)
            add(i, idx[a_-1, b_] if a_ > 0 else None, wU); add(i, idx[a_+1, b_] if a_ + 1 < m6 else None, wD)
    return sps.csc_matrix((vals, (rows, cols)), shape=(m6*m6, m6*m6))
waste = []
for a in (0.0, 0.2, 0.4, 0.6, 0.8):
    xn, _, _ = best_response(1 + a, 1 - a, 1, 1, sweeps=2500)
    soc = lambda x: costs(x, 1 + a, 1 - a, 1, 1).sum()
    xs = spl.spsolve(2*social_matrix(1 + a, 1 - a, 1, 1), src6.ravel()).reshape(m6, m6)   # least sum of the players' bills
    waste.append((a, (soc(xn) - soc(xs))/abs(soc(xs)), float(np.abs(xn - x_opt).max())))
say(f"T6  the sum of the players' bills is not the field's energy: each cell pays for its whole links, so the bills count "
    f"every shared link twice. Even with mutual sync, the state with the least total bill differs from Nash, and Nash's total "
    f"bill is {waste[0][1]*100:.0f}% above it. That is the old factor of 1/2 in a pair's energy (each pair's energy is not "
    f"owned by either), not waste: nature minimises the shared potential, the energy counted once, and Nash does too.")
say("T6  one-sided sync (a cell weighs its right neighbour by 1 + a and its left by 1 - a; its neighbours don't return "
    "the favour; no shared potential exists): Nash vs the mutual field: "
    + "; ".join(f"a = {a:.1f}: gap {g:.3f}" for a, w, g in waste) + ". The equilibrium drifts: a different field.")
ok6 = rises == 0 and gap_sym < 1e-8 and waste[0][2] < 1e-8 and waste[-1][2] > 1e-2 and 0.8 < waste[0][1] <= 1.0 + 1e-9
say(f"T6  {'PASS' if ok6 else 'FAIL'}: with mutual sync (what axiom 3 says) the field is a potential game (Monderer and "
    "Shapley 1996): selfish neighbour-only moves only ever lower the field's energy and stop at the cheapest state, so the "
    "frame-sync state is the Nash equilibrium. Game theory adds a route (no planner, no global price) and the reminder "
    "that the energy is shared, not owned, but no new state. Only one-sided sync would give a different equilibrium, and "
    "the axioms don't have it.")
res["T6"] = dict(potential_rises=rises, nash_vs_opt=float(gap_sym), bills_above_least=float(waste[0][1]),
                 onesided_gap=[[a, g] for a, w, g in waste], passed=bool(ok6))
pics["T6_P"] = np.array(P_hist[:80]); pics["T6_gap"] = np.array([[a, g] for a, w, g in waste])

open("checks_output.txt", "w").write("\n".join(out) + "\n")
json.dump(res, open("results.json", "w"), indent=1)
np.savez_compressed("pictures.npz", **{k: np.asarray(v, dtype=np.float32) for k, v in pics.items()})
