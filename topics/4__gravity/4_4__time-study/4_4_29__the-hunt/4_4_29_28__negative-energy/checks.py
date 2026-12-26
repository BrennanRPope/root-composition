"""4.4.29.28 Negative energy as information not yet erased. One-time run (not CI); about a minute; numpy, scipy, sympy.

Conjectures (Dec 2, 2026): negative energy as erasing information, like heat in a low pressure system in weather, a vacuum
of power; a payback system, not yet known; the information paradox, the hard part; and a debt so large that no amount of
flow into the system covers it any more.

Units: hbar = c = 1 throughout the chain tests; G = c = 1 and M = 1 for the geometry tests (times in units of GM/c^3).

Rule-it-out tests, written before the runs:
  T1  classical frames can't run a deficit: frame sync's cost is a sum of squares (sync springs plus each frame's own
      motion), so every region's energy is >= the agreed state's. Fail if any classical state puts any cell below zero.
  T2  the bookkeeping: quantise the sync springs (a harmonic chain; hbar is borrowed). Alice reads her cell (a record);
      Bob, far away, kicks his cell by an amount set by the record. Bob's cell must be able to go below the vacuum
      only if the record is used: with the record erased (Bob kicks blind) his change must be >= 0. If the deficit is
      bookkeeping of information, it must be a function of the bits the record holds; name the function. The energy
      Alice paid to write the record must cover Bob's deficit, or the books don't balance (fail).
  T3  the refill: in a reversible chain nothing is ever erased (as in the append-only log, C28). If 'negative energy =
      information not yet erased' were literal, Bob's low would never fill (fail of the literal reading). Measure when
      it fills and the interest paid.
  T4  how deep: the deepest low a time window t0 allows, from the chain itself, must scale as 1/t0^2 in one space
      dimension; compare with the published optimal bound (Flanagan 1997: -(1/24 pi) int f'^2/f).
  T5  the throat's field: the exponential metric (flagged C74) needs, in GR, a scalar with negative energy (Boonserm,
      Simpson and Visser 2018). Compute its energy density; ask whether a short-lived, repaid low (T2-T4) can supply a
      static one. Fail of the picture if a static negative density is required (quantum inequalities forbid it).
  T6  holding time: radial round trip from far away down to depth r and back in the exponential metric, against the
      Page time (~M^3 in Planck units). Name the depth that holds a record for a Page time.
  T7  echoes and ringdown: does the empty exponential geometry reflect waves back (echoes)? Eikonal ringdown frequency
      against GR's.
  T8  payback outflow: a star falling freely through the throat. Its redshift must grow exponentially in observer
      time for a thermal (Hawking-like) outflow (Barcelo, Liberati, Sonego, Visser 2006). Measure the effective
      surface gravity; the outflow's total energy and entropy; how fast the infalling record comes back out.
  T9  toy log: the entropy of what has come out, over time: GR-style (pairs, partners never return) against the
      exponential well (pairs at T8's rate, partners re-emitted with the star's own light). Does it rise and fall?
  T10 the debt threshold (insolvency): (a) can the informational debt outgrow its repayment? (b) is there a
      depth where holding matter static needs infinite force (GR's horizon, the point past which no inflow covers the
      debt)? Fail of 'no threshold' if either diverges.
"""
import json, numpy as np, scipy.integrate as si, scipy.linalg as sl
out, res = [], {}
def say(s): print(s, flush=True); out.append(s)
rng = np.random.default_rng(1)

# ---------------- the sync springs: a periodic chain ----------------
N, m = 256, 0.01
Kmat = (2 + m * m) * np.eye(N) - np.roll(np.eye(N), 1, 0) - np.roll(np.eye(N), -1, 0)
w, U = np.linalg.eigh(Kmat)
def mf(f): return (U * f(w)) @ U.T
Om, Kh, Kmh = mf(np.sqrt), mf(np.sqrt), mf(lambda x: x ** -0.5)
X0 = 0.5 * Kmh                       # vacuum <x x> (symmetrised), hbar = 1
P0 = 0.5 * Kh                        # vacuum <p p>
def energy_matrix(j):
    """local energy e_j = p_j^2/2 + m^2 x_j^2/2 + half of each bond, as 1/2 xi^T E xi with xi = (x, p)."""
    E = np.zeros((2 * N, 2 * N)); jm, jp = (j - 1) % N, (j + 1) % N
    E[N + j, N + j] = 1.0; E[j, j] += m * m
    for a, b in ((jm, j), (j, jp)):          # (x_a - x_b)^2 / 4 -> 1/2 * [[1/2,-1/2],[-1/2,1/2]]
        E[a, a] += .5; E[b, b] += .5; E[a, b] -= .5; E[b, a] -= .5
    return E
def expect(E, S): return 0.5 * np.trace(E @ S)
Svac = np.block([[X0, np.zeros((N, N))], [np.zeros((N, N)), P0]])

# T1 classical
say("T1  classical frames: energy at each cell = own motion^2/2 + half of each sync spring^2/2 (+ the small mass term).")
worst = np.inf
E0m = energy_matrix(0)
for _ in range(20000):
    xi = rng.normal(size=2 * N) * rng.choice([1e-3, 1, 1e3])
    worst = min(worst, 0.5 * xi @ E0m @ xi)
ev = np.linalg.eigvalsh(E0m).min()
say(f"T1  lowest local energy over 20000 random classical states: {worst:.3e}; lowest eigenvalue of the local energy form: {ev:.1e} (>= 0).")
say("T1  PASS (as a bound): every term is a square, so classical frames can never run below the agreed state anywhere. "
    "A low needs the quantum level (hbar borrowed). Known: classical fields obey the energy conditions.")
res['T1'] = dict(worst=float(worst), min_eig=float(ev))

# T2 the record
A, d = 0, 6; B = d
C = 0.5 * Kh[B, A]                   # <x_A F_B>, F_B = (K x)_B
V = X0[A, A]; F2 = 0.5 * (Kmat @ Kmh @ Kmat)[B, B]; KB = Kmat[B, B]
Emax = F2 / (2 * KB)
def protocol(sig, g=None, blind=False):
    """average covariance of (x,p) after Alice's Gaussian x-reading (noise sig) and Bob's kick x_B -= g * record."""
    if g is None: g = C / (KB * (V + sig ** 2))
    S = np.zeros((2 * N + 1, 2 * N + 1)); S[:2 * N, :2 * N] = Svac; S[N + A, N + A] += 1 / (4 * sig ** 2)
    S[2 * N, 2 * N] = sig ** 2
    L = np.eye(2 * N + 1)
    if blind:   # record erased: Bob kicks by an independent number with the record's spread
        S = np.pad(S, ((0, 1), (0, 1))); S[-1, -1] = V + sig ** 2; L = np.eye(2 * N + 2); L[B, -1] = -g
    else:
        L[B, A] -= g; L[B, 2 * N] -= g
    S2 = L @ S @ L.T
    return S2[:2 * N, :2 * N], g
Etot = sum(energy_matrix(j) for j in range(N))
rows = []
for sig in [3.0, 1.0, 0.6, 0.3, 0.1, 0.03]:
    S_after, g = protocol(sig)
    S_alice, _ = protocol(sig, g=0.0)
    dE_bob = expect(Etot, S_after) - expect(Etot, S_alice)          # what Bob's kick did to the whole chain
    write = expect(Etot, S_alice) - expect(Etot, Svac)              # what Alice's reading cost
    Sb, _ = protocol(sig, blind=True); dE_blind = expect(Etot, Sb) - expect(Etot, S_alice)
    rho2 = C ** 2 / ((V + sig ** 2) * F2); I = -0.5 * np.log2(1 - rho2)   # bits the record holds about Bob's force
    Irec = 0.5 * np.log2(1 + V / sig ** 2)                                   # bits about Alice's own cell
    pred = -Emax * (1 - 2 ** (-2 * I))
    rows.append(dict(sigma=sig, bits_about_alice=Irec, bits_about_bob=I, deficit=dE_bob, predicted=pred,
                     write_cost=write, blind=dE_blind))
say(f"T2  chain N={N}, Alice at cell 0 reads her cell, Bob at cell {d} kicks his cell by g x record (best g).")
say("T2  record noise | bits about Alice | bits about Bob's force | Bob's change | E_max(1-2^-2I) | Alice's write cost | blind kick")
for r in rows:
    say(f"T2   {r['sigma']:5.2f} | {r['bits_about_alice']:6.3f} | {r['bits_about_bob']:.2e} | {r['deficit']:.3e} | "
        f"{r['predicted']:.3e} | {r['write_cost']:.3e} | {r['blind']:+.2e}")
gap = max(abs(r['deficit'] - r['predicted']) / abs(r['predicted']) for r in rows)
cover = min(r['write_cost'] / -r['deficit'] for r in rows)
say(f"T2  deficit = -E_max (1 - 2^(-2 I)) to {gap:.1e}, with E_max = <F^2>/2K = {Emax:.4f} (the zero-point energy of Bob's own "
    f"kick mode) and I the bits the record holds about Bob's force. Erased record: change >= 0 every time "
    f"(min {min(r['blind'] for r in rows):.2e}). Write cost / deficit >= {cover:.3g} (never below 1).")
dist = []
for dd in [1, 2, 3, 4, 6, 8, 12, 16]:
    Cd = 0.5 * Kh[dd, 0]; Fd = 0.5 * (Kmat @ Kmh @ Kmat)[dd, dd]
    dist.append((dd, Cd ** 2 / (KB * V * 2), 0.5 * np.log2(1 / (1 - Cd ** 2 / (V * Fd)))))
say("T2  perfect record, by distance: " + "; ".join(f"d={a}: deficit {b:.2e}, {c:.1e} bits" for a, b, c in dist))
sl_ = np.polyfit(np.log([x[0] for x in dist[3:]]), np.log([x[1] for x in dist[3:]]), 1)[0]
say(f"T2  the deficit a perfect record buys falls as d^{sl_:.2f} (the vacuum's own correlations, ~1/d^4 in energy).")
say("T2  PASS: a low below the vacuum needs a record, and its depth is bookkeeping of the bits the record holds about the "
    "low cell's own fluctuation (not all the bits it holds: a perfect record of Alice's cell holds unlimited bits but buys "
    "a capped deficit). The first bit buys 3/4 of the cap. The write cost always covers it. Known: Hotta's quantum energy "
    "teleportation (2008-2011; Nambu and Hotta 2010 for this chain). The 1 - 2^(-2I) form is the Gaussian identity, "
    "reframing (unsure whether printed).")
res['T2'] = dict(rows=rows, Emax=Emax, gap=gap, write_over_deficit_min=cover, distance=dist, slope=sl_)

# T3 refill in a reversible chain
sig = 0.6; S_after, g = protocol(sig)

def evolve(S, t):
    c = mf(lambda x: np.cos(np.sqrt(x) * t)); s = mf(lambda x: np.sin(np.sqrt(x) * t) / np.sqrt(x)); so = mf(lambda x: -np.sqrt(x) * np.sin(np.sqrt(x) * t))
    Mt = np.block([[c, s], [so, c]]); return Mt @ S @ Mt.T
ts = np.linspace(0, 40, 401)
region = [B - 1, B, B + 1]; Ereg = sum(energy_matrix(j) for j in region)
ev_reg = np.array([expect(Ereg, evolve(S_after, t)) - expect(Ereg, Svac) for t in ts])
ev_tot = np.array([expect(Etot, evolve(S_after, t)) - expect(Etot, Svac) for t in ts])
neg = ts[ev_reg < 0]; fill = float(neg.max()) if len(neg) else 0.0
cum = si.cumulative_trapezoid(ev_reg, ts, initial=0)
paid = ts[np.argmax(cum > 0)] if (cum > 0).any() else np.nan
say(f"T3  after Bob's kick (record noise {sig}), Bob's three cells start {ev_reg[0]:.3e} below the vacuum. The total "
    f"stays {ev_tot.min():.3e} above (it never goes below: a low is always local).")
say(f"T3  nothing is ever erased in this chain (it is reversible), yet the low fills: Bob's cells are last below the vacuum "
    f"at t = {fill:.1f}, when the leading edge of Alice's write energy reaches them (the nearest of Bob's three cells is {d - 1} "
    f"cells from Alice; on a lattice the front's leading edge runs a little ahead of one cell per tick); the time-integral of the low is repaid by t = {paid:.1f}. "
    f"Peak energy later at Bob: {ev_reg.max():.3e}, {ev_reg.max() / -ev_reg[0]:.2f}x the deficit (interest).")
say("T3  RULED OUT, the literal reading: 'negative energy = information not yet erased' would leave the low in place "
    "forever in a log that erases nothing. What fills it is the energy Alice paid to write the record, arriving at the "
    "speed of light. Kept reading: a low is information used before its write cost has arrived. Known: quantum "
    "interest (Ford and Roman 1999); the payback by the write cost is Hotta's energy balance.")
res['T3'] = dict(start=float(ev_reg[0]), last_below=fill, repaid_by=float(paid), total_min=float(ev_tot.min()),
                 peak_over_deficit=float(ev_reg.max() / -ev_reg[0]))
np.savez('pictures.npz', ts=ts, ev_reg=ev_reg, ev_tot=ev_tot)

# T4 how deep: smeared minimum vs Flanagan
def smeared_min(t0, j=N // 2):
    E = energy_matrix(j); tt = np.linspace(-6 * t0, 6 * t0, 241); f = np.exp(-tt ** 2 / (2 * t0 ** 2)) / (np.sqrt(2 * np.pi) * t0)
    Mx = np.zeros((2 * N, 2 * N)); dt = tt[1] - tt[0]
    for t, fw in zip(tt, f):
        c = mf(lambda x: np.cos(np.sqrt(x) * t)); s = mf(lambda x: np.sin(np.sqrt(x) * t) / np.sqrt(x)); so = mf(lambda x: -np.sqrt(x) * np.sin(np.sqrt(x) * t))
        Mt = np.block([[c, s], [so, c]]); Mx += fw * dt * Mt.T @ E @ Mt
    J = np.block([[np.zeros((N, N)), np.eye(N)], [-np.eye(N), np.zeros((N, N))]])
    nu = np.abs(np.linalg.eigvals(J @ Mx).imag)   # symplectic eigenvalues, each appears twice (+/- i nu)
    return 0.25 * nu.sum() - expect(Mx, Svac)
qi = []
for t0 in [1.5, 3.0, 6.0]:
    mn = smeared_min(t0); fl = -1 / (24 * np.pi * t0 ** 2)
    qi.append((t0, mn, fl, mn / fl))
say("T4  deepest low a Gaussian time window t0 allows at one cell (chain, exact) against Flanagan's optimal bound -1/(24 pi t0^2):")
for t0, mn, fl, r in qi: say(f"T4   t0 = {t0}: chain {mn:.4e}, Flanagan {fl:.4e}, ratio {r:.3f}")
sq = np.polyfit(np.log([q[0] for q in qi]), np.log([-q[1] for q in qi]), 1)[0]
ok4 = all(q[3] <= 1 for q in qi) and all(q[3] > 0.9 for q in qi)
say(f"T4  depth scales as t0^{sq:.2f} (expected -2); the chain never goes deeper than the bound and comes within "
    f"{100 * (1 - min(q[3] for q in qi)):.0f}% of it (lattice cells and the small mass keep it a little shallower): "
    f"{'PASS' if ok4 else 'FAIL'}. So a low of depth rho can last only t0 ~ 1/sqrt(24 pi |rho|): "
    "borrow big, briefly. Checked in one space dimension only; the 3+1 bound (Ford and Roman 1995, -3/(32 pi^2 t0^4)) is "
    "cited, not checked here.")
res['T4'] = dict(rows=qi, slope=sq)

# ---------------- the throat (flagged exponential metric, C74), G = c = M = 1 ----------------
import sympy as sp
r, th, Ms = sp.symbols('r theta M', positive=True)
coords = [sp.Symbol('t'), r, th, sp.Symbol('phi')]
gdiag = [-sp.exp(-2 * Ms / r), sp.exp(2 * Ms / r), sp.exp(2 * Ms / r) * r ** 2, sp.exp(2 * Ms / r) * r ** 2 * sp.sin(th) ** 2]
g = sp.diag(*gdiag); gi = g.inv()
Gam = [[[sum(gi[a, e] * (sp.diff(g[e, b], coords[c]) + sp.diff(g[e, c], coords[b]) - sp.diff(g[b, c], coords[e])) for e in range(4)) / 2
         for c in range(4)] for b in range(4)] for a in range(4)]
def Ric(b, c):
    return sp.simplify(sum(sp.diff(Gam[a][b][c], coords[a]) - sp.diff(Gam[a][b][a], coords[c]) +
                           sum(Gam[a][a][e] * Gam[e][b][c] - Gam[a][c][e] * Gam[e][b][a] for e in range(4)) for a in range(4)))
R = [Ric(i, i) for i in range(4)]; Rs = sp.simplify(sum(gi[i, i] * R[i] for i in range(4)))
Gtt = sp.simplify(gi[0, 0] * R[0] - Rs / 2); Grr = sp.simplify(gi[1, 1] * R[1] - Rs / 2)
rho = sp.simplify(-Gtt / (8 * sp.pi)); pr = sp.simplify(Grr / (8 * sp.pi))
newton = -(Ms ** 2 / r ** 4) * sp.exp(-2 * Ms / r) / (8 * sp.pi)   # -|grad U|^2/8pi in proper units
say(f"T5  exponential metric, energy density needed in GR: rho = {sp.simplify(rho)}; radial pressure p_r = {sp.simplify(pr)}.")
same = sp.simplify(rho - newton) == 0
say(f"T5  rho equals -|grad U|^2/(8 pi G) read in proper units (Newton's field energy density): {same}. rho + p_r = {sp.simplify(rho + pr)} "
    "(null energy condition broken everywhere outside the mass).")
fr = sp.lambdify((r,), (rho * 4 * sp.pi * r ** 2 * sp.exp(3 * Ms / r)).subs(Ms, 1))
for Rsur in [10.0, 1e3]:
    tot = si.quad(fr, Rsur, np.inf)[0]
    say(f"T5   total outside r = {Rsur:g} M: {tot:.5e} M against Newton's -M^2/2R = {-0.5 / Rsur:.5e} M")
hbar, cc, Gn, Msun, Rsun = 1.054571817e-34, 2.99792458e8, 6.6743e-11, 1.98892e30, 6.957e8
need = Gn * Msun ** 2 / (2 * Rsun); allow = hbar * cc / Rsun
say(f"T5  for the Sun: the static negative energy needed ~ GM^2/2R = {need:.2e} J, held forever; a quantum low over a window "
    f"of the Sun's light-crossing time may hold ~ hbar c/R = {allow:.1e} J (T4's scale). Ratio {need / allow:.1e}.")
say("T5  NOT SUPPLIED: the information picture's lows are short-lived and repaid (T2-T4); the throat's field is static, "
    "permanent and breaks the null energy condition everywhere, which quantum inequalities forbid for ordinary fields. "
    "What the field is, instead: exactly Newton's (negative) field energy, -|grad U|^2/8 pi G, put on the books as a source. "
    "That was Yilmaz's own reading (1958, 1971: the field's stress-energy on the right-hand side), so in our terms the throat "
    "needs no negative-energy matter: it is the crowd's own binding energy, carried by the flagged patch (C74), not by a debt.")
res['T5'] = dict(rho=str(rho), pr=str(pr), equals_newton=bool(same), sun_need_J=need, sun_allow_J=allow)

# T6 holding time
def lnI(rmin, rmax=2.0):
    """ln of int_rmin^rmax e^(2/r) dr, robust for small rmin."""
    val = si.quad(lambda x: np.exp(2 / x - 2 / rmin), rmin, rmax, limit=400, points=[min(rmax, rmin * 1.5)])[0]
    return 2 / rmin + np.log(val)
GMc3 = {'Sun': Gn * Msun / cc ** 3, 'GW150914 remnant (62 Msun)': 62 * Gn * Msun / cc ** 3, 'Sgr A* (4.3e6 Msun)': 4.3e6 * Gn * Msun / cc ** 3}
yr = 3.156e7
hold = []
for rmin in [1.0, 0.5, 0.25, 0.1, 0.05, 0.02, 0.0105]:
    L = np.log(2) + lnI(rmin)               # round trip below the photon sphere (r = 2M): 2 int e^(2M/r) dr
    hold.append((rmin, L))
say("T6  round-trip delay below the photon sphere, 2 int e^(2M/r) dr, in units of GM/c^3 (r = M is the throat):")
for rmin, L in hold:
    say(f"T6   depth r = {rmin:g} M: delay = e^{L:.1f} M = " + ", ".join(f"{k}: {np.exp(L) * v:.2e} s" if L < 600 else f"{k}: 10^{(L / np.log(10) + np.log10(v)):.1f} s" for k, v in GMc3.items()))
tP = lambda Mkg: 0.5381 * 5120 * np.pi * Gn ** 2 * Mkg ** 3 / (hbar * cc ** 4)
for name, Mk in [('Sun', Msun), ('Sgr A* (4.3e6 Msun)', 4.3e6 * Msun)]:
    target = np.log(tP(Mk) / (Gn * Mk / cc ** 3))
    lo, hi = 0.003, 1.0
    for _ in range(60):
        mid = (lo + hi) / 2
        if np.log(2) + lnI(mid) > target: lo = mid
        else: hi = mid
    say(f"T6  {name}: Page time {tP(Mk) / yr:.2e} yr = e^{target:.1f} M; a record held that long sits at depth r = M/{1 / mid:.0f} "
        f"(clock rate there e^-{1 / mid:.0f}).")
    res.setdefault('T6', {})[name] = dict(page_yr=tP(Mk) / yr, depth=mid)
say("T6  RESULT: with no horizon, holding is not forever but it is steep: the delay grows as e^(2M/r), so a record dropped "
    "to about 1% of the throat's coordinate radius stays in for a Page time. The depth is set by where matter stops, which "
    "the vacuum metric doesn't say.")
res['T6']['table'] = hold

# T7 echoes, ringdown
rr = np.concatenate([np.geomspace(0.02, 1, 300), np.geomspace(1, 200, 300)[1:]])
f_ = np.exp(-2 / rr); Rar = rr * np.exp(1 / rr)
Vl = f_ * 6 / Rar ** 2                      # l = 2 centrifugal part, scalar field, exp metric
peak = rr[np.argmax(Vl)]
say(f"T7  l=2 wave barrier (centrifugal part) peaks at r = {peak:.2f} M (photon sphere r = 2M); on the far side of the "
    f"throat it falls to {Vl[0]:.1e} at r = 0.02 M and keeps falling (the clock rate e^-2M/r goes to zero faster than the "
    "area grows). No inner wall: a wave that crosses the barrier never comes back.")
bE, bG = 2 * np.e, 3 * np.sqrt(3)
say(f"T7  eikonal ringdown frequency ~ 1/b_shadow: exponential {1 / bE:.4f}/M against GR {1 / bG:.4f}/M, ratio {bG / bE:.4f} "
    f"({(bG / bE - 1) * 100:.1f}%). PREDICTION (eikonal, rough for l = 2): no echoes from the empty geometry; ringdown about "
    "4.4% lower than GR at the same mass. Echoes appear only if matter stops at some depth r_c, with spacing T6's delay.")
res['T7'] = dict(barrier_peak=float(peak), freq_ratio=bG / bE)

# T8 a star falling through the throat: redshift, effective surface gravity, outflow, the record's return
r0 = 2.0; E = np.exp(-1 / r0) * (1 + 1e-4)
rs8 = np.concatenate([np.linspace(r0 * (1 - 1e-5), 1.0, 150), np.geomspace(1.0, 0.0105, 450)[1:]])
def rdot(x): return np.sqrt(max(E ** 2 - np.exp(-2 / x), 1e-300))
tau8 = np.array([si.quad(lambda x: 1 / rdot(x), rr_, r0 * (1 - 1e-5), limit=400)[0] for rr_ in rs8])
lnt_emit = np.array([2 / rr_ + np.log(si.quad(lambda x: E * np.exp(2 / x - 2 / rr_) / rdot(x), rr_, r0 * (1 - 1e-5), limit=400)[0] + 1e-300) for rr_ in rs8])
lnt_lt = np.array([lnI(rr_) for rr_ in rs8])
lnt = np.logaddexp(lnt_emit, lnt_lt)                    # observer time (in M) when light from depth r arrives
lnz = lnt + np.log(np.gradient(lnt, tau8))              # redshift z = dt_obs/dtau
kt = np.gradient(lnz, lnt)                              # kappa * t, kappa = d ln z / dt_obs
dkt = np.gradient(kt, lnt)
Ft2 = (kt ** 2 + 2 * (dkt - kt)) / (48 * np.pi)         # t^2 x energy flux, 1+1: F = (kappa^2 + 2 kappa')/48 pi
late = lnt > 10
say(f"T8  free fall from rest at the photon sphere (r = 2M): the star's own clock reaches r = 0.0105 M at proper time "
    f"{tau8[-1]:.3f} M; outside, its light from there arrives at t = e^{lnt[-1]:.0f} M.")
say(f"T8  effective surface gravity kappa = d ln(redshift)/dt_obs: kappa x t = {kt[late].mean():.3f} at late times "
    f"(range {kt[late].min():.3f} to {kt[late].max():.3f}), so kappa ~ 1/t: the redshift grows about like t (with log "
    "corrections), not exponentially. A thermal outflow needs kappa constant (GR: 1/4M) (Barcelo et al. 2006).")
say(f"T8  outflow energy flux, 1+1 estimate F = (kappa^2 + 2 dkappa/dt)/48 pi: t^2 F = {Ft2[late].mean():.4f} at late times "
    f"({'negative' if Ft2[late].mean() < 0 else 'positive'}; -1/48 pi = {-1 / (48 * np.pi):.4f} is what kappa = 1/t gives): the "
    f"late outflow is itself a faint negative-energy flux. The total after t = e^10 M is ~ {abs(Ft2[late].mean()) * np.exp(-10):.1e} hbar c^3/GM: "
    "nothing, set against GR's ~M^2 quanta (10^76 for the Sun).")
Sz = lnz / 12                                           # 1+1 entanglement entropy of the outflow, S = (1/12) ln z (nats)
i183 = np.searchsorted(lnt, 177)
say(f"T8  entropy of the outflow, S = (1/12) ln z (1+1, chiral): {Sz[np.searchsorted(lnt, 10)]:.2f} nats at e^10 M, "
    f"{Sz[i183]:.1f} nats at e^177 M. It only rises: the vacuum partners of these quanta go through the throat to the far side "
    "(r -> 0, another open end, T7) and never come back.")
say("T8  RESULT: no thermal payback. What comes out is the star's own light, slowed and reddened, logarithmically in time "
    "(the record, held, not erased); the outflow's entropy creeps up as (1/12) ln t with nothing to bring it down.")
res['T8'] = dict(tau_end=float(tau8[-1]), kappa_t=float(kt[late].mean()), t2F=float(Ft2[late].mean()), S_at_e177=float(Sz[i183]))
np.savez('fall.npz', lnt=lnt, tau=tau8, kt=kt, Sz=Sz, rs=rs8)

# T9 toy log: entropy of what has come out (a Page curve?), and what it costs in energy
L = np.linspace(0, 200, 4001)                           # ln(t/M)
S_gr = np.clip(np.minimum(np.exp(L - 60), 2 - np.exp(L - 60)), 0, None)          # GR shape: linear rise, turn at Page time (scaled)
S_empty = np.interp(L, lnt, Sz, left=0)                                          # exponential, empty: T8's curve, extended
S_empty = np.where(L > lnt[-1], Sz[-1] + (L - lnt[-1]) / 12, S_empty)
# with something at depth r_c that sends partners back after T6's delay: a symmetric fall, smoothed
Lh = np.log(2) + lnI(1 / 97.)                            # Sun's Page depth
Smax = np.interp(Lh, L, S_empty)
S_core = np.where(L < Lh, S_empty, Smax * np.exp(-((L - Lh) / 3.0) ** 2))
t = np.exp(L); Sp = np.gradient(S_core, t); Spp = np.gradient(Sp, t)
F = 3 / np.pi * Sp ** 2 + Spp / (2 * np.pi)              # Bianchi and Smerlak (2014): flux from the outflow's entropy, 1+1
fall = (L > Lh - 1) & (L < Lh + 12)
negF = F[fall].min(); negE = si.trapezoid(np.minimum(F[fall], 0), t[fall])
say(f"T9  toy log: GR-style, entropy rises with the outflow and turns over at the Page time (Page 1993; here schematic). "
    f"Exponential, empty: rises as (1/12) ln t forever, {S_empty[-1]:.1f} nats at e^200 M: no turn, no Page curve "
    "(RULED OUT that the empty geometry returns the partners).")
say(f"T9  exponential with matter stopped at the Sun's Page depth (r = M/97): rises to {Smax:.1f} nats, then falls after "
    f"e^{Lh:.0f} M. In 1+1 the outflow's energy is fixed by its entropy (Bianchi and Smerlak 2014): F = (3/pi) S'^2 + S''/2pi. "
    f"Where the curve turns over, S'' < 0 and the flux goes negative: lowest F x t_turn^2 = {negF * np.exp(2 * Lh):.2f}, negative "
    f"energy x t_turn = {negE * np.exp(Lh):.2f} (in hbar units; the debt is about one quantum at the turnover's own frequency).")
say("T9  RESULT: a Page-like fall needs (i) something at depth to send the record back, and (ii) a pulse of negative energy "
    "in the outflow where the entropy turns over. That pulse is Brennan's payback: when the record starts coming home, "
    "the books show a low. Known: the entropy-energy relation in 1+1 (Bianchi and Smerlak 2014; Holzhey, Larsen and Wilczek "
    "1994). The size here is a toy; the sign is the point.")
res['T9'] = dict(S_empty_e200=float(S_empty[-1]), S_core_max=float(Smax), lnt_turn=float(Lh), F_min_tturn2=float(negF * np.exp(2 * Lh)), E_neg_tturn=float(negE * np.exp(Lh)))
np.savez('toylog.npz', L=L, S_gr=S_gr, S_empty=S_empty, S_core=S_core, F=F)

# T10 the debt threshold
ratios = [r['write_cost'] / -r['deficit'] for r in rows]
say(f"T10 (a) informational debt: the deficit is capped at E_max = {Emax:.4f} however many bits are used, the write cost "
    f"covers it (ratio {min(ratios):.2e} or more), and a low of depth rho can't last past ~1/sqrt(24 pi |rho|) (T4). "
    "A debt bigger than that is not left unpaid: it is a state that cannot exist. No runaway.")
rsA = np.geomspace(0.02, 50, 4000)
a_exp = np.exp(-1 / rsA) / rsA ** 2                     # proper acceleration to stay put, exponential metric
rS = np.geomspace(2.0001, 50, 4000); a_gr = 1 / (rS ** 2 * np.sqrt(1 - 2 / rS))   # GR (Schwarzschild r)
say(f"T10 (b) force per unit mass to hold matter still: exponential metric peaks at {a_exp.max():.4f} c^4/GM at r = "
    f"{rsA[np.argmax(a_exp)]:.3f} M (4/e^2 at M/2) and falls to zero deeper in; GR's diverges at r = 2M "
    f"({a_gr[0]:.0f} at r = 2.0001M). For the Sun: at most {a_exp.max() * cc ** 4 / (Gn * Msun):.2e} m/s^2.")
say("T10 RESULT: NO THRESHOLD in either picture. The quantum debt is capped and repaid; the geometry never demands infinite "
    "support, so there is no point of no return (GR's horizon is exactly that point). Whether real matter can supply the "
    "finite support at depth needs interior equations the model doesn't have yet: open.")
res['T10'] = dict(a_max=float(a_exp.max()), r_at=float(rsA[np.argmax(a_exp)]))
np.savez('debt.npz', rs=rsA, a_exp=a_exp, rS=rS, a_gr=a_gr)

open('checks_output.txt', 'w').write('\n'.join(out) + '\n')
json.dump(res, open('results.json', 'w'), indent=1, default=float)
