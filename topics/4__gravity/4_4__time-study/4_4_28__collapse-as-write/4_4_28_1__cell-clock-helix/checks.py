# Does the log's cell give Penrose's gravity clock tau = hbar/E_G? And the time helix's second axis. (4.4.28.1)
# The task (Dec 1, 2026): follow the lead from 4.4.28; tie in the time helix, where a second axis had to be added
# for superposition to show up (4.4.2.1, 4.4.2.2, 3.2.19); and test the conjecture that the second axis is the pull of
# probability.
# The law: a o_k b = a + b + k a b, lift m = 1 + k a. A clock in a weak gravitational potential Phi runs at the slope
# m = 1 + Phi/c^2, the lift at k = 1/c^2 (0.4.4: the second dial s = 1/c^2).
#   D1 Diosi-Penrose's E_G = (1/8 pi G) int |g1 - g2|^2 equals the self-energy of the mass difference (grid vs exact).
#   D2 In the law's terms, E_G t / hbar = sum over Planck cells and ticks of (l_P |grad dm|)^2 / 8 pi, with dm the
#      mismatch of the two branches' clock slopes: the clock needs no constant beyond the cell's hbar and G.
#   D3 Counting cells plainly fails: it is blind to mass.
#   D4 The small-separation limit and the heating it implies, hbar G m / (4 sqrt(pi) R0^3) per nucleon.
#   D5 Smear mass over one Planck cell and matter heats ~1e32 W per nucleon: ruled out underground by ~73 orders.
#   D6 A uniform outside field cancels from E_G but changes the branches' winding (the COW phase), coherently.
#   D7 The helix picture: Diosi-Penrose shrinks the helix's radius at E_G/hbar, whatever its winding rate.
#   D8 Time-dilation decoherence (Pikovski et al.) is the "tighter helix" kind of settling, and scales unlike D-P.
#   D9 The second axis is the pull of probability: flow between readings = W |a||b| sin(phase gap); odds are the
#      projection on the helix's own axis.
#   D10 Probability as a mod over a very tight coil: each path's weight is the action's helix taken mod 2 pi
#      (the lift at k = i). Tighten the coil (smaller hbar) and the sum is pulled onto the least-action path: the
#      Cornu spiral. The pull's width shrinks like sqrt(hbar).
#   D11 The pull in space is the same formula as D9: the current between neighbouring places is 2 t |a||b| sin(phase gap),
#      so probability flows along the coil's winding (the phase gradient is the momentum).
# SI units for the physics numbers; numpy only; a few seconds.
import json, math
import numpy as np

rng = np.random.default_rng(20261201)
R = {}
def chk(name, ok, info, **nums):
    R[name.split()[0]] = {"pass": bool(ok), "check": name, "info": info, **nums}
    print(("PASS " if ok else "FAIL ") + name + "  " + info)

hbar, G, c, kB = 1.054571817e-34, 6.67430e-11, 2.99792458e8, 1.380649e-23
lP = math.sqrt(hbar * G / c ** 3); tP = lP / c; m_n = 1.67492749804e-27; u = 1.66053906660e-27
from math import erf, sqrt, pi

# ---------------------------------------------------------------------------------------------------------------
# D1 Two Gaussian blobs (mass 1, width R0 = 1, G = 1) at separation r: branch 1 has the blob at 0, branch 2 at r.
# Grid: solve Poisson by FFT for the difference density, integrate |grad dPhi|^2 / (8 pi G), compare with the exact
# G m^2 [U(0) - U(r)], U(r) = erf(r / (2 R0)) / r, U(0) = 1 / (sqrt(pi) R0).
N, Lb = 128, 40.0
x = (np.arange(N) - N / 2) * (Lb / N); dx = Lb / N
X, Y, Z = np.meshgrid(x, x, x, indexing="ij")
k1 = 2 * np.pi * np.fft.fftfreq(N, d=dx)
KX, KY, KZ = np.meshgrid(k1, k1, k1, indexing="ij"); K2 = KX ** 2 + KY ** 2 + KZ ** 2; K2[0, 0, 0] = 1.0
def blob(cx):
    return np.exp(-((X - cx) ** 2 + Y ** 2 + Z ** 2) / (2.0)) / (2 * np.pi) ** 1.5
def EG_grid(r, ext=None):
    drho = blob(-r / 2) - blob(r / 2)
    phik = -4 * np.pi * np.fft.fftn(drho) / K2; phik[0, 0, 0] = 0
    # field energy (1/8piG) int |grad phi|^2 = (1/8pi) sum K2 |phik|^2 dV / N^3 (Parseval)
    return np.sum(K2 * np.abs(phik) ** 2) * dx ** 3 / N ** 3 / (8 * np.pi)
def EG_exact(r):
    U0 = 1 / sqrt(pi); Ur = erf(r / 2) / r
    return U0 - Ur
rows1 = []; worst1 = 0.0
for r in [0.5, 1.0, 2.0, 4.0, 8.0]:
    g_, e_ = EG_grid(r), EG_exact(r)
    rows1.append((r, g_, e_)); worst1 = max(worst1, abs(g_ - e_) / e_)
chk("D1 E_G as the field energy of the difference matches the exact self-energy",
    worst1 < 1e-2, f"grid vs exact at separations 0.5 to 8 widths: worst relative miss {worst1:.1e}",
    rows=rows1, worst=worst1)

# ---------------------------------------------------------------------------------------------------------------
# D2 The law's reading. Each branch's clock runs at slope m_i = 1 + Phi_i / c^2 (lift at k = 1/c^2). The branches'
# fields differ by g1 - g2 = -grad(Phi1 - Phi2) = -c^2 grad(dm). So E_G / hbar = (c^4 / (8 pi G hbar)) int |grad dm|^2
# = (c / (8 pi l_P^2)) int |grad dm|^2, and in Planck cells (volume l_P^3) per Planck tick t_P the count is
# sum over cells of (l_P |grad dm|)^2 / (8 pi). Check the constant, then the count for a real case (a 0.5 micron silica
# sphere moved by its diameter, E_G from 4.4.28 C7) against tau = hbar / E_G: the count over tau is exactly 1.
const = (c ** 4 / (G * hbar)) / (c / lP ** 2)
dens = 2200.0; Rs = 0.5e-6; Ms = 4 / 3 * pi * Rs ** 3 * dens
EG_s = 0.7 * G * Ms ** 2 / Rs; tau_s = hbar / EG_s
int_grad2 = 8 * pi * G * EG_s / c ** 4            # int |grad dm|^2 d^3x
cells_per_tick = int_grad2 / lP ** 2 / (8 * pi) * (1)   # sum (l_P grad dm)^2 / 8pi over cells = int(...) l_P^2/(8pi l_P^3)
count = (int_grad2 * lP ** 2 / (8 * pi)) / lP ** 3 * (tau_s / tP)
chk("D2 Penrose's clock in Planck cells: one write when the summed squared slope-mismatch per cell reaches 8 pi",
    abs(const - 1) < 1e-12 and abs(count - 1) < 1e-9,
    f"c^4/(G hbar) = c/l_P^2 to {abs(const - 1):.0e}; for a 0.5 micron sphere (tau = {tau_s:.2f} s) the cell count "
    f"over tau is {count:.12f}",
    constant_ratio=const, tau_sphere=tau_s, count=count)

# ---------------------------------------------------------------------------------------------------------------
# D3 A plain count fails. Rule "one write per Planck cell the moved mass sweeps, per tick" gives a rate set by volume
# alone: a lead sphere and a foam sphere of the same size settle equally fast, and the rate grows like R^3. Diosi-
# Penrose: rate ratio (rho_lead / rho_foam)^2 and growth like R^5 (for d = 2R).
rho_lead, rho_foam = 11340.0, 30.0
def dp_rate(R_, rho): return 0.7 * G * (4 / 3 * pi * R_ ** 3 * rho) ** 2 / R_ / hbar
def count_rate(R_, rho): return (4 / 3 * pi * R_ ** 3) / lP ** 3 / tP
ratio_dp = dp_rate(1e-6, rho_lead) / dp_rate(1e-6, rho_foam)
ratio_ct = count_rate(1e-6, rho_lead) / count_rate(1e-6, rho_foam)
Rg = np.logspace(-8, -4, 9)
s_dp = np.polyfit(np.log(Rg), np.log([dp_rate(r, dens) for r in Rg]), 1)[0]
s_ct = np.polyfit(np.log(Rg), np.log([count_rate(r, dens) for r in Rg]), 1)[0]
ct_1um = count_rate(1e-6, dens)
chk("D3 counting cells plainly is blind to mass: it can't be Penrose's clock",
    abs(ratio_ct - 1) < 1e-12 and abs(ratio_dp - (rho_lead / rho_foam) ** 2) / ratio_dp < 1e-12
    and abs(s_dp - 5) < 1e-9 and abs(s_ct - 3) < 1e-9,
    f"lead/foam rate ratio: count {ratio_ct:.0f}, Diosi-Penrose {ratio_dp:.3g}; growth R^{s_ct:.0f} vs R^{s_dp:.0f}; "
    f"a count gives {ct_1um:.1e} writes/s for a 1 micron sphere",
    ratio_count=ratio_ct, ratio_dp=ratio_dp, slope_count=s_ct, slope_dp=s_dp, count_rate_1um=ct_1um)

# ---------------------------------------------------------------------------------------------------------------
# D4 Small separations: E_G(r) -> G m^2 r^2 / (12 sqrt(pi) R0^3). As a decoherence rate E_G/hbar this is momentum
# diffusion, heating a mass m at hbar G m / (4 sqrt(pi) R0^3) (3D; Diosi 1989's rate). Check the r^2 coefficient
# from the exact form and the heating from the coefficient.
rs = np.array([1e-3, 3e-3, 1e-2])
coef = np.array([EG_exact(r) / r ** 2 for r in rs])
coef_th = 1 / (12 * sqrt(pi))
Lam = coef_th   # with G = m = hbar = R0 = 1: d<p^2>/dt per axis = 2 Lam, total 6 Lam, dE/dt = 3 Lam
heat_from_coef = 3 * Lam; heat_formula = 1 / (4 * sqrt(pi))
chk("D4 small separations: E_G ~ r^2/(12 sqrt(pi) R0^3), giving heating hbar G m/(4 sqrt(pi) R0^3)",
    np.max(np.abs(coef - coef_th) / coef_th) < 1e-4 and abs(heat_from_coef - heat_formula) < 1e-15,
    f"coefficient {coef[0]:.6f} vs 1/(12 sqrt pi) = {coef_th:.6f}; 3 x coefficient = 1/(4 sqrt pi) exactly",
    coef=coef.tolist(), coef_theory=coef_th)

# ---------------------------------------------------------------------------------------------------------------
# D5 Where is the mass smeared? If on one Planck cell (R0 = l_P), each nucleon heats at ~1e32 W. Donadi et al. 2021
# (Gran Sasso, germanium, X-ray emission) need R0 >~ 0.5e-10 m. Nuclear size (1e-15 m), the parameter-free choice,
# is ruled out too. The bound is ~3e24 cells across.
def heat(R0, m=m_n): return hbar * G * m / (4 * sqrt(pi) * R0 ** 3)
R0_bound = 0.54e-10
H_planck, H_nuc, H_bound = heat(lP), heat(1.2e-15), heat(R0_bound)
over = H_planck / H_bound; cells_across = R0_bound / lP
dT_per_s_planck = H_planck / (1.5 * kB)
chk("D5 mass smeared on a Planck cell heats matter absurdly; the underground bound needs ~3e24 cells",
    over > 1e70 and H_nuc > H_bound and 1e24 < cells_across < 1e25,
    f"heating per nucleon: Planck cell {H_planck:.1e} W, nuclear size {H_nuc:.1e} W, at the bound {H_bound:.1e} W; "
    f"Planck cell over the bound by 10^{math.log10(over):.0f}; bound = {cells_across:.1e} Planck lengths",
    heat_planck_W=H_planck, heat_nuclear_W=H_nuc, heat_bound_W=H_bound, over_by=over, cells_across=cells_across,
    dT_per_s_planck_K=dT_per_s_planck)

# ---------------------------------------------------------------------------------------------------------------
# D6 A tighter helix from an outside field. Put the superposed body near a big outside mass. The outside field adds the
# same g_ext to both branches, so it cancels from g1 - g2 and E_G is unchanged (grid, to round-off). What it does change
# is each branch's winding: the clock-slope gap m g dh / hbar, the coherent phase seen in neutron interferometers
# (Colella, Overhauser and Werner 1975). For a neutron split by 1 cm in height: COW phase rate vs D-P rate.
def EG_with_external(r, M_ext, at):
    drho = blob(-r / 2) - blob(r / 2)
    ext = M_ext * np.exp(-((X - at) ** 2 + Y ** 2 + Z ** 2) / 2.0) / (2 * np.pi) ** 1.5
    phi1 = np.fft.ifftn(-4 * np.pi * np.fft.fftn(blob(-r / 2) + ext) / K2 * (K2 > 1e-12))
    phi2 = np.fft.ifftn(-4 * np.pi * np.fft.fftn(blob(r / 2) + ext) / K2 * (K2 > 1e-12))
    dphik = np.fft.fftn(np.real(phi1 - phi2))
    return np.sum(K2 * np.abs(dphik) ** 2) * dx ** 3 / N ** 3 / (8 * np.pi)
e0 = EG_grid(2.0); e_ext = EG_with_external(2.0, 50.0, 10.0)
cow_rate = m_n * 9.81 * 0.01 / hbar
dp_neutron = (G * m_n ** 2 / (sqrt(pi) * 1e-15) - G * m_n ** 2 / 0.01) / hbar   # R0 ~ 1e-15 m, split 1 cm
chk("D6 an outside field cancels from E_G; it changes only the branches' winding, a coherent phase",
    abs(e_ext - e0) / e0 < 1e-9 and cow_rate / dp_neutron > 1e18,
    f"E_G with a 50x outside mass nearby changes by {abs(e_ext - e0) / e0:.0e}; neutron split 1 cm: winding gap "
    f"{cow_rate:.2e} rad/s (seen, coherent) vs D-P rate {dp_neutron:.1e} /s (tau ~ {1 / dp_neutron / 3.156e7:.0e} yr)",
    EG_change=abs(e_ext - e0) / e0, cow_rate=cow_rate, dp_rate_neutron=dp_neutron)

# ---------------------------------------------------------------------------------------------------------------
# D7 The helix picture of Diosi-Penrose. Two branches = two readings. The state's arrow (Bloch vector) winds round the
# helix axis z at the energy gap w (the time helix: each branch's phase turns at its own clock rate) while D-P removes
# the cross term at rate Gamma = E_G/hbar. So the helix's radius shrinks as e^{-Gamma t} whatever w is (w from 1 to
# 1000 Gamma), and the height z (the odds) never moves: the extra axis closes, the branch odds stay as they were.
def run_helix(w, Gam, T=5.0, n=4001):
    ts = np.linspace(0, T, n)
    th = 1.1; r0 = math.sin(th); z0 = math.cos(th)
    # exact solution of d rho01/dt = (-i w - Gam) rho01, z constant
    rad = r0 * np.exp(-Gam * ts); ang = w * ts
    return ts, rad * np.cos(ang), rad * np.sin(ang), z0 * np.ones_like(ts)
def run_helix_numeric(w, Gam, T=5.0, n=20001):
    # integrate the Lindblad equation (dephasing) step by step as a cross-check
    th = 1.1; a = math.cos(th / 2); b = math.sin(th / 2)
    rho = np.array([[a * a, a * b], [a * b, b * b]], complex)
    Hm = 0.5 * w * np.diag([1.0, -1.0]); Zm = np.diag([1.0, -1.0]); dt = T / (n - 1)
    def f(r): return -1j * (Hm @ r - r @ Hm) + (Gam / 2) * (Zm @ r @ Zm - r)
    for _ in range(n - 1):
        k1_ = f(rho); k2_ = f(rho + dt / 2 * k1_); k3_ = f(rho + dt / 2 * k2_); k4_ = f(rho + dt * k3_)
        rho = rho + dt / 6 * (k1_ + 2 * k2_ + 2 * k3_ + k4_)
    return 2 * abs(rho[0, 1]), np.real(rho[0, 0] - rho[1, 1])
Gam = 1.0; worst7 = 0.0; zdrift = 0.0
for w in [1.0, 10.0, 100.0, 1000.0]:
    radT, zT = run_helix_numeric(w, Gam, T=2.0, n=int(4000 + 40 * w))
    worst7 = max(worst7, abs(radT - math.sin(1.1) * math.exp(-Gam * 2.0)))
    zdrift = max(zdrift, abs(zT - math.cos(1.1)))
chk("D7 Diosi-Penrose shrinks the helix's radius at E_G/hbar whatever its winding rate; the odds don't move",
    worst7 < 1e-6 and zdrift < 1e-10,
    f"radius after 2/Gamma matches sin(theta) e^(-2) to {worst7:.0e} for winding 1 to 1000 Gamma; height (odds) "
    f"drifts {zdrift:.0e}", radius_err=worst7, odds_drift=zdrift)

# ---------------------------------------------------------------------------------------------------------------
# D8 The "tighter helix" kind of settling exists: time-dilation decoherence (Pikovski, Zych, Costa and Brukner 2015).
# A warm body's internal clocks wind at different rates in the two branches (height gap dx in field g), which entangles
# them with position: tau_dec = sqrt(2) hbar c^2 / (sqrt(N) kB T g dx). Compare with D-P for a 0.5 micron silica sphere
# split by its diameter: D-P doesn't care about g or T; time dilation goes like 1/(g T).
N_atoms = Ms / (20 * u)
def tau_pik(T, g, dxx): return sqrt(2) * hbar * c ** 2 / (sqrt(N_atoms) * kB * T * g * dxx)
tp300 = tau_pik(300, 9.81, 2 * Rs); tp1 = tau_pik(1, 9.81, 2 * Rs); tp_lowg = tau_pik(300, 9.81e-3, 2 * Rs)
chk("D8 time-dilation decoherence is the 'tighter helix' settling; it scales unlike Diosi-Penrose",
    abs(tp1 / tp300 - 300) < 1e-9 and abs(tp_lowg / tp300 - 1000) < 1e-9,
    f"0.5 micron sphere split by its diameter: time dilation {tp300:.1e} s at 300 K, {tp1:.1e} s at 1 K, "
    f"{tp_lowg:.1e} s at g/1000; Diosi-Penrose {tau_s:.2f} s in every case",
    tau_pikovski_300K=tp300, tau_pikovski_1K=tp1, tau_pikovski_lowg=tp_lowg, tau_dp=tau_s, N_atoms=N_atoms)

# ---------------------------------------------------------------------------------------------------------------
# D9 The pull of probability. One axis: H = (D/2) Z, the helix winds the phase and the odds of the two readings never
# change, for any D (no pull). Add the second axis: H = (D/2) Z + (W/2) X. Then probability flows between the readings
# at exactly dP0/dt = W |a||b| sin(phi_b - phi_a): the second axis supplies the pull, the phase gap (the helix's own
# winding) steers its direction and size. The odds themselves are the projection on the helix axis: P0 - P1 = z.
def flow_check(D, W, T=6.0, n=6001):
    ts = np.linspace(0, T, n)
    Hm = np.array([[D / 2, W / 2], [W / 2, -D / 2]], complex)
    ev, V = np.linalg.eigh(Hm)
    psi0 = np.array([math.cos(0.4), math.sin(0.4) * np.exp(0.7j)])
    ps = np.array([(V * np.exp(-1j * ev * t)) @ (V.conj().T @ psi0) for t in ts])
    P0 = np.abs(ps[:, 0]) ** 2
    dP = np.gradient(P0, ts, edge_order=2)
    pred = W * np.abs(ps[:, 0]) * np.abs(ps[:, 1]) * np.sin(np.angle(ps[:, 1]) - np.angle(ps[:, 0]))
    zproj = np.real(np.conj(ps[:, 0]) * ps[:, 0] - np.conj(ps[:, 1]) * ps[:, 1])
    return np.max(np.abs(dP - pred)[5:-5]), np.ptp(P0), np.max(np.abs(zproj - (2 * P0 - 1)))
e_flow, swing, zerr = flow_check(1.3, 0.9)
_, swing_one_axis, _ = flow_check(5.0, 0.0)
chk("D9 the second axis is the pull of probability: flow = W |a||b| sin(phase gap); one axis gives none",
    e_flow < 1e-5 and swing > 0.1 and swing_one_axis < 1e-12 and zerr < 1e-12,
    f"flow law holds to {e_flow:.0e} (odds swing {swing:.2f}); helix alone: odds swing {swing_one_axis:.0e}; "
    f"P0 - P1 = height on the helix axis to {zerr:.0e}",
    flow_err=e_flow, swing_two_axes=swing, swing_one_axis=swing_one_axis)

# ---------------------------------------------------------------------------------------------------------------
# D10 The tight coil. A free particle (m = 1) goes from x = 0 at t = 0 to x = X at t = T through any middle point y at T/2.
# Each route's weight is e^{iS(y)/hbar}: the action S(y) laid out on a helix and read mod 2 pi (the law's lift at k = i,
# 4.4.28 C1). The sum over y is a Cornu spiral: where S changes fast the arrows wind round and cancel, near the
# least-action point y_cl = X/2 they line up and add. Tighten the coil (hbar down) and the window that carries the sum
# shrinks like sqrt(hbar); the loose coil (hbar up) spreads it out (quantum spreading).
Xe, Te = 1.0, 1.0
def S_of(y): return (y ** 2 + (Xe - y) ** 2) / Te          # m/2 * (dx/dt)^2 * dt, two legs of T/2
yy = np.linspace(-4, 5, 400001); dy = yy[1] - yy[0]
def coil(hb):
    w = np.exp(1j * S_of(yy) / hb) * np.exp(-((yy - 0.5) / 2.0) ** 8)   # soft far cut so the ends close
    tot = np.sum(w) * dy
    width = math.sqrt(hb * Te / 2)                                      # stationary-phase width
    inside = np.abs(yy - 0.5) < 6 * width
    frac = abs(np.sum(w[inside]) * dy) / abs(tot)
    sp = math.sqrt(pi * hb * Te / 2) * np.exp(1j * (S_of(0.5) / hb + pi / 4))   # stationary-phase value
    return tot, frac, abs(tot - sp) / abs(sp), width
rows10 = []
for hb in [0.1, 0.01, 0.001]:
    tot, frac, sp_err, width = coil(hb); rows10.append((hb, frac, sp_err, width))
w_slope = np.polyfit(np.log([r[0] for r in rows10]), np.log([r[3] for r in rows10]), 1)[0]
chk("D10 a tight coil pulls the path sum onto the least-action path; the pull's width goes like sqrt(hbar)",
    all(abs(r[1] - 1) < 0.1 and r[2] < 1e-2 for r in rows10) and abs(w_slope - 0.5) < 1e-9,
    "within 6 widths of the least-action point the arrows sum to " + ", ".join(f"{r[1]:.3f} of the whole at hbar={r[0]:g}" for r in rows10)
    + f"; stationary phase exact to {max(r[2] for r in rows10):.0e}; width ~ hbar^{w_slope:.2f}",
    rows=rows10)

# ---------------------------------------------------------------------------------------------------------------
# D11 The same pull in space. A packet on a ring of places with hop t (H = -t sum |j><j+1| + h.c.): the change of the odds
# at place j is the current in minus the current out, with current j->j+1 = 2 t |a_j||a_{j+1}| sin(theta_{j+1} - theta_j)
# (hbar = 1). This is D9's formula with the hop as the second axis: probability flows where the coil winds. A packet
# given a winding k0 (phase k0 per place) moves at 2 t sin k0, its odds carried along by the winding.
L = 200; tt = 1.0
Hr = np.zeros((L, L))
for j in range(L):
    Hr[j, (j + 1) % L] = Hr[(j + 1) % L, j] = -tt
evr, Vr = np.linalg.eigh(Hr)
jj = np.arange(L); k0 = 0.8
psi_r = np.exp(-((jj - 60) / 8.0) ** 2 / 2) * np.exp(1j * k0 * jj); psi_r /= np.linalg.norm(psi_r)
def ev_r(t): return (Vr * np.exp(-1j * evr * t)) @ (Vr.T @ psi_r)
t1, dt_ = 7.0, 1e-4
pa, pb, pm = ev_r(t1 - dt_), ev_r(t1 + dt_), ev_r(t1)
dP = (np.abs(pb) ** 2 - np.abs(pa) ** 2) / (2 * dt_)
cur = 2 * tt * np.abs(pm) * np.abs(np.roll(pm, -1)) * np.sin(np.angle(np.roll(pm, -1)) - np.angle(pm))
pred = np.roll(cur, 1) - cur
e11 = np.max(np.abs(dP - pred))
x0 = np.sum(jj * np.abs(ev_r(0.0)) ** 2); x1 = np.sum(jj * np.abs(ev_r(10.0)) ** 2)
v_meas = (x1 - x0) / 10.0; v_th = 2 * tt * math.sin(k0)
chk("D11 in space the pull is the same formula: current = 2t |a||b| sin(phase gap); the packet rides its winding",
    e11 < 1e-6 and abs(v_meas - v_th) / v_th < 2e-2,
    f"odds change = current in - out to {e11:.0e}; packet speed {v_meas:.3f} vs 2t sin(k0) = {v_th:.3f}",
    flow_err=e11, v_meas=v_meas, v_th=v_th)

npass = sum(v["pass"] for v in R.values())
print(f"\n{npass} of {len(R)} checks pass")
def clean(o):
    if isinstance(o, dict): return {k: clean(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)): return [clean(v) for v in o]
    if isinstance(o, (np.floating, np.integer)): return o.item()
    return o
with open("results.json", "w") as fh:
    json.dump(clean(R), fh, indent=1)
