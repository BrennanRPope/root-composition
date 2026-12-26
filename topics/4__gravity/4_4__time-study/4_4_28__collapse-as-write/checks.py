# Is wave-function collapse the law writing a new entry in the log, with energy still balanced? (4.4.28)
# The conjecture (Dec 1, 2026): things pop in and out at the lowest level while energy and mass are conserved overall,
# and where one finally ends up may be the collapse of the wave function. Feynman's path integrals look promising
# here: the path it will probably take, given the path integrals and the earlier writes.
#
# The law: a o_k b = a + b + k*a*b. Element a on dial k is y = m x + b with slope m = 1 + k*a (the lift); lifts multiply.
# Its flat coordinate log(1 + k a)/k adds (Hoffman's log map, 0.1.5). Here k = i (turning) and k = -1 (records, 4.4.2.3).
#   C0 "popping in and out": a virtual level in a three-level system; energy books stay exact.
#   C1 Feynman's weight e^{iS/hbar} is the law at k = i, and the action is the law's flat coordinate.
#   C2 the path sum on a lattice is a product of law lifts and converges to the exact propagator.
#   C3 collapse as conditioning: a path sum through the log's written window gives exactly the collapse-then-evolve
#      odds; with no record the cross term stays; Sorkin's level-2 measure (I2 != 0, I3 = 0); the next write peaks on
#      the classical line ("the path it will probably take").
#   C4 the write is an append: interference comes back only with every copy of the record; energy is exact when the
#      written reading commutes with energy, and is injected with no payer when it doesn't.
#   C5 Wigner-Araki-Yanase: an exactly energy-balanced write of a reading that doesn't commute with energy needs a
#      reservoir; its failure falls with the reservoir's size and is 1 with none.
#   C6 GRW heating, and the same map written by momentum transfer to a partner that pays the energy.
#   C7 Diosi-Penrose: the one collapse clock built from hbar and G.
#   C8 the future leans only in hindsight: ABL odds average back to Born odds.
# Units hbar = 1 except in C6 and C7, which use SI for the physical numbers. numpy only; under a second.
import json, math, cmath, itertools
import numpy as np

rng = np.random.default_rng(20261201)
R = {}
def chk(name, ok, info, **nums):
    R[name.split()[0]] = {"pass": bool(ok), "check": name, "info": info, **nums}
    print(("PASS " if ok else "FAIL ") + name + "  " + info)

def law(a, b, k): return a + b + k * a * b
def lift(a, k): return 1 + k * a
def evolve(H, t):
    w, V = np.linalg.eigh(H)
    return (V * np.exp(-1j * w * t)) @ V.conj().T
def ring(L, hop=1.0, V=None):
    H = np.zeros((L, L))
    for x in range(L):
        H[x, (x + 1) % L] = H[(x + 1) % L, x] = -hop
    if V is not None: H += np.diag(V)
    return H

# ---------------------------------------------------------------------------------------------------------------
# C0 "Popping in and out": |i> (energy 0) couples to a far-off level |v> (energy D) which couples to |f> (energy d).
# The middle level is the "virtual" one. Total energy <H> is constant; |v> is only ever a few percent full;
# |i> -> |f> goes all the way only when d = 0 (start and end energies match).
D, g = 20.0, 1.0
def lam(d):
    return np.array([[0, g, 0], [g, D, g], [0, g, d]], dtype=float)
ts = np.linspace(0, 400, 801)
psi0 = np.array([1, 0, 0], dtype=complex)
out = {}
for d in (0.0, 0.3):
    H = lam(d); w, V = np.linalg.eigh(H)
    ps = np.array([(V * np.exp(-1j * w * t)) @ (V.conj().T @ psi0) for t in ts])
    E = np.real(np.einsum('ti,ij,tj->t', ps.conj(), H, ps))
    out[d] = dict(Pv=np.abs(ps[:, 1]) ** 2, Pf=np.abs(ps[:, 2]) ** 2, E=E)
dE = max(np.ptp(out[d]["E"]) for d in out)
pv = max(out[d]["Pv"].max() for d in out)
pf0, pf1 = out[0.0]["Pf"].max(), out[0.3]["Pf"].max()
chk("C0 virtual level: energy books exact, middle level barely filled, transfer only when energies match",
    dE < 1e-12 and pv < 0.03 and pf0 > 0.99 and pf1 < 0.2,
    f"<H> drift {dE:.1e}; virtual level at most {pv:.3f} full (~4(g/D)^2 = {4 * (g / D) ** 2:.3f}); "
    f"|f> reaches {pf0:.3f} at d = 0, only {pf1:.3f} at d = 0.3",
    energy_drift=dE, virtual_max=pv, transfer_matched=pf0, transfer_mismatched=pf1)

# ---------------------------------------------------------------------------------------------------------------
# C1 Feynman's weight is the law at k = i. Give each step of a path the element a_j = (e^{i dS_j} - 1)/i. Then its
# lift is 1 + i a_j = e^{i dS_j}, composing by o_i multiplies lifts, so 1 + i (a_1 o ... o a_n) = e^{i S}; and the
# flat coordinate log(1 + i a)/i of each step is exactly dS_j (the action adds where the law composes).
# With the naive step a_j = dS_j the composite misses e^{iS} by about sum dS_j^2 / 2, which vanishes as steps shrink.
worst_exact = worst_flat = 0.0
for trial in range(200):
    dS = rng.uniform(-0.6, 0.6, size=rng.integers(5, 60))
    a = (np.exp(1j * dS) - 1) / 1j
    A = 0j
    for aj in a: A = law(A, aj, 1j)
    worst_exact = max(worst_exact, abs(lift(A, 1j) - cmath.exp(1j * dS.sum())))
    worst_flat = max(worst_flat, np.max(np.abs(np.log(1 + 1j * a) / 1j - dS)))
S = 1.3; naive = []
Ns = [10, 20, 40, 80, 160, 320]
for N in Ns:
    A = 0j
    for _ in range(N): A = law(A, S / N, 1j)
    naive.append(abs(lift(A, 1j) - cmath.exp(1j * S)))
slope1 = np.polyfit(np.log(Ns), np.log(naive), 1)[0]
chk("C1 Feynman's e^{iS} is the law at k = i; the action is the law's flat coordinate",
    worst_exact < 1e-12 and worst_flat < 1e-12 and abs(slope1 + 1) < 0.05,
    f"exact steps: worst |1 + i(a1 o ... o an) - e^(iS)| = {worst_exact:.1e}, flat coordinate = dS to {worst_flat:.1e}; "
    f"naive steps a = S/N converge with slope {slope1:.3f} (error ~ S^2/2N)",
    worst_exact=worst_exact, worst_flat=worst_flat, naive_errors=naive, naive_slope=slope1)

# ---------------------------------------------------------------------------------------------------------------
# C2 The lattice path sum is a product of lifts. On a ring with H (hopping plus a potential), one time step is the
# lift 1 + k a with k = i and a = -eps H. Multiplying N lifts is, written out, the sum over every lattice path of the
# product of its step weights (checked by enumerating 5^4 = 625 paths on a 5-site ring). It converges to the exact
# propagator e^{-iHt} with error falling like 1/N.
L5 = 5; H5 = ring(L5, V=rng.uniform(-1, 1, L5)); eps = 0.1
T5 = np.eye(L5) + 1j * (-eps * H5)
x0, xN, nst = 0, 2, 4
tot = 0j
for mids in itertools.product(range(L5), repeat=nst - 1):
    path = (x0,) + mids + (xN,)
    wgt = 1 + 0j
    for s in range(nst): wgt *= T5[path[s + 1], path[s]]
    tot += wgt
enum_err = abs(tot - np.linalg.matrix_power(T5, nst)[xN, x0])
L = 40; Vx = 0.6 * np.cos(2 * np.pi * np.arange(L) / L); H = ring(L, V=Vx); t = 2.0
Uex = evolve(H, t); errs = []
Ns2 = [100, 200, 400, 800, 1600]
for N in Ns2:
    T = np.eye(L) + 1j * (-(t / N) * H)
    errs.append(np.linalg.norm(np.linalg.matrix_power(T, N) - Uex, 2))
slope2 = np.polyfit(np.log(Ns2), np.log(errs), 1)[0]
chk("C2 the path sum is a product of law lifts and converges to e^(-iHt)",
    enum_err < 1e-12 and abs(slope2 + 1) < 0.05,
    f"625 enumerated paths match the lift product to {enum_err:.1e}; 40-site ring, error {errs[0]:.3f} -> {errs[-1]:.4f}, "
    f"slope {slope2:.3f}",
    enumerate_err=enum_err, ring_errors=errs, ring_slope=slope2)

# ---------------------------------------------------------------------------------------------------------------
# C3 Collapse as conditioning on the log's written record. Free particle on a 121-site ring, a packet moving right.
# At t1 a record is written: which side of the ring the particle is on (window W = left half). (a) Sum over paths from
# the start to each x2 at t2 that pass through W at t1, squared and normalised, equals collapse at t1 then evolve.
# (b) With no record, the unconditioned odds differ from the record-weighted mixture by the cross term between paths
# through W and through not-W. (c) Sorkin's quantum measure: three windows give I2 != 0 but I3 = 0 (pairs only).
# (d) "The path it will probably take": the next write's odds peak on the classical line x0 + v t, v = 2 sin k0.
L = 121; H = ring(L); xs = np.arange(L)
x0c, k0, w0 = 30.0, 0.9, 4.0
psi0 = np.exp(-(xs - x0c) ** 2 / (4 * w0 ** 2) + 1j * k0 * xs); psi0 /= np.linalg.norm(psi0)
t1, t2 = 12.0, 30.0
U1, U2 = evolve(H, t1), evolve(H, t2 - t1)
W = xs < 51
amp_W = U2[:, W] @ (U1 @ psi0)[W]          # paths through W at t1
pW = np.sum(np.abs((U1 @ psi0)[W]) ** 2)
odds_paths = np.abs(amp_W) ** 2 / np.sum(np.abs(amp_W) ** 2)
psi1 = np.where(W, U1 @ psi0, 0); psi1 /= np.linalg.norm(psi1)
odds_collapse = np.abs(U2 @ psi1) ** 2
cond_err = np.max(np.abs(odds_paths - odds_collapse))
amp_notW = U2[:, ~W] @ (U1 @ psi0)[~W]
mixture = np.abs(amp_W) ** 2 + np.abs(amp_notW) ** 2
no_record = np.abs(amp_W + amp_notW) ** 2
cross = np.sum(np.abs(no_record - mixture))
# Sorkin: split the t1 slice into three windows A, B, C.
win = [xs < 46, (xs >= 46) & (xs < 51), xs >= 51]
def amp(sel):
    m = np.zeros(L, bool)
    for s in sel: m |= win[s]
    return U2[:, m] @ (U1 @ psi0)[m]
P = lambda sel: np.abs(amp(sel)) ** 2
I2 = np.sum(np.abs(P([0, 1]) - P([0]) - P([1])))
I3 = np.max(np.abs(P([0, 1, 2]) - P([0, 1]) - P([0, 2]) - P([1, 2]) + P([0]) + P([1]) + P([2])))
# (d) peak of the predicted next write vs the classical line, for a packet with no record taken.
peak_err = 0.0; track = []
for tt in np.linspace(0, 30, 11):
    od = np.abs(evolve(H, tt) @ psi0) ** 2
    mean = np.sum(xs * od)
    track.append((tt, mean, x0c + 2 * math.sin(k0) * tt))
    peak_err = max(peak_err, abs(mean - (x0c + 2 * math.sin(k0) * tt)))
chk("C3 collapse = summing only the paths through the written record; no record keeps the cross term; pairs only",
    cond_err < 1e-12 and cross > 0.05 and I2 > 0.01 and I3 < 1e-12 and peak_err < 1.0,
    f"paths-through-record vs collapse-then-evolve differ by {cond_err:.1e}; with no record the cross term moves "
    f"{cross:.3f} of the odds; Sorkin I2 = {I2:.3f}, I3 = {I3:.1e}; next write's centre within {peak_err:.2f} sites of "
    f"x0 + 2 sin(k0) t",
    p_record_left=pW, conditioning_err=cond_err, cross_term=cross, I2=I2, I3=I3, classical_track_err=peak_err)
C3_DATA = dict(odds_paths=odds_paths, odds_collapse=odds_collapse, no_record=no_record / no_record.sum(),
               mixture=mixture / mixture.sum(), track=track)

# ---------------------------------------------------------------------------------------------------------------
# C4 The write is an append. A system qubit in |+>, energy H = -(w/2) Z (ground |0>), log cells with zero energy. Writing Z into n
# cells (a CNOT from the system to each cell) is reversible and commutes with the total energy: interference (the
# visibility |2 rho01|) drops to 0, comes back to 1 when all n copies are used to undo, and stays 0 if one copy is
# missing. Writing X instead (the reading doesn't commute with energy) raises the system's mean energy from -w/2 to 0
# with nothing in the cells to pay for it: that unitary does not commute with the total energy.
def kron(*ms):
    out = np.array([[1.0 + 0j]])
    for m in ms: out = np.kron(out, m)
    return out
I2m = np.eye(2); Xm = np.array([[0, 1], [1, 0]], complex); Zm = np.diag([1.0, -1.0]).astype(complex)
P0 = np.diag([1, 0]).astype(complex); P1 = np.diag([0, 1]).astype(complex); Hd = (Xm + Zm) / math.sqrt(2)
def cnot(n, c, tgt):
    a = [I2m] * n; b = [I2m] * n; a[c] = P0; b[c] = P1; b[tgt] = Xm
    return kron(*a) + kron(*b)
def vis(psi, n):
    r = psi.reshape(2, -1); rho = r @ r.conj().T
    return 2 * abs(rho[0, 1])
plus = np.array([1, 1], complex) / math.sqrt(2); zero = np.array([1, 0], complex)
vis_rows = []
for n in range(1, 5):
    N = n + 1
    psi = kron(plus.reshape(2, 1), *[zero.reshape(2, 1)] * n).ravel()
    Wr = np.eye(2 ** N, dtype=complex)
    for c in range(1, N): Wr = cnot(N, 0, c) @ Wr
    s1 = Wr @ psi
    full = Wr.conj().T @ s1
    part = np.eye(2 ** N, dtype=complex)
    for c in range(1, N - 1): part = cnot(N, 0, c) @ part   # undo with all but the last copy
    vis_rows.append((n, vis(psi, n), vis(s1, n), vis(full, n), vis(part @ s1, n)))
w = 1.0
Hs = lambda N: kron(*([(-w / 2) * Zm] + [I2m] * (N - 1)))   # ground state |0>, energy -w/2
N = 2
Wz = cnot(N, 0, 1)
Wx = kron(Hd, I2m) @ cnot(N, 0, 1) @ kron(Hd, I2m)
comm_z = np.linalg.norm(Wz @ Hs(N) - Hs(N) @ Wz); comm_x = np.linalg.norm(Wx @ Hs(N) - Hs(N) @ Wx)
g0 = kron(zero.reshape(2, 1), zero.reshape(2, 1)).ravel()
E_before = np.real(g0.conj() @ Hs(N) @ g0); s = Wx @ g0; E_after = np.real(s.conj() @ Hs(N) @ s)
ok4 = all(abs(r[1] - 1) < 1e-12 and r[2] < 1e-12 and abs(r[3] - 1) < 1e-12 and r[4] < 1e-12 for r in vis_rows)
chk("C4 the write is an append: undo needs every copy; energy exact only when the reading commutes with energy",
    ok4 and comm_z < 1e-12 and comm_x > 0.5 and abs(E_after - E_before - w / 2) < 1e-12,
    f"visibility 1 -> 0 after the write, back to 1 with all n copies, 0 with n-1 (n = 1..4); writing Z commutes with "
    f"energy ({comm_z:.0e}); writing X from the ground state adds w/2 = {E_after - E_before:.3f} with no payer "
    f"(commutator {comm_x:.2f})",
    visibility_rows=vis_rows, comm_z=comm_z, comm_x=comm_x, energy_injected=E_after - E_before)

# ---------------------------------------------------------------------------------------------------------------
# C5 Wigner-Araki-Yanase. To write X (which doesn't commute with energy w Z_s) while total energy stays exact, the log
# cell must carry a reservoir ladder |n>, n = 0..M-1, energy w n, and a zero-energy pointer. X_eff = s+ L- + s- L+
# conserves Z_s + n exactly; on each block {|0,q>, |1,q-1>} it is X itself, except two edge states. Writing the
# pointer on X_eff's -1 eigenspace conserves energy exactly. The chance of reading |-> right is then
# 1/2 - (|c_0|^2 + |c_{M-1}|^2)/4 + (1/2) sum c_n c_{n-1} for reservoir amplitudes c. Flat c fails with chance 1/M;
# the best c fails with about pi^2/(2M^2) ... never 0; with no reservoir (M = 1) the write can't be made at all.
def way(M, c):
    dim = 2 * M
    Zs = np.kron(np.diag([0.0, 1.0]), np.eye(M)); n_op = np.kron(np.eye(2), np.diag(np.arange(M, dtype=float)))
    sp = np.kron(np.array([[0, 0], [1, 0]]), np.eye(M))           # |0> -> |1>
    Lm = np.kron(np.eye(2), np.diag(np.ones(M - 1), 1))           # |n> -> |n-1>
    Xe = sp @ Lm; Xe = Xe + Xe.T
    Htot = Zs + n_op
    wv, V = np.linalg.eigh(Xe)
    Pm = V[:, wv < -0.5] @ V[:, wv < -0.5].T
    Hp = np.kron(Htot, np.eye(2)); Pp = np.kron(Pm, np.array([[0, 1], [1, 0]])) + np.kron(np.eye(dim) - Pm, np.eye(2))
    comm = np.linalg.norm(Pp @ Hp - Hp @ Pp)
    minus = np.array([1, -1]) / math.sqrt(2)
    st = np.kron(np.kron(minus, c), [1, 0])
    out = Pp @ st
    p_right = np.sum(np.abs(out.reshape(-1, 2)[:, 1]) ** 2)
    return comm, 1 - p_right
way_rows = []; worst_comm = 0.0
for M in [1, 2, 4, 8, 16, 32, 64]:
    flat = np.ones(M) / math.sqrt(M)
    if M > 1:
        T = 0.5 * np.eye(M) + 0.25 * (np.diag(np.ones(M - 1), 1) + np.diag(np.ones(M - 1), -1))
        T[0, 0] -= 0.25; T[-1, -1] -= 0.25
        ev, evec = np.linalg.eigh(T); best = evec[:, -1]
    else:
        best = flat
    c1, f_flat = way(M, flat); c2, f_best = way(M, best)
    worst_comm = max(worst_comm, c1, c2)
    way_rows.append((M, f_flat, f_best))
Ms = np.array([r[0] for r in way_rows[2:]]); fb = np.array([r[2] for r in way_rows[2:]])
slope5 = np.polyfit(np.log(Ms), np.log(fb), 1)[0]
ok5 = (worst_comm < 1e-12 and abs(way_rows[0][1] - 1) < 1e-12 and
       all(abs(r[1] - 1 / r[0]) < 1e-12 for r in way_rows) and all(r[2] > 0 for r in way_rows) and abs(slope5 + 2) < 0.15)
chk("C5 WAY: an exactly energy-balanced write of X needs a reservoir; failure 1/M flat, ~1/M^2 at best, 1 with none",
    ok5, f"energy commutator {worst_comm:.0e} for every write; failure flat = 1/M exactly; best reservoir "
    f"{way_rows[2][2]:.3f} (M=4) -> {way_rows[-1][2]:.5f} (M=64), slope {slope5:.2f}; M = 1 fails with chance 1",
    way_rows=way_rows, best_slope=slope5)

# ---------------------------------------------------------------------------------------------------------------
# C6 GRW heating, and the write with a payer. GRW: a hit multiplies the wave by a Gaussian of width r_C at a random
# place (Born odds); averaged, rho(q,q') -> rho(q,q') exp(-(q-q')^2/(4 r_C^2)), which adds hbar^2/(2 r_C^2) to <p^2>
# (energy hbar^2/(4 m r_C^2) per hit in 1D; 3 hbar^2 lambda/(4 m r_C^2) per second in 3D). (a) Grid check of the
# 1D number. (b) The same map is written by handing a partner a momentum kick drawn from a Gaussian: the system's state
# is identical to GRW's to round-off and total momentum is conserved. (c) If the kick is an elastic collision, energy
# balances event by event: the partner loses what the system gains. GRW has no partner; that is its heating.
Ng, Lbox = 512, 240.0
q = (np.arange(Ng) - Ng / 2) * (Lbox / Ng); dq = Lbox / Ng
rC = 2.0; sig = 4.0
phi = np.exp(-q ** 2 / (4 * sig ** 2)) * np.exp(1j * 0.3 * q); phi /= np.sqrt(np.sum(np.abs(phi) ** 2))
rho = np.outer(phi, phi.conj())
kgrid = 2 * np.pi * np.fft.fftfreq(Ng, d=dq)
def p2(r):
    F = np.fft.fft(np.eye(Ng), axis=0) / math.sqrt(Ng)
    rp = F @ r @ F.conj().T
    return np.real(np.sum(kgrid ** 2 * np.diag(rp)))
dqq = q[:, None] - q[None, :]
rho_grw = rho * np.exp(-dqq ** 2 / (4 * rC ** 2))
gain_grid = p2(rho_grw) - p2(rho); gain_theory = 1 / (2 * rC ** 2)
# (b) kicks: Gaussian distribution of momentum transfer with variance s2 = 1/(2 rC^2): characteristic function
# exp(-s2 (q-q')^2 / 2) = exp(-(q-q')^2/(4 rC^2)). Sum the kicked copies over a fine kick grid.
s2 = 1 / (2 * rC ** 2); kicks = np.linspace(-6 * math.sqrt(s2), 6 * math.sqrt(s2), 241)
wk = np.exp(-kicks ** 2 / (2 * s2)); wk /= wk.sum()
rho_kick = np.zeros_like(rho)
for kk, ww in zip(kicks, wk):
    v = phi * np.exp(1j * kk * q); rho_kick += ww * np.outer(v, v.conj())
kick_err = np.max(np.abs(rho_kick - rho_grw))
# total momentum: system + partner, partner gets -kick; mean system momentum shift is sum w k = 0, and each branch
# conserves it exactly by construction (the branch is labelled by the partner's recoil)
mom_shift = float(np.sum(wk * kicks))
# (c) elastic 3D collisions: partner of mass mp with speed u hits system of mass Ms at rest, random scattering angle.
Ms_, mp, u = 1.0, 1e-3, 30.0
nev = 20000; ev_err = 0.0; gains = []
for _ in range(nev):
    vcm = mp * u / (Ms_ + mp) * np.array([1.0, 0, 0])
    prel = mp * Ms_ / (Ms_ + mp) * u
    nvec = rng.normal(size=3); nvec /= np.linalg.norm(nvec)
    Pm_ = Ms_ * vcm - prel * nvec; Pp_ = mp * vcm + prel * nvec
    Esys = Pm_ @ Pm_ / (2 * Ms_); Ep = Pp_ @ Pp_ / (2 * mp); Ep0 = 0.5 * mp * u ** 2
    ev_err = max(ev_err, abs(Esys + Ep - Ep0) / Ep0); gains.append(Esys)
hbar, m_n, lam_grw, rC_si, kB = 1.054571817e-34, 1.67492749804e-27, 1e-16, 1e-7, 1.380649e-23
dEdt = 3 * hbar ** 2 * lam_grw / (4 * m_n * rC_si ** 2)
dT_year = dEdt * 3.156e7 / (1.5 * kB)
chk("C6 GRW's hit heats with no payer; the same map written by a kick to a partner balances energy event by event",
    abs(gain_grid - gain_theory) / gain_theory < 1e-3 and kick_err < 1e-8 and abs(mom_shift) < 1e-15 and ev_err < 1e-12,
    f"grid <p^2> gain {gain_grid:.5f} vs hbar^2/(2 rC^2) = {gain_theory:.5f}; kick-written state = GRW state to "
    f"{kick_err:.0e}; elastic collisions balance energy to {ev_err:.0e}; GRW for a nucleon: {dEdt:.1e} J/s, "
    f"~{dT_year:.0e} K per year",
    grw_gain_grid=gain_grid, grw_gain_theory=gain_theory, kick_err=kick_err, elastic_err=ev_err,
    grw_dEdt_nucleon_J_per_s=dEdt, grw_dT_per_year_K=dT_year, mean_recoil_energy=float(np.mean(gains)))

# ---------------------------------------------------------------------------------------------------------------
# C7 Diosi-Penrose: a superposition of a mass in two places settles in about tau = hbar / E_G, where E_G is the
# gravitational self-energy of the difference. Uniform sphere, radius R, density 2200 kg/m^3, displaced by d = 2R:
# E_G = G m^2 (6/(5R) - 1/d) = (7/10) G m^2 / R. tau falls like R^-5 and crosses 1 s near half a micron.
G = 6.67430e-11; dens = 2200.0
Rs = np.logspace(-9, -3, 61)
mass = 4 / 3 * np.pi * Rs ** 3 * dens
EG = G * mass ** 2 * (6 / (5 * Rs) - 1 / (2 * Rs)); tau = hbar / EG
slope7 = np.polyfit(np.log(Rs), np.log(tau), 1)[0]
R1s = (hbar / (0.7 * G * (4 / 3 * np.pi * dens) ** 2)) ** 0.2
chk("C7 Diosi-Penrose: the collapse clock built from hbar and G",
    abs(slope7 + 5) < 1e-9 and 1e-7 < R1s < 1e-5,
    f"tau ~ R^{slope7:.2f}; tau = 1 s at R = {R1s * 1e6:.2f} micron; tau(1 nm) = {tau[0]:.1e} s, "
    f"tau(1 mm) = {tau[-1]:.1e} s",
    tau_slope=slope7, R_for_1s_m=R1s, tau_1nm=float(tau[0]), tau_1mm=float(tau[-1]))
C7_DATA = dict(Rs=Rs, tau=tau)

# ---------------------------------------------------------------------------------------------------------------
# C8 The future leans in hindsight only. Qubit: start |i>, a written reading of A at time 1, a final reading F at
# time 2. Sorting by the final outcome f, the middle odds are Aharonov-Bergmann-Lebowitz:
# P(a | i, f) = |<f|P_a|i>|^2 / sum_a' |<f|P_a'|i>|^2, which can be far from Born. Before f is written,
# sum_f P(f) P(a | i, f) = Born's P(a | i) exactly: nothing leaks back.
def rand_state():
    v = rng.normal(size=2) + 1j * rng.normal(size=2); return v / np.linalg.norm(v)
def rand_basis():
    v = rand_state(); u = np.array([-v[1].conjugate(), v[0].conjugate()]); return [v, u]
worst_avg = 0.0; biggest_lean = 0.0
for _ in range(2000):
    i_ = rand_state(); A = rand_basis(); F = rand_basis()
    PA = [np.outer(a, a.conj()) for a in A]
    born = [np.real(i_.conj() @ P @ i_) for P in PA]
    # P(f) with the middle reading written: sum_a |<f|P_a|i>|^2
    avg = np.zeros(2)
    for f in F:
        amps = [abs(f.conj() @ P @ i_) ** 2 for P in PA]
        pf = sum(amps)
        abl = np.array(amps) / pf
        avg += pf * abl
        biggest_lean = max(biggest_lean, np.max(np.abs(abl - born)))
    worst_avg = max(worst_avg, np.max(np.abs(avg - born)))
chk("C8 the future leans in hindsight only: ABL odds can be far from Born, but average back to Born exactly",
    worst_avg < 1e-12 and biggest_lean > 0.5,
    f"largest ABL lean {biggest_lean:.3f}; averaged over the later outcome, back to Born to {worst_avg:.1e} "
    f"(2000 random cases)", largest_lean=biggest_lean, average_err=worst_avg)

npass = sum(v["pass"] for v in R.values())
print(f"\n{npass} of {len(R)} checks pass")

def clean(o):
    if isinstance(o, dict): return {k: clean(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)): return [clean(v) for v in o]
    if isinstance(o, (np.floating, np.integer)): return o.item()
    if isinstance(o, complex): return [o.real, o.imag]
    return o
with open("results.json", "w") as fh:
    json.dump(clean(R), fh, indent=1)
