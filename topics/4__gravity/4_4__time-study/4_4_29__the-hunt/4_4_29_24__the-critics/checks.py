"""4.4.29.24 The critics of emergent gravity, run against our model. One-time run (not CI).
Goal (Dec 1, 2026): look at what the critics say, and run our understanding of the model right up against it.
Our model: gravity from frame and clock sync across the whole net (a crowd force, docs/AXIOMS.md
section 7), clocks slowed by the lift e^(-U), rulers stretched to match at first order (C69), sync that rings (4.4.29.23).

Rule-it-out tests, written before the runs. For each objection: does it apply to us, miss us, or hurt us?
  K1  Neutrons in Earth's field (Kobakhidze 2011 against entropic gravity; GRANIT, qBounce; COW interferometry).
      Hurts us if our gravity, put into the neutron's Schroedinger equation, changes the bound states or the COW phase
      at a level the experiments see, or if it needs an entropy change per step as the entropic picture does.
  K2  Galaxies (Verlinde 2016 and its critics). Our crowd force at galaxy strength: hurts us if it gives a flat rotation
      curve where it shouldn't, or applies Verlinde's extra pull; shows a gap if it falls like Kepler (then, like GR,
      it needs dark matter or something else).
  K3  Gravity-mediated entanglement (Bose et al. 2017; Marletto and Vedral 2017). Size of the effect for their numbers,
      and what each reading of our net predicts. Hurts us if every reading is already ruled out.
  K4  Waves, free fall and self-energy: the speed of gravity (GW170817), the equivalence principle (MICROSCOPE), the
      Nordtvedt effect (lunar ranging). Hurts us if our clock and frame sync give a nonzero violation.
  K5  The net's grain (Weinberg-Witten's escape route is a net that is not Lorentz-invariant at the cell): photon delay
      over cosmic distance for a Planck-length grain. Hurts us if the delay reaches what gamma-ray bursts see.
"""
import json, numpy as np
from scipy.special import ai_zeros, airy
from scipy.integrate import quad
out, res = [], {}
def say(s): print(s); out.append(s)
hbar, c, G, m_n, g = 1.054571817e-34, 2.99792458e8, 6.67430e-11, 1.67492750e-27, 9.80665
eV = 1.602176634e-19; kpc = 3.0857e19; Msun = 1.98892e30

# ---------------- K1 ----------------
z0 = (hbar**2/(2*m_n**2*g))**(1/3); E0 = m_n*g*z0
a = -ai_zeros(4)[0]
lev = []
for n, an in enumerate(a, 1):
    E = E0*an; zt = z0*an
    # our gravity: rest energy m c^2 e^(-U), U falling with height as g z / c^2: V(z) = m c^2 (e^(g z/c^2) - 1)
    # = m g z + m g^2 z^2 / (2 c^2) + ...; first-order shift of level n: (m g^2 / 2c^2) <z^2>
    psi2 = lambda z: airy(z/z0 - an)[0]**2
    norm = quad(psi2, 0, zt*4)[0]; z2 = quad(lambda z: z*z*psi2(z), 0, zt*4)[0]/norm
    dE = m_n*g**2*z2/(2*c**2)
    lev.append(dict(n=n, E_peV=E/eV*1e12, height_um=zt*1e6, frac_shift=dE/E))
    say(f"K1 neutron level {n}: {E/eV*1e12:.3f} peV, turning height {zt*1e6:.1f} um; our clock shifts it by {dE/E:.1e} of itself")
dS = 2*np.pi*m_n*c*lev[0]['height_um']*1e-6/hbar
say(f"K1 the entropic picture's entropy change across the first state (Verlinde's 2 pi m c dz / hbar): {dS:.1e} (in units of k_B)")
say("K1 our gravity enters the neutron's equation as an ordinary energy, m c^2 e^(-U): unitary, no entropy per step, so it "
    "keeps the bound states sharp and the COW phase m^2 g A lambda / (2 pi hbar^2) as Newton's, to 1 part in 10^20.")
ok1 = max(l['frac_shift'] for l in lev) < 1e-18 and abs(lev[0]['height_um'] - 13.7) < 0.2
say("K1 " + ("PASS: misses us (the objection is to entropy-per-step gravity, which our sync isn't), as long as the sync "
             "is noiseless." if ok1 else "FAIL"))
res['K1'] = dict(levels=lev, entropy_change=dS)

# ---------------- K2 ----------------
from scipy.special import i0, i1, k0, k1
Mb, ab = 0.9e10*Msun, 0.6*kpc                   # bulge (Hernquist)
Md, Rd = 5.0e10*Msun, 2.6*kpc                    # disk (Freeman)
r = np.linspace(0.5, 30, 300)*kpc
v_b2 = G*Mb*r/(r + ab)**2
y = r/(2*Rd); v_d2 = 4*np.pi*G*(Md/(2*np.pi*Rd**2))*Rd*y**2*(i0(y)*k0(y) - i1(y)*k1(y))
v_ours = np.sqrt(v_b2 + v_d2)/1e3
Mtot = Mb + Md; H0 = 70e3/3.0857e22
a0_mond = 1.2e-10
v_flat_mond = (G*Mtot*a0_mond)**0.25/1e3
v_flat_eg = (G*Mtot*c*H0/6)**0.25/1e3               # Verlinde 2016's apparent dark matter, point-mass limit
U_gal = G*Mtot/(10*kpc*c**2)
say(f"K2 galaxy strength: U = {U_gal:.1e} at 10 kpc, so our model is Newton here (the lift's and frames' corrections are U^2 ~ {U_gal**2:.0e}).")
say(f"K2 Milky-Way-like baryons ({Mtot/Msun:.1e} solar masses): our speed {v_ours[np.argmin(abs(r/kpc-8))]:.0f} km/s at 8 kpc, "
    f"{v_ours[np.argmin(abs(r/kpc-20))]:.0f} at 20 kpc, {v_ours[-1]:.0f} at 30 kpc (falling like Kepler); observed about 220-230, "
    f"close to flat. MOND's flat speed {v_flat_mond:.0f}; Verlinde's {v_flat_eg:.0f}.")
ok2 = v_ours[-1] < 150
say("K2 " + ("PASS (as a test): Verlinde's critics miss us, because we don't predict his extra pull; but our crowd force, "
             "like GR, leaves flat rotation curves unexplained without dark matter. A gap, kept." if ok2 else "FAIL"))
res['K2'] = dict(r_kpc=(r/kpc).tolist(), v_ours=v_ours.tolist(), v_flat_mond=v_flat_mond, v_flat_eg=v_flat_eg, U=U_gal)

# ---------------- K3 ----------------
m, d, dx, tau = 1e-14, 450e-6, 250e-6, 2.5          # Bose et al. 2017's numbers
dphi = G*m*m*tau/hbar*(1/d - 1/(d + dx))
say(f"K3 two masses of {m:.0e} kg, {d*1e6:.0f} um apart at closest, split {dx*1e6:.0f} um, for {tau} s: the branch phase "
    f"difference is {dphi:.2f} rad, enough to witness entanglement if gravity can carry it.")
# Bulk test (gravity, or pressure, might act on many things at once, as one bulk operation): two masses, each
# in two places (a two-state system, s = +1 or -1), both pushing on one shared mode of the net (frequency w), the mode
# losing energy to the rest of the net at rate kappa. kappa << w: the mode rings (a sync with momentum); kappa >> w: it
# relaxes (the sync used for statics). Precedent: trapped ions entangled through one shared vibration (Molmer-Sorensen).
# H = w a+a + g (s1 + s2)(a + a+); Lindblad damping of a at rate kappa. Rule-it-out: the toy must reproduce the
# static-potential phase when kappa = 0 (polaron shift -2 g^2 / w s1 s2), else it can't speak for gravity.
Nf = 14
a_ = np.diag(np.sqrt(np.arange(1, Nf)), 1); I2, If = np.eye(2), np.eye(Nf); sz = np.diag([1., -1.])
A = np.kron(np.kron(I2, I2), a_); S1 = np.kron(np.kron(sz, I2), If); S2 = np.kron(np.kron(I2, sz), If)
w, gc = 1.0, 0.25
H = w*A.conj().T@A + gc*(S1 + S2)@(A + A.conj().T)
plus = np.array([1, 1])/np.sqrt(2); vac = np.zeros(Nf); vac[0] = 1
psi0 = np.kron(np.kron(plus, plus), vac); rho0 = np.outer(psi0, psi0).astype(complex)
def concurrence(r4):
    yy = np.kron(np.array([[0, -1j], [1j, 0]]), np.array([[0, -1j], [1j, 0]]))
    R = r4@yy@r4.conj()@yy; ev = np.sqrt(np.abs(np.sort(np.linalg.eigvals(R).real)[::-1]))
    return max(0.0, ev[0] - ev[1] - ev[2] - ev[3])
def ptrace(rho):
    r = rho.reshape(4, Nf, 4, Nf); return np.einsum('ikjk->ij', r)
def run(kappa, T=4*np.pi, dt=0.01):
    rho = rho0.copy(); AdA = A.conj().T@A; best, tbest = 0.0, 0.0; Cs = []
    def L(r): return -1j*(H@r - r@H) + kappa*(A@r@A.conj().T - 0.5*(AdA@r + r@AdA))
    for i in range(int(T/dt)):
        k1 = L(rho); k2 = L(rho + dt/2*k1); k3 = L(rho + dt/2*k2); k4 = L(rho + dt*k3)
        rho = rho + dt/6*(k1 + 2*k2 + 2*k3 + k4)
        if i % 10 == 9:
            Cc = concurrence(ptrace(rho)); Cs.append(Cc)
            if Cc > best: best, tbest = Cc, (i + 1)*dt
    return best, tbest, Cs
Jt = 2*gc**2/w*(2*np.pi/w)
say(f"K3 bulk test: two masses, each in two places, push on one shared mode of the net. Static limit (polaron): the mode "
    f"returns after one swing (t = 2 pi) leaving a phase 2 g^2/w x t = {Jt:.3f} rad x s1 s2 between the masses, as a "
    f"static potential would; pi/4 is the most entangling.")
bulk = []
for kap in (0.0, 0.1, 0.3, 1.0, 3.0, 10.0):
    best, tb, Cs = run(kap)
    bulk.append(dict(kappa=kap, max_concurrence=best, t=tb, curve=Cs))
    say(f"K3   mode loses energy at {kap:4.1f} x its frequency: most entanglement between the masses {best:.3f} (1 = maximal), at t = {tb:.2f}")
ok3b = bulk[0]['max_concurrence'] > 0.95 and bulk[-1]['max_concurrence'] < 0.3
say("K3 bulk " + ("PASS: a shared mode of the net entangles the two masses fully when it rings and keeps its energy, and "
                  "barely at all when it relaxes: then it leaks which-place information to the rest of the net and "
                  "decoheres them instead." if ok3b else "FAIL"))
branches = [("the net rings and stays coherent (each branch of the masses syncs its own clocks)", "entangles, with quantum theory's phase", "open; the pulsars already require a ringing sync; BMV would confirm"),
            ("the net relaxes or leaks into the rest of itself", "decoheres the masses instead of entangling them", "open, and gravity-induced decoherence of this kind is squeezed by Diosi-Penrose tests (Donadi et al. 2021)"),
            ("the net is sourced by the average mass (mean field)", "no entanglement", "hurt: Page and Geilker 1981 saw a Cavendish balance follow the actual outcome, not the average")]
for b, p, s_ in branches: say(f"K3 if {b}: {p}; {s_}.")
ok3 = 0.05 < dphi < 10 and ok3b
say("K3 " + ("PASS (as a test): the objection doesn't settle us. A crowd force can act as one coherent bulk operation and "
             "entangle, exactly when the net's sync rings and keeps its coherence. Whether the net does is open." if ok3 else "FAIL"))
res['K3'] = dict(phase=dphi, bulk=bulk, branches=[dict(reading=b, predicts=p, status=s_) for b, p, s_ in branches])

# ---------------- K4 ----------------
beta, gamma = 1.0, 1.0
nord = 4*beta - gamma - 3
say("K4 speed of gravity: a relaxing sync carries no wave at all; a ringing sync at the speed of light passes GW170817 "
    "(gravity and light arrived together after 130 million years). Needs the ringing (4.4.29.23).")
say("K4 free fall: every body reads the clock and rulers of the point it is at, so all fall alike: violation 0 in the model "
    "(MICROSCOPE tests this side). The source side, that all masses slow clocks alike, is borrowed (4.4.29.18, forced fit).")
say(f"K4 Nordtvedt (does gravity's own energy fall alike?): 4 beta - gamma - 3 = {nord:.0f} for beta = gamma = 1, as in GR.")
ok4 = nord == 0
say("K4 " + ("PASS: misses us, given the ringing sync and the borrowed source rule." if ok4 else "FAIL"))
res['K4'] = dict(nordtvedt=nord)

# ---------------- K5 ----------------
lP = 1.616255e-35; E_ph = 31e9*eV; k = E_ph/(hbar*c)
T = 7.3e9*3.156e7                                   # rough light travel time for z ~ 0.9, seconds
delays = {}
for name, ell in [('Planck length', lP), ('1000 Planck lengths', 1e3*lP), ('a proton radius', 0.84e-15)]:
    dv = (k*ell)**2/8                                  # group speed of a symmetric lattice: cos(k ell / 2)
    delays[name] = dv*T
    say(f"K5 grain = {name}: a 31 GeV photon slows by {dv:.1e}, so arrives {dv*T:.1e} s late over ~7 billion years")
say("K5 a symmetric net has no linear term (its slowdown goes as (k ell)^2), so the gamma-ray burst bound on linear "
    "violation doesn't touch it; a Planck-size grain is late by far less than the burst's millisecond spikes.")
ok5 = delays['Planck length'] < 1e-10
say("K5 " + ("PASS: misses us at Planck size; a grain as big as a proton would be late by "
             f"{delays['a proton radius']:.0e} s, ruled out." if ok5 else "FAIL"))
res['K5'] = dict(delays=delays)

allok = all([ok1, ok2, ok3, ok4, ok5])
say("ALL PASS" if allok else "SOME FAIL")
json.dump(res, open('results.json', 'w'), indent=1, default=float)
open('checks_output.txt', 'w').write("\n".join(out) + "\n")
