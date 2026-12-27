"""DRAFT quantum checks. Question: can the chain bridge right to quantum theory? Does the same rung-1 chain, with
i in its steps, give a quantum particle's phase turning in time (e^{-iEt}), so that one chain carries both the wave's twist
(B = i*E, ../4_4_5__twist) and quantum phase? Units hbar = c = 1."""
import json, numpy as np
R = {}
def ok(name, cond, info=""):
    R[name] = {"pass": bool(cond), "info": info}; print(("PASS " if cond else "FAIL ") + name, info)
law = lambda a, b, k=1.0: a + b + k*a*b                       # rung 1
two_dial = lambda a, b, k, d: (a + b + k*a*b)/(1 - d*a*b)     # the repo's two-dial law
E, T = 2.0, 3.0

# Q1: rung 1, k = 1, each step the imaginary input -i E dt. The chain's lift 1 + a_total tends to e^{-iET};
#     at a finite number of steps it drifts off the circle by about E^2 T^2 / (2N) (probability not exactly 1).
res = {}
for N in (10, 100, 1000, 10000):
    a = 0j
    for _ in range(N): a = law(a, -1j*E*T/N)
    res[N] = 1 + a
drift = {N: abs(abs(v) - 1) for N, v in res.items()}
ok("Q1 rung-1 chain with i steps gives e^{-iET}; probability drift falls as 1/N",
   abs(res[10000] - np.exp(-1j*E*T)) < 2e-3 and all(abs(drift[N]*N/(E*E*T*T/2) - 1) < 0.15 for N in (1000, 10000)),
   f"N=10^4: error {abs(res[10000]-np.exp(-1j*E*T)):.1e}; drift*N/(E^2T^2/2) = {drift[10000]*10000/(E*E*T*T/2):.3f}")

# Q2: the two-dial law at k = 0, d = +1 (tangent addition; the d setting for turns) with step x = -tan(E dt/2): the lift
#     f(x) = (1 + ix)/(1 - ix) stays exactly on the circle at every step, and N steps give e^{-iET} exactly.
f = lambda x: (1 + 1j*x)/(1 - 1j*x)
for N in (3, 10, 1000):
    x = 0.0
    for _ in range(N): x = two_dial(x, -np.tan(E*T/N/2), 0.0, 1.0)
    if N == 3: x3 = x
ok("Q2 on the d = +1 setting the chain is exactly on the circle at every step and gives e^{-iET} exactly",
   abs(abs(f(x)) - 1) < 1e-12 and abs(f(x) - np.exp(-1j*E*T)) < 1e-9 and abs(f(x3) - np.exp(-1j*E*T)) < 1e-9,
   f"N=3 error {abs(f(x3)-np.exp(-1j*E*T)):.1e}")

# Q3: same chain, real step -E dtau (imaginary time): decay e^{-E tau} instead of turning. i is the switch (Wick).
a = 0.0; N = 100000
for _ in range(N): a = law(a, -E*T/N)
ok("Q3 same chain with a real step gives decay e^{-E tau} (Wick rotation)", abs((1 + a) - np.exp(-E*T)) < 1e-5, f"{1+a:.6f} vs {np.exp(-E*T):.6f}")

# Q4: the bridges-study helix is the two-step case: input i v composed with itself, 1 + x o x = (1 + iv)^2:
#     real part 1 - v^2 (clock slowdown squared), imag / real = 2v/(1 - v^2) (turns per loop).
v = 0.37; two = 1 + law(1j*v, 1j*v)
ok("Q4 two steps of the quantum chain = the bridges helix: Re = 1 - v^2, Im/Re = 2v/(1 - v^2)",
   abs(two.real - (1 - v*v)) < 1e-15 and abs(two.imag/two.real - 2*v/(1 - v*v)) < 1e-14)

# Q5: gravity in the phase. Two quantum clocks in a passing wave's rate pattern (../ ts2 four-leaf, detector frame),
#     each running the chain with its own winding rate N(t, x): their phase gap is E * integral of (N1 - N2) dt.
w, A, L = 2*np.pi, 1e-3, 0.05; T5 = 1.25; Ns = 20000; dt = T5/Ns   # stop a quarter period past a whole one
def N_at(tt, xx, yy): return np.sqrt(1 + 0.5*w*w*A*np.cos(w*tt)*(xx*xx - yy*yy))   # N^2 = 1 - 1/2 hdd (x^2 - y^2)
lifts = []
for (xx, yy) in [(L, 0.0), (0.0, L)]:
    a = 0j
    track = []
    for n in range(Ns):
        a = law(a, -1j*E*N_at((n + 0.5)*dt, xx, yy)*dt); track.append(1 + a)
    lifts.append(1 + a); tracks = tracks + [np.array(track)] if 'tracks' in dir() else [np.array(track)]
gap = np.angle(lifts[0]/lifts[1])
tt = (np.arange(Ns) + 0.5)*dt
pred = -E*np.sum(N_at(tt, L, 0) - N_at(tt, 0, L))*dt
ok("Q5 one rate pattern drives the quantum phase gap between two places (gravitational-wave phase shift)",
   abs(gap - pred) < 1e-3*abs(pred) + 1e-12, f"gap {gap:.4e}, predicted {pred:.4e}")

# Q6: the same i. The twist is the rate pattern times i (../4_4_5__twist B4); i is also the chain's quarter turn of phase:
#     on d = +1, tan(pi/8) composed with itself is tan(pi/4) = 1, and f(1) = i. A spin-2 pattern turned 45 deg is times i.
x8 = two_dial(np.tan(np.pi/8), np.tan(np.pi/8), 0.0, 1.0)
ok("Q6 same i: quarter turn of the chain's phase = i = a spin-2 pattern turned 45 deg",
   abs(x8 - 1) < 1e-12 and abs(f(x8) - 1j) < 1e-12 and abs(np.exp(2j*np.pi/4) - 1j) < 1e-15)

gap_t = np.unwrap(np.angle(tracks[0]/tracks[1]))
json.dump({"checks": R, "gap_t": list(gap_t[::200]), "t_gap": list(tt[::200]), "drift": {str(k_): v_ for k_, v_ in drift.items()}, "gap": float(gap), "pred": float(pred)},
          open(__file__.replace("checks.py", "results.json"), "w"), indent=1)
print(f"{sum(r['pass'] for r in R.values())} of {len(R)} pass")
