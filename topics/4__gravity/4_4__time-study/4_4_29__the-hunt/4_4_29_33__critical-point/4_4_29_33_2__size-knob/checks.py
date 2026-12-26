"""4.4.29.33.2 Can the slope's own size |1 + k·a|^2 set the size-holding knob? (Dec 2, 2026)

The attempt: get the size-holding setting from the slope's own size, |1 + k·a|^2,
instead of borrowing it. Three readings of "the slope's size holds the clock's size", each checked.
Writes checks_output.txt and results.json; about a minute on one core.

S1  Lasting clock: the slope multiplies the clock once per tick (the lift: slopes multiply). After n ticks the size
    is |m|^n, so only |m| = 1 lasts. The knob comes out infinite: unit clocks, the critical-point page's net.
S2  Stretch fair to the operation: slopes multiply, so stretches add in ln|m|; the quadratic cost of a stretch is
    mu (ln |m|^2)^2. It matches the borrowed shape (|m|^2 - 1)^2 near |m| = 1 (same curvature at mu = lam/4).
    Check that it still makes a vortex core, and that the dial k scales out (so k can't set mu).
S3  The slope's size is the clock's rate (the lift reading of 4.4.29.18, rate e^(-U)): then a size spring is a
    spring on gravity's own field. Measure how far a static dent in the size reaches with spring lam (3D lattice),
    against the core radius the same lam gives (C86: 1.51/sqrt(lam)).
"""
import json, numpy as np
out, res, ok_all = [], {}, True
def say(s): out.append(s); print(s)
def check(name, ok, text):
    global ok_all; ok_all &= bool(ok); say(f"{name} {'PASS' if ok else 'FAIL'}: {text}"); res[name + '_pass'] = bool(ok)

# S1
n = 1000; sizes = {m: abs(m)**n for m in (1.01, 1.0, 0.99)}
res['S1'] = {str(m): float(v) for m, v in sizes.items()}
check('S1', sizes[1.01] > 1e4 and sizes[0.99] < 1e-4 and sizes[1.0] == 1.0,
      f"after {n} ticks a clock of size 1.01, 1, 0.99 has size {sizes[1.01]:.1e}, {sizes[1.0]:.0f}, {sizes[0.99]:.1e}: "
      f"only size exactly 1 lasts, so read this way the knob is infinite and clocks are unit clocks, whose kept turns have "
      f"cores under one cell (4.4.29.33; C86 at knob 2 and up). No width.")

# S2
r = np.array([0.99, 1.01, 0.95, 1.05])
ratio = (np.log(r**2))**2 / (r**2 - 1)**2
rng = np.random.default_rng(5)
a = rng.normal(size=50) + 1j * rng.normal(size=50); k, c = 0.7 + 0.2j, 3.1 - 0.4j
m1 = 1 + k * a; m2 = 1 + (c * k) * (a / c)
lap2 = lambda p: (lambda q: q[2:, 1:-1] + q[:-2, 1:-1] + q[1:-1, 2:] + q[1:-1, :-2] - 4 * p)(np.pad(p, 1, mode='edge'))
def core(lam, shape, L=121, steps=40000):
    eta = 0.9 / (4 + 4 * lam); cc = (L - 1) / 2 + 0.5; y, x = np.indices((L, L)); X, Y = x - cc, y - cc; rr = np.hypot(X, Y)
    p = np.exp(1j * np.arctan2(Y, X)) * (0.5 + 0.5 * np.tanh(rr - 1))
    for _ in range(steps):
        a2 = np.abs(p)**2
        dV = lam * (a2 - 1) if shape == 'gl' else lam * np.log(a2) / a2   # d/d(psi*) of lam/4 (a2-1)^2 or lam/4 (ln a2)^2
        p = p + eta * (lap2(p) - dV * p)
    a2 = np.abs(p)**2; rb = np.round(rr * 2) / 2
    rs = np.unique(rb[rr < L / 3]); prof = np.array([a2[rb == v].mean() for v in rs])
    i = int(np.argmax(prof >= 0.5))
    return (float(np.interp(0.5, prof[i - 1:i + 1], rs[i - 1:i + 1])) if i > 0 else float(rs[0])), float(prof[0])
lams = [0.01, 0.02, 0.05, 0.1]
glr = [core(l, 'gl') for l in lams]; lgr = [core(l, 'log') for l in lams]
res['S2'] = dict(lam=lams, gl=[g[0] for g in glr], log=[g[0] for g in lgr], log_inner=[g[1] for g in lgr],
                 shape_ratio=ratio.tolist(), k_scale=float(np.abs(m1 - m2).max()))
cg = np.array(res['S2']['gl']) * np.sqrt(lams); cl = np.array(res['S2']['log']) * np.sqrt(lams)
res['S2']['gl_const'] = float(cg.mean()); res['S2']['log_const'] = float(cl.mean())
check('S2', abs(ratio[:2] - 1).max() < 0.03 and cl.max() / cl.min() < 1.1 and res['S2']['k_scale'] < 1e-12,
      f"stretch cost mu (ln|m|^2)^2 against the borrowed (|m|^2-1)^2: ratio {ratio[0]:.3f}, {ratio[1]:.3f} at size 0.99, 1.01 "
      f"(same shape near 1); it still makes a vortex core, radius {', '.join(f'{x:.2f}' for x in res['S2']['log'])} cells for "
      f"knob {', '.join(f'{l:g}' for l in lams)} (radius x sqrt(knob) = {cl.min():.2f}-{cl.max():.2f}; borrowed shape "
      f"{cg.mean():.2f}), so the knob still sets it; and the dial scales out (k -> c k with a -> a / c leaves every slope "
      f"unchanged to {res['S2']['k_scale']:.0e}), so k can't fix the knob. Shape derived, knob free.")

# S3: static size dent in 3D with a size spring; decay length vs 1/sqrt(2 lam)
L = 96; kk = 2 * np.pi * np.fft.fftfreq(L); KX, KY, KZ = np.meshgrid(kk, kk, kk, indexing='ij')
k2 = 4 * (np.sin(KX / 2)**2 + np.sin(KY / 2)**2 + np.sin(KZ / 2)**2)
rows = []
for lam in (0.02, 0.05, 0.1, 0.5):
    m2 = 2 * lam                      # curvature of lam/4 (r^2 - 1)^2 at r = 1
    G = np.real(np.fft.ifftn(1.0 / (k2 + m2)))
    d = np.arange(4, 13); g = np.array([G[i, 0, 0] for i in d])
    slope = np.polyfit(d, np.log(g * d), 1)[0]   # g ~ e^{-d/xi} / d
    xi = -1 / slope; rows.append(dict(lam=lam, range=float(xi), predicted=float(1 / np.sqrt(m2)),
                                      core=float(1.51 / np.sqrt(lam))))
res['S3'] = rows
okr = all(abs(x['range'] / x['predicted'] - 1) < 0.05 for x in rows)
rat = np.mean([x['range'] / x['core'] for x in rows]); res['S3_ratio'] = float(rat)
# observation (borrowed, see README): inverse square holds to >= 56 micrometres (Kapner et al. 2007, Yukawa strength 1);
# particle cores are about a femtometre or less (proton charge radius 0.84 fm, read through QED: borrowed).
need = 56e-6 / 0.84e-15; res['S3_needed'] = float(need)
check('S3', okr and 0.3 < rat < 0.7,
      f"read as the clock's rate, a size spring screens: a static dent fades over {', '.join(f'{x['range']:.2f}' for x in rows)} "
      f"cells for knob {', '.join(f'{x['lam']:g}' for x in rows)} (predicted 1/sqrt(2 knob) within 5%), {rat:.2f} of the core "
      f"radius the same knob gives. Gravity would reach about half a particle's width; the inverse square is measured to "
      f"56 micrometres while particle cores are under a femtometre, a ratio of {need:.0e} where this reading gives {rat:.1f}. "
      f"Ruled out: read this way the knob must be zero, and then there is no core.")
say(f"ALL {'PASS' if ok_all else 'FAIL'}")
open('checks_output.txt', 'w').write('\n'.join(out) + '\n')
json.dump(res, open('results.json', 'w'), indent=1)
