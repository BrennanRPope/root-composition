"""4.4.29.33.1 Free clock sizes near the critical point (Dec 2, 2026).

Here each clock's size may move as well as its turn. Built from docs/AXIOMS.md
and the critical-point page 4.4.29.33 only. A clock is now any complex value psi = r e^{i theta} (axiom 6 lets turns
multiply by any value). Four runs, writes runs_results.json, about 12 minutes on one core.

F1  Sizes free, sync cost alone (|psi_i - psi_j|^2 / 2, the unit-clock cost 1 - cos with the sizes let go):
    the net becomes linear. Put energy in long waves only and watch whether any reaches short waves.
F2  A cost fair to every shared multiplication (not only shared turns) depends only on ratios psi_j / psi_i.
    Check fairness, check the log-ratio cost splits into a size part and a turn part, and relax a vortex with
    the symmetric ratio cost from a dipped core to see whether the dip survives.
F3  Borrowed (forced fit): add a size-holding cost lam/4 (|psi|^2 - 1)^2 (Ginzburg-Landau). Relax one straight
    vortex at rest and read the core radius (where |psi|^2 = 1/2) for several lam.
F4  Same borrowed cost, lam = 0.5, at temperature. A heat bath (Metropolis) is used as a measuring tool only:
    with free sizes the closed net settles too slowly to measure (see README). Read how far size ripples
    reach, xi_size (second moment of the size-squared structure factor, two smallest wave numbers), and the
    agreement ratio <|m|^4>/<|m|^2>^2, for 12^3, 16^3, 24^3 cells.
"""
import json, time, numpy as np
DT = 0.05

def lap3(p):
    s = -6 * p
    for ax in range(3):
        for sg in (1, -1):
            s = s + np.roll(p, sg, ax)
    return s

def force(p, lam):
    f = lap3(p)
    return f - lam * p * (np.abs(p)**2 - 1) if lam else f

def step(p, q, f, lam):
    q += 0.5 * DT * f; p += DT * q; f = force(p, lam); q += 0.5 * DT * f
    return p, q, f

def f1_spread(lam, L=12, T=400.0, amp=0.6, seed=3):
    rng = np.random.default_rng(seed); sh = (L,) * 3
    k = np.fft.fftfreq(L) * 2 * np.pi; KX, KY, KZ = np.meshgrid(k, k, k, indexing='ij')
    w2 = 4 * (np.sin(KX / 2)**2 + np.sin(KY / 2)**2 + np.sin(KZ / 2)**2)
    low, hi = (w2 > 0) & (w2 < 0.6), w2 > 3.0
    z = np.zeros(sh, complex); z[low] = rng.normal(size=low.sum()) + 1j * rng.normal(size=low.sum())
    d = np.fft.ifftn(z); d *= amp / np.sqrt((np.abs(d)**2).mean())
    p = np.ones(sh, complex) + d; q = np.zeros(sh, complex); f = force(p, lam)
    def mode_e(p, q):
        P, Q = np.fft.fftn(p - p.mean()), np.fft.fftn(q)
        return 0.5 * (np.abs(Q)**2 + w2 * np.abs(P)**2)
    e0 = mode_e(p, q)
    for _ in range(int(T / DT)):
        p, q, f = step(p, q, f, lam)
    e1 = mode_e(p, q)
    return float(e0[hi].sum() / e0.sum()), float(e1[hi].sum() / e1.sum())

def f2():
    rng = np.random.default_rng(1); sh = (6,) * 3
    psi = np.exp(0.5 * rng.normal(size=sh)) * np.exp(2j * np.pi * rng.random(sh))
    logc = lambda ps: sum((np.abs(np.log(np.roll(ps, -1, a) / ps))**2).sum() / 2 for a in range(3))
    symc = lambda ps: sum((np.abs(np.roll(ps, -1, a) / ps - 1)**2 + np.abs(ps / np.roll(ps, -1, a) - 1)**2).sum()
                          for a in range(3))
    c = 2.7 * np.exp(1.1j)
    wr = lambda x: (x + np.pi) % (2 * np.pi) - np.pi
    u, th = np.log(np.abs(psi)), np.angle(psi)
    split = sum(((np.roll(u, -1, a) - u)**2).sum() / 2 + (wr(np.roll(th, -1, a) - th)**2).sum() / 2 for a in range(3))
    # relax the size field around a fixed vortex turn pattern with the symmetric ratio cost
    L = 41; cc = (L - 1) / 2 + 0.5; y, x = np.indices((L, L)); r = np.hypot(x - cc, y - cc)
    TH = np.arctan2(y - cc, x - cc); U = np.log(np.tanh(r / 3) + 1e-3)
    mask = np.zeros_like(U, bool); mask[1:-1, 1:-1] = True
    dip0 = float(U[mask].max() - U[mask].min())
    for _ in range(20000):
        g = np.zeros_like(U)
        for a in (0, 1):
            for s in (1, -1):
                du, dth = np.roll(U, -s, a) - U, np.roll(TH, -s, a) - TH
                g -= 4 * np.sinh(2 * du) - 4 * np.cos(dth) * np.sinh(du)
        U[mask] -= 0.02 * g[mask]; U[~mask] = U[mask].mean()
    return dict(fair_log=float(abs(logc(c * psi) - logc(psi))), fair_sym=float(abs(symc(c * psi) - symc(psi))),
                split=float(abs(logc(psi) - split)), dip_start=dip0, dip_end=float(U[mask].max() - U[mask].min()))

def f3_core(lam, L=101, steps=40000):
    eta = 0.9 / (4 + lam)
    lap2 = lambda p: (lambda q: q[2:, 1:-1] + q[:-2, 1:-1] + q[1:-1, 2:] + q[1:-1, :-2] - 4 * p)(np.pad(p, 1, mode='edge'))
    c = (L - 1) / 2 + 0.5; y, x = np.indices((L, L)); X, Y = x - c, y - c; r = np.hypot(X, Y)
    p = np.exp(1j * np.arctan2(Y, X)) * np.tanh(r)
    for _ in range(steps):
        p = p + eta * (lap2(p) - lam * p * (np.abs(p)**2 - 1))
    a = np.abs(p)**2; rb = np.round(r * 2) / 2
    rs = np.unique(rb[r < L / 3]); prof = np.array([a[rb == v].mean() for v in rs])
    i = int(np.argmax(prof >= 0.5))
    rh = float(np.interp(0.5, prof[i - 1:i + 1], rs[i - 1:i + 1])) if i > 0 else float(rs[0])
    return rh, rs[:30].tolist(), prof[:30].tolist()

def f4_mc(L, T, lam, seed, nth=1000, nm=5000):
    rng = np.random.default_rng(seed); sh = (L,) * 3
    p = np.ones(sh, complex)
    par = (np.indices(sh).sum(0) % 2).astype(bool); masks = (par, ~par)
    d = 0.5 * np.sqrt(T) + 0.3; rec = []; S1 = S2 = 0.0
    k1, k2 = 4 * np.sin(np.pi / L)**2, 4 * np.sin(2 * np.pi / L)**2
    for sw in range(nth + nm):
        for m in masks:
            nb = sum(np.roll(p, sg, ax) for ax in range(3) for sg in (1, -1))
            pn = p + d * (rng.normal(size=sh) + 1j * rng.normal(size=sh))
            a0, a1 = np.abs(p)**2, np.abs(pn)**2
            dE = 3 * (a1 - a0) - np.real((pn - p) * np.conj(nb)) + 0.25 * lam * ((a1 - 1)**2 - (a0 - 1)**2)
            ok = m & (rng.random(sh) < np.exp(-np.clip(dE, -50, 50) / T))
            p = np.where(ok, pn, p)
        if sw >= nth:
            a = np.abs(p)**2; rec.append(abs(p.mean())**2)
            for ax in range(3):
                A = a.mean(axis=tuple(i for i in range(3) if i != ax)); F = np.abs(np.fft.fft(A))**2
                S1 += F[1] + F[-1]; S2 += F[2] + F[-2]
    r = np.array(rec); R = S1 / S2; m2x = (k2 - R * k1) / (R - 1)
    return dict(xi_size=float(1 / np.sqrt(m2x)) if m2x > 0 else float('nan'),
                ratio=float((r**2).mean() / r.mean()**2), m2=float(r.mean()))

if __name__ == '__main__':
    t0 = time.time(); out = {}
    out['F1'] = {str(lam): f1_spread(lam) for lam in (0.0, 0.5)}; print('F1', out['F1'], flush=True)
    out['F2'] = f2(); print('F2', out['F2'], flush=True)
    out['F3'] = {}
    for lam in (0.02, 0.05, 0.1, 0.2, 0.5, 1, 2, 5, 20):
        rh, rs, prof = f3_core(lam); out['F3'][str(lam)] = dict(r_half=rh, r=rs, prof=prof)
        print('F3', lam, round(rh, 3), flush=True)
    out['F4'] = []
    for L in (12, 16, 24):
        for T in (0.6, 0.9, 1.0, 1.1, 1.3):
            rs = [f4_mc(L, T, 0.5, 7000 + 100 * L + int(100 * T) + k) for k in range(3)]
            xs = [x['xi_size'] for x in rs]
            row = dict(L=L, T=T, xi_size=float(np.nanmean(xs)), xi_size_sd=float(np.nanstd(xs)),
                       ratio=float(np.mean([x['ratio'] for x in rs])), m2=float(np.mean([x['m2'] for x in rs])))
            out['F4'].append(row); print('F4', row, f'{time.time()-t0:.0f}s', flush=True)
    json.dump(out, open('runs_results.json', 'w'), indent=1)
