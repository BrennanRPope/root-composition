"""Round 2 of page 4.4.29.36: give each cell a size that can move, and see whether the ring holds.

It follows round 1's lead (Dec 3, 2026): a lasting ring needs first-order motion in which a
cell's clock and its size push on each other.

Each cell holds z = 1 + k·a = r·e^{iθ} (the lift; r = 1 is the clock net of round 1). Motions:

  phase   the sync pull turned by i (the path weight's dial k = i, C61) with sizes held at 1:
          θ' = Σ cos(θ_j − θ_i) − 6. One clock per cell, first order.
  path    the sync pull turned by i with sizes free: i z' = −Σ (z_j − z_i). This is the lattice
          motion C61 reads off the path weight (H = Σ_links |z_j − z_i|²); no cost on size.
  lift    path plus the lift's own stretch cost λ·(ln|z|²)² per cell (4.4.29.33.2, C87): fair to
          multiplying slopes, from the lift, but its strength λ is a knob (borrowed).
  width   path plus the width cost (g/2)(|z|² − 1)² per cell: the Ginzburg-Landau / Gross-Pitaevskii
          shape, borrowed (docs/AXIOMS.md section 4). Round 1's fluid row, in these units; g = 0.5 gives
          a core about 1.4 cells thick (1/sqrt(g)), g = 2 and 4 thinner ones (0.7 and 0.5 cells).

All start from round 1's clock ring (sizes 1, no core), radius R, on a periodic L³ net, RK4 at
dt = 0.05 (0.0125 for the stiff costs: the lift's, and the width cost at g > 1). Each sample reads all pierced faces and the ring itself (faces within 3 cells of
where the ring was last seen, looked for again along the axis if it moved further), the smallest size, and the energy.

Writes sized_results.json, sized_snaps.npz (side views for the figures) and sized_output.txt.
About 10 minutes on four cores.
"""
import json
from multiprocessing import Pool
from pathlib import Path
import numpy as np
from ring import ring_phase, plaquettes, lap

HERE = Path(__file__).parent
DT, EVERY = 0.05, 2.5
DT_STIFF = 0.0125  # the lift's cost and the strong width costs are stiff; at 0.05 RK4 lost up to 8 % of the energy
SNAPS = (0, 30, 60, 90)


def box(R):
    return max(48, 2 * R + 28)


def rhs(kind, p):
    if kind == 'path':
        return lambda z: 1j * lap(z)
    if kind == 'lift':
        lam = p
        return lambda z: -1j * (-lap(z) + 2 * lam * np.log(np.abs(z) ** 2) * z / np.abs(z) ** 2)
    if kind == 'width':
        g = p
        return lambda z: -1j * (-lap(z) + g * (np.abs(z) ** 2 - 1) * z)
    if kind == 'phase':
        return lambda t: sum(np.cos(np.roll(t, s, a) - t) for a in range(3) for s in (1, -1)) - 6


def energy(kind, p, z):
    e = sum(np.sum(np.abs(np.roll(z, -1, a) - z) ** 2) for a in range(3))
    n = np.abs(z) ** 2
    if kind == 'lift':
        e += p * np.sum(np.log(n) ** 2)
    if kind == 'width':
        e += 0.5 * p * np.sum((n - 1) ** 2)
    return float(e)


def rk4(f, y, dt):
    k1 = f(y); k2 = f(y + 0.5 * dt * k1); k3 = f(y + 0.5 * dt * k2); k4 = f(y + dt * k3)
    return y + dt / 6 * (k1 + 2 * k2 + 2 * k3 + k4)


def run(kind, p=0.0, R=8, tmax=100.0, snaps=False):
    L = box(R)
    c = np.array((L / 2 + 0.31, L / 2 + 0.17, L / 2 + 0.43))
    th = ring_phase(L, R, centre=c)
    y = th.copy() if kind == 'phase' else np.exp(1j * th)
    f = rhs(kind, p)
    dt = DT_STIFF if kind == 'lift' or (kind == 'width' and p > 1) else DT
    z0, r0 = c[2], float(R)
    rows, pics = [], {}
    e0 = None
    for i in range(int(round(tmax / dt)) + 1):
        t = i * dt
        if i % int(round(EVERY / dt)) == 0:
            ang = y if kind == 'phase' else np.angle(y)
            pts, _ = plaquettes(ang)
            near = 0
            if len(pts) and r0 > 0:
                rho = np.hypot(pts[:, 0] - c[0], pts[:, 1] - c[1])
                dz = (pts[:, 2] - z0 + L / 2) % L - L / 2
                sel = (np.abs(rho - r0) < 3) & (np.abs(dz) < 3)
                if not sel.any():   # lost it between samples: look again along the whole axis
                    band = np.abs(rho - r0) < 3
                    if band.any():
                        zc = np.median(dz[band])
                        sel = band & (np.abs(dz - zc) < 3)
                near = int(sel.sum())
                if near:
                    z0 = z0 + dz[sel].mean()
                    r0 = float(np.sqrt((rho[sel] ** 2).mean()))
            if not near:
                r0 = 0.0
            if kind == 'phase':
                small, en = 1.0, None
            else:
                small = float(np.abs(y).min())
                en = energy(kind, p, y)
                e0 = en if e0 is None else e0
            rows.append([round(t, 2), len(pts), near, round(r0, 3), round(float(z0), 3), round(small, 3),
                         None if en is None else round(en / e0 - 1, 6)])
            if snaps and any(abs(t - s) < 1e-9 for s in SNAPS):
                sl = y[:, int(round(c[1])), :]
                pics[f't{int(t)}_angle'] = (sl if kind == 'phase' else np.angle(sl)).astype(np.float16)
                pics[f't{int(t)}_size'] = (np.ones_like(sl, float) if kind == 'phase' else np.abs(sl)).astype(np.float16)
        y = rk4(f, y, dt)
        if not np.all(np.isfinite(y)):
            rows.append([round(t, 2), -1, 0, 0, 0, 0, None])
            break
    return dict(kind=kind, p=p, R=R, L=L, rows=rows), pics


JOBS = [('phase', 0.0, 8, 30.0, True), ('path', 0.0, 8, 100.0, True),
        ('lift', 0.05, 8, 100.0, False), ('lift', 0.25, 8, 100.0, True), ('lift', 1.0, 8, 100.0, False),
        ('width', 0.5, 8, 100.0, True), ('lift', 0.25, 12, 100.0, False), ('width', 0.5, 12, 100.0, False),
        ('width', 2.0, 8, 100.0, False), ('width', 4.0, 8, 100.0, False)]


def job(a):
    return run(*a)


def summary(r):
    rows = r['rows']
    gone = next((q[0] for q in rows if q[2] == 0), None)
    alive = [q for q in rows if q[2] > 0]
    last = alive[-1]
    speed = (alive[0][4] - last[4]) / last[0] if last[0] > 0 else 0.0
    rmin = min(q[3] for q in alive)
    drift = max((abs(q[6]) for q in rows if q[6] is not None), default=None)
    tag = f"{r['kind']:5s} p={r['p']:<4} R={r['R']:2d}"
    return (f"{tag}: ring {'gone at t = %g' % gone if gone is not None else 'still there at t = %g' % last[0]}; "
            f"radius {last[3]:.2f} at t = {last[0]:g} (smallest {rmin:.2f}); travelled {alive[0][4]-last[4]:.1f} cells "
            f"({speed:.3f} per unit time); all pierced faces at the end {rows[-1][1]}; smallest size {min(q[5] for q in rows):.2f}"
            + (f"; energy drift {drift:.1e}" if drift is not None else ''))


if __name__ == '__main__':
    with Pool(4) as pool:
        out = pool.map(job, JOBS)
    res = [o[0] for o in out]
    pics = {f"{r['kind']}_{r['p']}_{k}": v for (r, ps) in out for k, v in ps.items()}
    (HERE / 'sized_results.json').write_text(json.dumps(res))
    np.savez_compressed(HERE / 'sized_snaps.npz', **pics)
    lines = [summary(r) for r in res]
    (HERE / 'sized_output.txt').write_text('\n'.join(lines) + '\n')
    print('\n'.join(lines))
