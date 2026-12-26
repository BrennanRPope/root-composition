"""Three ways to map the law a + b + k*a*b onto a vortex crowd, each with a test the definitions don't decide.
Plain names: scaling dial k, wall -1/k, lift 1 + k*a.  numpy only.

Mapping 1, the lift is the superfluid's wave psi (normalized to 1 far away).  Composing vortices by the law is then
  multiplying their waves, and a vortex core is where the element reaches the wall -1/k (lift 0), the law's absorbing
  element.  Test: compose two opposite vortices by the law, run the true wave equation (Gross-Pitaevskii), follow the
  cores (the wall points) and compare their speed with the point-vortex crowd the fluid lens uses (speed 1/d).
Mapping 2, the law as the rule for "at least one" of several chances (k = -1 for independent chances; another k for
  chances that move together).  Event A_i = "vortex i is in a given half of the disk".  Fit one k from pairs, then
  predict "at least one of n" for n = 3..10 from the law's own n-fold composition.  Random crowd: k = -1.  Perfect
  clumping: the element sits at the wall (k = -1/p), the absorbing element.
Mapping 3, the hidden rotation: no dice at all.  Start crowds from samples, let them move by their own
  deterministic flow (every vortex circling the others), and ask whether time averages along that motion give the
  same k and the same order as the random sampling.  If so, the randomness is carried by deterministic rotation.
"""
import json, numpy as np
from math import comb
import vortex_temperature as vt

# ---------------------------------------------------------------- mapping 1: Gross-Pitaevskii, cores at the wall
def gp_dipole_speed(d, L=64.0, n=192, dt=0.02, T=16.0, k=1.0):
    """Units: healing length 1, sound speed 1, circulation 2 pi.  Returns measured and point-vortex speeds."""
    x = (np.arange(n) - n/2)*L/n; X, Y = np.meshgrid(x, x)
    def vortex(x0, s):                    # one vortex: Pade-type core profile times a winding phase
        r2 = (X - x0)**2 + Y**2
        return np.sqrt(r2/(r2 + 2.0))*np.exp(1j*s*np.arctan2(Y, X - x0))
    a1, a2 = (vortex(-d/2, +1) - 1)/k, (vortex(d/2, -1) - 1)/k        # the two vortices as elements of the law
    psi = 1 + k*(a1 + a2 + k*a1*a2)                                     # composed by the law; lift = psi
    # smooth the seam where the box wraps (far field is ~1 there): fade the phase to 0 near the edge
    w = np.exp(-((np.maximum(np.abs(X), np.abs(Y)) - L/2 + 6)/2).clip(0)**2)
    psi = np.abs(psi)*np.exp(1j*np.angle(psi)*w)
    kk = 2*np.pi*np.fft.fftfreq(n, L/n); K2 = kk[None, :]**2 + kk[:, None]**2
    half = np.exp(-0.25j*K2*dt)
    track = []
    for step in range(int(T/dt) + 1):
        if step % 25 == 0:
            m = np.abs(psi)**2; m[:, n//2:] = 9            # left core only (the + vortex)
            i, j = np.unravel_index(np.argmin(m), m.shape)
            ys = [m[(i + o) % n, j] for o in (-1, 0, 1)]; den = ys[0] - 2*ys[1] + ys[2]
            track.append((step*dt, x[i] + (0.5*(ys[0] - ys[2])/den if den > 0 else 0)*L/n))
        psi = np.fft.ifft2(half*np.fft.fft2(psi))
        psi *= np.exp(-1j*dt*(np.abs(psi)**2 - 1))
        psi = np.fft.ifft2(half*np.fft.fft2(psi))
    t, yc = np.array(track).T; use = t > 3                              # skip the first moments while the core settles
    speed = abs(np.polyfit(t[use], yc[use], 1)[0])
    return dict(d=d, speed=float(speed), point_vortex=1.0/d, track_t=t.tolist(), track_y=yc.tolist())


def wall_is_absorbing(k=0.7):
    rng = np.random.default_rng(4); a = rng.normal(size=50) + 1j*rng.normal(size=50); w = -1/k
    return float(np.max(np.abs(a + w + k*a*w - w)))


# ---------------------------------------------------------------- mapping 2: one k for "at least one of n"
ANGLES = np.linspace(0, 2*np.pi, 36, endpoint=False)

def none_of_n(Zs, s, nmax=10):
    """P(none of n spin-+ vortices lies in a half disk), averaged over half-disk directions (the crowd has no
    preferred direction) and over which n are picked (they are interchangeable).  Zs: (samples, N)."""
    zp = Zs[:, s > 0]; m_tot = zp.shape[1]
    out = np.zeros(nmax + 1)
    for th in ANGLES:
        m = (np.real(zp*np.exp(-1j*th)) > 0).sum(1)                   # how many are in this half
        for n in range(nmax + 1):
            out[n] += np.mean([comb(m_tot - mi, n)/comb(m_tot, n) for mi in m])
    return out/len(ANGLES)


def law_prediction(p, k, n):
    """'At least one of n' when each has chance p and the chances compose by the law with dial k."""
    return ((1 + k*p)**n - 1)/k if k != 0 else n*p


def fit_k_and_predict(P0):
    p = 1 - P0[1]; u2 = 1 - P0[2]
    k = (u2 - 2*p)/p**2                                               # from a o a = 2a + k a^2
    pred = np.array([law_prediction(p, k, n) for n in range(len(P0))])
    actual = 1 - P0
    return float(p), float(k), pred, actual, float(np.max(np.abs(pred[3:] - actual[3:])))


# ---------------------------------------------------------------- mapping 3: deterministic motion, no dice
def velocity(z, s):
    """Kirchhoff's equations in the disk, from the same energy the sampling uses: dz/dt = -i grad_i H / s_i,
    grad = d/dx + i d/dy.  grad of log|f|^2 for analytic f is 2 conj(f'/f)."""
    zi, zj = z[..., :, None], z[..., None, :]
    dz = zi - zj
    pair = -(2*dz)/(np.abs(dz)**2 + vt.CORE**2)/(4*np.pi)              # free-space pair term
    img = -(2*zj)/(1 - np.conj(zi)*zj)/(4*np.pi)                         # image of vortex j
    S = s[:, None]*s[None, :]; off = 1 - np.eye(len(s))
    grad = (S*off*(pair + img)).sum(-1) - z/(2*np.pi*(1 - np.abs(z)**2))  # last: half the self-image term's gradient
    return -1j*grad/s


def run_deterministic(z0, s, T=12.0, dt=2e-4, every=50):
    z = z0.copy(); kept = []; f = lambda q: velocity(q, s)
    for step in range(int(T/dt)):
        k1 = f(z); k2 = f(z + 0.5*dt*k1); k3 = f(z + 0.5*dt*k2); k4 = f(z + dt*k3)
        z = z + dt*(k1 + 2*k2 + 2*k3 + k4)/6
        if step % every == 0 and step*dt > 1.0: kept.append(z.copy())
    return np.array(kept)                                             # (times, chains, N)


if __name__ == "__main__":
    res = {}
    # mapping 1
    res["wall_absorbing_err"] = wall_is_absorbing()
    res["gp"] = [gp_dipole_speed(d) for d in (4.0, 6.0, 8.0, 12.0)]
    for r in res["gp"]:
        print(f"GP dipole d = {r['d']:4.1f}: core speed {r['speed']:.4f}, point-vortex 1/d = {r['point_vortex']:.4f}, ratio {r['speed']/r['point_vortex']:.3f}")
    # mapping 2 (random sampling)
    s, Z = vt.sample()
    res["betaN"] = vt.BETAN.tolist(); res["union"] = []
    for b, bn in enumerate(vt.BETAN):
        P0 = none_of_n(Z[:, b], s); p, k, pred, act, err = fit_k_and_predict(P0)
        res["union"].append(dict(betaN=float(bn), p=p, k=k, max_err_n3_to_10=err, actual=act.tolist(), law=pred.tolist(),
                                 independent=[law_prediction(p, -1.0, n) for n in range(11)]))
        print(f"sampling beta*N {bn:6.0f}: p {p:.3f}  k {k:+.3f}  wall at {-1/k if k else float('inf'):+.3f}  max error n=3..10 {err:.4f}")
    # mapping 3 (deterministic motion from 6 starting crowds per setting, negative side and the middle)
    pick = [list(vt.BETAN).index(b) for b in (0, -25, -40, -60)]   # at -120 the clumps sit inside the soft core and spin too fast to follow lightly
    groups = []                                                       # clumps spin fast inside: finer steps, shorter run
    for b in pick:
        z0 = Z[np.linspace(0, Z.shape[0] - 1, 6).astype(int), b]
        dt, T = (5e-5, 4.0) if vt.BETAN[b] <= -60 else (2e-4, 12.0)
        groups.append((b, z0, run_deterministic(z0, s, T=T, dt=dt, every=int(0.01/dt))))
    drift_all, good_all = [], []
    for b, z0, tr in groups:
        E0, E1 = vt.energy(z0, s), vt.energy(tr[-1], s); d_ = np.abs(E1 - E0)/np.maximum(1, np.abs(E0))
        drift_all.append(d_); good_all.append(d_ < 0.01)
    drift = np.concatenate(drift_all); good = np.concatenate(good_all)
    res["energy_drift_max_kept"] = float(drift[good].max()); res["runs_dropped"] = int((~good).sum())
    res["det"] = []
    for q, (b, z0, tr) in enumerate(groups):
        cols = [c for c in range(6) if good_all[q][c]]
        Zd = tr[:, cols].reshape(-1, vt.N)
        _, same, _ = vt.order_measures(s, Zd[None])
        P0 = none_of_n(Zd, s); p, k, pred, act, err = fit_k_and_predict(P0)
        _, same_mc, _ = vt.order_measures(s, Z[:, b][None])
        res["det"].append(dict(betaN=float(vt.BETAN[b]), runs=len(cols), k_det=k, k_sampling=res["union"][b]["k"],
                               same_det=float(same.mean()), same_sampling=float(same_mc.mean()), max_err_n3_to_10=err,
                               actual=act.tolist(), law=pred.tolist()))
        print(f"deterministic beta*N {vt.BETAN[b]:6.0f}: k {k:+.3f} (sampling {res['union'][b]['k']:+.3f})  same-spin {same.mean():.3f} (sampling {same_mc.mean():.3f})  law err {err:.4f}")
    print("runs dropped", res["runs_dropped"], "energy drift of kept runs (max relative)", res["energy_drift_max_kept"], " wall absorbing err", res["wall_absorbing_err"])
    json.dump(res, open("mappings_results.json", "w"), indent=1)
