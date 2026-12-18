"""fluid_lens: look at a setting through the law a o_k b = a + b + k*ab as a fluid, do ordinary math there,
and translate the answer back.  First version (Nov 29, 2026), numpy only.

Plain names: the scaling dial k (affine name: trace dial), the wall -1/k, the lift 1 + k*a.

Layer 1, things that compose by the law (redshifts, Doppler or growth factors):
    into(a, k)            -> phi = ln(1 + k a)/k   (the law's own coordinate; composition becomes a plain sum)
    out_of(phi, k)        -> a   = (e^{k phi} - 1)/k
    compose(steps, k)     -> the law applied along a path, done as a sum in the lens
    average(paths, k)     -> mean of the composed result over a random setting, from two numbers
                             (mean and spread of the summed phi), not 2^N - 1 cross terms
Layer 2, fields (the Cole-Hopf move, known: Hopf 1950, Cole 1951):
    FieldLens(viscosity, nonlinearity)  sets the dial k* = -nonlinearity/(2*viscosity)
    .swirl_share(u)       -> share of the flow's energy that is swirl; the lens is exact only when this is 0
    .into(u)              -> theta = exp(k* psi), u = grad psi (swirl-free part)
    .run(theta, t, F)     -> ordinary linear math on theta (heat flow, plus potential forcing F as a growth rate)
    .out_of(theta)        -> u = grad(ln theta)/k*
Layer 3, swirl: into_vortices, crowd_phase, circulation, run_vortices, crowd_velocity (see below).
Layer 4, churning dial: churn, effective_dial, local_walls, settling (see below).
"""
import numpy as np

# ---------------- Layer 1 ----------------
def into(a, k):
    a = np.asarray(a, float)
    if k == 0: return a
    lift = 1 + k*a
    if np.any(lift <= 0): raise ValueError("an element sits at or past the wall -1/k; the lens can't see it")
    return np.log(lift)/k

def out_of(phi, k):
    phi = np.asarray(phi, float)
    return phi if k == 0 else np.expm1(k*phi)/k

def compose(steps, k, axis=-1):
    """a1 o a2 o ... along `axis`, done as a sum in the lens."""
    return out_of(np.sum(into(steps, k), axis=axis), k)

def average(paths, k):
    """Mean of the composed result over many random paths (rows), from the mean and spread of the summed phi.
    Exact when the summed phi is Gaussian (cumulant expansion, Kubo 1962); otherwise the leading terms."""
    S = np.sum(into(paths, k), axis=-1)
    m, v = S.mean(), S.var()
    return float(np.expm1(k*m + k*k*v/2)/k) if k else float(m)

# ---------------- Layer 2 ----------------
class FieldLens:
    """Periodic box, spectral derivatives. 1D: u is an array. 2D: u is (ux, uy)."""
    def __init__(self, viscosity, nonlinearity=1.0, length=2*np.pi):
        self.nu, self.lam, self.L = viscosity, nonlinearity, length
        self.k = -nonlinearity/(2*viscosity)          # the dial setting that makes the fluid linear
    def _wavenumbers(self, shape):
        return [np.fft.fftfreq(n, self.L/(2*np.pi*n)) for n in shape]
    def swirl_share(self, u):
        if np.ndim(u) == 1: return 0.0                # 1D flows carry no swirl
        ux, uy = u; kx, ky = np.meshgrid(*self._wavenumbers(ux.shape[::-1]), indexing="xy")
        ax, ay = np.fft.fft2(ux), np.fft.fft2(uy); K2 = kx**2 + ky**2; K2[0, 0] = 1
        dot = (kx*ax + ky*ay)/K2                       # Helmholtz split: grad part = k (k.a)/|k|^2
        gx, gy = kx*dot, ky*dot
        sw = np.abs(ax - gx)**2 + np.abs(ay - gy)**2; tot = np.abs(ax)**2 + np.abs(ay)**2
        sw[0, 0] = tot[0, 0] = 0
        return float(sw.sum()/tot.sum())
    def into(self, u, tol=1e-8):
        share = self.swirl_share(u)
        if share > tol:
            raise ValueError(f"{share:.1%} of this flow is swirl; one real lift can't carry it (use the vortex layer)")
        if np.ndim(u) == 1:
            kx = self._wavenumbers(u.shape)[0]; uh = np.fft.fft(u); kx0 = kx.copy(); kx0[0] = 1
            psi = np.real(np.fft.ifft(np.where(kx == 0, 0, uh/(1j*kx0))))
        else:
            ux, uy = u; kx, ky = np.meshgrid(*self._wavenumbers(ux.shape[::-1]), indexing="xy")
            K2 = kx**2 + ky**2; K2[0, 0] = 1
            ph = -1j*(kx*np.fft.fft2(ux) + ky*np.fft.fft2(uy))/K2; ph[0, 0] = 0
            psi = np.real(np.fft.ifft2(ph))
        return np.exp(self.k*(psi - psi.max()))        # shift keeps numbers finite; it cancels on the way back
    def run(self, theta, t, F=None, steps=1):
        """Ordinary linear math in the lens: heat flow for time t, with potential forcing F as a growth rate."""
        ks = self._wavenumbers(theta.shape[::-1] if theta.ndim == 2 else theta.shape)
        K2 = sum(g**2 for g in np.meshgrid(*ks, indexing="xy")) if theta.ndim == 2 else ks[0]**2
        fft, ifft = (np.fft.fft2, np.fft.ifft2) if theta.ndim == 2 else (np.fft.fft, np.fft.ifft)
        h = np.exp(-self.nu*K2*t/steps/2); dt = t/steps
        for _ in range(steps):
            theta = np.real(ifft(h*fft(theta)))
            if F is not None: theta = theta*np.exp(self.k*F*dt)
            theta = np.real(ifft(h*fft(theta)))
            theta /= theta.max()
        return theta
    def out_of(self, theta):
        lt = np.log(theta)
        if theta.ndim == 1:
            kx = self._wavenumbers(theta.shape)[0]
            return np.real(np.fft.ifft(1j*kx*np.fft.fft(lt)))/self.k
        kx, ky = np.meshgrid(*self._wavenumbers(theta.shape[::-1]), indexing="xy"); h = np.fft.fft2(lt)
        return np.real(np.fft.ifft2(1j*kx*h))/self.k, np.real(np.fft.ifft2(1j*ky*h))/self.k

# ---------------- Layer 3: swirl as a crowd of 2pi vortices (the dial turned to i) ----------------
# into:   swirl field -> crowd of point vortices, each carrying exactly 2pi, placed so their density follows the
#         vorticity (Feynman's rule: vortex density = vorticity / 2pi).  Between them the lift is a pure phase,
#         theta = exp(i * sum_j s_j arg(z - z_j)), smooth everywhere except at the vortices.
# run:    move the vortices with the flow they make (Kirchhoff/Helmholtz point-vortex motion).
# out_of: the crowd's velocity, blurred over about one vortex spacing (a vortex blob, Chorin 1973).
QUANTUM = 2*np.pi

def _r2_sequence(n, seed=0.5):
    g = 1.32471795724474602596; a = np.array([1/g, 1/g**2])
    return (seed + np.outer(np.arange(1, n + 1), a)) % 1.0

def into_vortices(omega, x, y, scale=1.0, placement="even", rng=None):
    """omega on the grid (len(y), len(x)).  Each vortex carries QUANTUM*scale (scale sets how many vortices).
    placement 'even' uses a low-discrepancy sequence, 'random' plain sampling.  Returns (positions z, signs)."""
    dx, dy = x[1] - x[0], y[1] - y[0]; out_z, out_s = [], []
    for sign in (1, -1):
        w = np.clip(sign*omega, 0, None)*dx*dy
        n = int(round(w.sum()/(QUANTUM*scale)))
        if n == 0: continue
        px = w.sum(0); cx = np.cumsum(px)/px.sum()
        u = _r2_sequence(n) if placement == "even" else (rng or np.random.default_rng(0)).random((n, 2))
        ix = np.searchsorted(cx, u[:, 0]); ix = np.clip(ix, 0, len(x) - 1)
        xs = x[ix] + (u[:, 0] - (cx[ix] - px[ix]/px.sum()))/(px[ix]/px.sum())*dx - dx/2
        zs = []
        for j, i in enumerate(ix):
            col = w[:, i]; cy = np.cumsum(col)/col.sum(); k = min(np.searchsorted(cy, u[j, 1]), len(y) - 1)
            frac = (u[j, 1] - (cy[k] - col[k]/col.sum()))/(col[k]/col.sum())
            zs.append(xs[j] + 1j*(y[k] + frac*dy - dy/2))
        out_z += zs; out_s += [sign]*n
    return np.array(out_z), np.array(out_s, float)

def spacing(z, area):
    return np.sqrt(area/max(len(z), 1))

def crowd_velocity(z, s, pts, blur, scale=1.0, period=None):
    """Velocity (u + i v) at points pts made by the crowd, each vortex a blob of core `blur`.
    period=L makes the crowd repeat along x (shear layers), using the regularised periodic kernel (Krasny 1986)."""
    G = QUANTUM*scale; d = pts[:, None] - z[None, :]
    if period is None:
        r2 = np.abs(d)**2 + 1e-300
        f = (1 - np.exp(-r2/blur**2))/r2
        w = (G/(2*np.pi))*s[None, :]*f*(1j*d)          # i*d is the counter-clockwise direction
        return w.sum(1)
    L = period; a, b = 2*np.pi*d.real/L, 2*np.pi*d.imag/L
    den = np.cosh(b) - np.cos(a) + (2*np.pi*blur/L)**2/2
    u = -(G/(2*L))*s[None, :]*np.sinh(b)/den; v = (G/(2*L))*s[None, :]*np.sin(a)/den
    return (u + 1j*v).sum(1)

def crowd_phase(z, s, pts):
    """The lift at the imaginary dial: a pure phase sum_j s_j arg(pts - z_j). Its slope is the crowd's raw velocity."""
    return np.sum(s[None, :]*np.angle(pts[:, None] - z[None, :]), 1)

def circulation(z, s, center, radius, n=720, scale=1.0):
    """Circulation of the raw crowd around a circle: always QUANTUM*scale times (count inside, with sign)."""
    t = np.linspace(0, 2*np.pi, n, endpoint=False); pts = center + radius*np.exp(1j*t)
    ang = np.angle(pts[:, None] - z[None, :]); dang = np.diff(np.vstack([ang, ang[:1]]), axis=0)
    return float(scale*np.sum(s[None, :]*((dang + np.pi) % (2*np.pi) - np.pi)))  # each vortex's winding, then sum

def run_vortices(z, s, t, steps, blur, scale=1.0):
    """Move the crowd with its own blurred velocity (RK4)."""
    h = t/steps; vel = lambda q: crowd_velocity(q, s, q, blur, scale)  # dz/dt = u + i v
    for _ in range(steps):
        k1 = vel(z); k2 = vel(z + h/2*k1); k3 = vel(z + h/2*k2); k4 = vel(z + h*k3)
        z = z + h*(k1 + 2*k2 + 2*k3 + k4)/6
    return z

# ---------------- Layer 4: a churning dial (the setting's foam) ----------------
# The scaling dial as a field k(x).  In the sonic reading k = -1/(local sound speed), and sound going upstream
# against a flow v crosses a stretch dx in time -k dx / (1 + k v): the lift 1 + k v sets how slow it is, and the
# wall is where the flow reaches -1/k.  The lens's question: seen from far away, does a churning dial act like one
# smooth dial, which one, and from what distance on?
def churn(n, dx, mean_k=-1.0, strength=0.3, corr_len=1.0, slope=None, rng=None):
    """A churning dial along a line: k = mean_k * exp(strength * g), g a unit Gaussian field.
    slope=None: correlated over corr_len (short range).  slope=b: power spectrum ~ |q|^-b down to the box size
    (structure at every scale, like foam)."""
    rng = rng or np.random.default_rng(0); q = np.fft.rfftfreq(n, dx)*2*np.pi
    if slope is None: spec = 1/(1 + (q*corr_len)**2)
    else: spec = np.where(q > 0, np.maximum(q, 2*np.pi/(n*dx))**(-slope), 0)*(q < np.pi/corr_len)
    g = np.fft.irfft(np.sqrt(spec)*(rng.standard_normal(len(q)) + 1j*rng.standard_normal(len(q))), n)
    g = (g - g.mean())/g.std()
    return mean_k*np.exp(strength*g)

def local_walls(k, v):
    """Share of the line where the flow has reached the wall (1 + k v <= 0): pockets sound can't leave upstream."""
    return float(np.mean(1 + k*v <= 0))

def effective_dial(k, v=0.0):
    """The one smooth dial that gives the same upstream travel time: set by the average of 1/(1 + k v),
    not by the average of k.  Returns None if the churn has opened local walls."""
    if local_walls(k, v) > 0: return None
    if v == 0: return float(np.mean(k))
    H = np.mean(k/(1 + k*v))                  # travel time per length is -H
    return float(H/(1 - H*v))                 # solve k_eff/(1 + k_eff v) = H

def settling(k, v, dx, lengths):
    """Spread (relative) of the effective dial measured over patches of each length; smooth space = spread -> 0."""
    ref = effective_dial(k, v); out = []
    if ref is None: raise ValueError("the churn has opened local walls at this flow; there is no smooth dial to settle to")
    for L in lengths:
        m = int(round(L/dx)); nb = len(k)//m
        vals = [effective_dial(k[i*m:(i + 1)*m], v) for i in range(nb)]
        vals = np.array([x for x in vals if x is not None])
        out.append(float(np.std(vals)/abs(ref)) if len(vals) > 1 else np.nan)
    return np.array(out)
