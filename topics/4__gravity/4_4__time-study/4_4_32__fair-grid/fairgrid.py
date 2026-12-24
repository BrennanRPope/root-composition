"""Helpers for page 4.4.32: whole-number grids that stay fair in every frame, and curvature from order and counts.

Light coordinates are u = T + X and v = T - X. Areas are du dv in the flat part (one unit cell = one event) and proper
area in the curved part. Only numpy is needed."""
import numpy as np

S5 = 5 ** 0.5
PHI, PSI = (1 + S5) / 2, (1 - S5) / 2
LNPHI = np.log(PHI)


# ---------------------------------------------------------------- flat, one space direction
def norm(a, b):
    """The whole-number size of the step a + b*phi: T^2 - X^2 = a^2 + ab - b^2."""
    return a * a + a * b - b * b


def count_golden(u0, v0, L, M):
    """Events (a + b*phi, a + b*psi) in the light-aligned region [u0, u0+L] x [v0, v0+M], exactly, by rows."""
    b = np.arange(np.ceil((u0 - v0 - M) / S5), np.floor((u0 + L - v0) / S5) + 1)
    lo = np.maximum(u0 - b * PHI, v0 - b * PSI)
    hi = np.minimum(u0 + L - b * PHI, v0 + M - b * PSI)
    return int(np.maximum(np.floor(hi) - np.ceil(lo) + 1, 0).sum())


def count_square(u0, v0, L, M):
    """Events (t, x) whole, seen as (t + x, t - x): u and v whole with the same parity."""
    def c(s, l, p):
        return max(np.floor((s + l - p) / 2) - np.ceil((s - p) / 2) + 1, 0)
    return int(c(u0, L, 0) * c(v0, M, 0) + c(u0, L, 1) * c(v0, M, 1))


def golden_patch(n, shift=(0.1234, 0.3217)):
    """About n golden-grid events in the unit square of light coordinates."""
    s = (n * S5) ** 0.5
    b = np.arange(-int(s / S5) - 2, int(s / S5) + 3)
    a = np.arange(-int(1.8 * s) - 2, int(1.8 * s) + 3)
    A, B = np.meshgrid(a, b)
    u, v = (A + B * PHI + shift[0]).ravel() / s, (A + B * PSI + shift[1]).ravel() / s
    m = (u >= 0) & (u < 1) & (v >= 0) & (v < 1)
    return u[m], v[m]


# ---------------------------------------------------------------- flat, more space directions
BALL = {1: 2.0, 2: np.pi, 3: 4 * np.pi / 3}


def boost(D, eta, n):
    L = np.eye(D)
    c, s = np.cosh(eta), np.sinh(eta)
    L[0, 0] = c
    L[0, 1:] = L[1:, 0] = s * n
    L[1:, 1:] += (c - 1) * np.outer(n, n)
    return L


def grid_basis(D, s):
    """Rows: the grid of whole (t, x...) with size s*t^2 - x^2 - ..., scaled to one event per unit volume."""
    return np.diag([s ** 0.5] + [1.0] * (D - 1)) / s ** (0.5 / D)


def reduce_basis(B):
    """Lenstra-Lenstra-Lovasz reduction of the rows of B: a basis of short steps for the same grid."""
    B = B.copy()
    n, k = len(B), 1

    def gs():
        Q, mu = B.copy(), np.eye(n)
        for i in range(n):
            for j in range(i):
                mu[i, j] = B[i] @ Q[j] / (Q[j] @ Q[j])
                Q[i] = Q[i] - mu[i, j] * Q[j]
        return Q, mu
    Q, mu = gs()
    while k < n:
        for j in range(k - 1, -1, -1):
            r = round(mu[k, j])
            if r:
                B[k] -= r * B[j]
                Q, mu = gs()
        if Q[k] @ Q[k] >= (0.75 - mu[k, k - 1] ** 2) * (Q[k - 1] @ Q[k - 1]):
            k += 1
        else:
            B[[k, k - 1]] = B[[k - 1, k]]
            Q, mu = gs()
            k = max(k - 1, 1)
    return B


def diamond_height(D, V):
    return (V * D / 2 / BALL[D - 1]) ** (1 / D)


def count_diamond(B, h, off):
    """Grid events off + m B in the causal diamond |t| + |x| <= h."""
    D = len(B)
    inv = np.linalg.inv(B)
    c, ext = -off @ inv, h * np.linalg.norm(inv, axis=0)
    ax = [np.arange(np.ceil(c[i] - ext[i]), np.floor(c[i] + ext[i]) + 1) for i in range(D)]
    m = np.stack(np.meshgrid(*ax, indexing="ij"), -1).reshape(-1, D)
    p = off + m @ B
    return int((np.abs(p[:, 0]) + np.linalg.norm(p[:, 1:], axis=1) <= h).sum())


# ---------------------------------------------------------------- curved, one space direction
def whole_events(N, Z):
    """All whole (x, y, z) with x^2 + y^2 - 3 z^2 = N and |z| <= Z: events on a curved 1+1 spacetime (de Sitter)."""
    out = []
    for z in range(-Z, Z + 1):
        M = N + 3 * z * z
        x = np.arange(0, int(M ** 0.5) + 2, dtype=np.int64)
        y2 = M - x * x
        x, y2 = x[y2 >= 0], y2[y2 >= 0]
        y = np.rint(np.sqrt(y2)).astype(np.int64)
        g = y * y == y2
        for X, Y in zip(x[g], y[g]):
            out += [(s, t, z) for s in {X, -X} for t in {Y, -Y}]
    return np.array(out, dtype=np.int64)


def light_coords(P, N):
    """Conformal time and angle on the curved spacetime; light rays are eta +- theta = constant."""
    t = np.arcsinh(np.sqrt(3 / N) * P[:, 2])
    return 2 * np.arctan(np.tanh(t / 2)), np.arctan2(P[:, 1], P[:, 0])


def related_pairs(U, W):
    """How many pairs are ordered (one before the other), from light coordinates, by counting inversions in blocks."""
    r = np.argsort(np.argsort(W[np.argsort(U)]))
    n, c = len(r), 0
    for s in range(0, n, 1500):
        a = r[s:s + 1500]
        c += int(np.triu(a[:, None] < a[None, :], 1).sum())
        rest = np.sort(r[s + 1500:])
        c += int((len(rest) - np.searchsorted(rest, a)).sum())
    return c


def ordered_share(U, W):
    """Share of ordered pairs among all pairs (1/2 when flat)."""
    n = len(U)
    return 2 * related_pairs(U, W) / n / (n - 1)


_x, _w = np.polynomial.legendre.leggauss(48)
_x, _w = (_x + 1) / 2, _w / 2


def share_theory(x):
    """Expected share of ordered pairs in a diamond with (curvature K) x (area V) = x, constant curvature."""
    if abs(x) < 1e-9:
        return 0.5
    K = np.sign(x)
    s = np.sqrt((1 - np.exp(-abs(x) * K / 2)) / K)
    U, W = np.meshgrid(_x * s, _x * s, indexing="ij")
    inv = (s - U) * (s - W) / ((1 - K * U * s) * (1 - K * s * W))
    F = -(2 / K) * np.log(1 - K * inv)
    return 2 * (np.outer(_w, _w) * s * s * 2 / (1 - K * U * W) ** 2 * F).sum() / x ** 2


_xs = np.linspace(-6, 6, 241)
_gs = np.array([share_theory(x) for x in _xs])


def curvature_from_share(n, f):
    """K times the area of one event, from the count n and the share f of ordered pairs."""
    return np.interp(f, _gs, _xs) / n


def curvature_from_four(F, P, R, L):
    """K times the area of one event, from the counts of the four pieces two light rays cut a diamond into:
    (1 - e^(-kF/2)) (1 - e^(-kP/2)) = (e^(kR/2) - 1) (e^(kL/2) - 1); flat is F*P = R*L."""
    def h(k):
        if k == 0:
            return (F * P - R * L) / 4
        return (np.expm1(-k * F / 2) * np.expm1(-k * P / 2) - np.expm1(k * R / 2) * np.expm1(k * L / 2)) / k ** 2
    n = F + P + R + L
    lo, hi = -20 / n, 20 / n
    a = h(lo)
    if a * h(hi) > 0:
        return np.nan
    for _ in range(70):
        m = (lo + hi) / 2
        lo, hi = (m, hi) if h(m) * a > 0 else (lo, m)
    return (lo + hi) / 2


# A curved spacetime whose curvature changes from place to place: ds^2 = -4 Om du dv on [-1, 1]^2
A_BUMP, S_BUMP = 1.5, 0.35


def om(u, v):
    return 1 + A_BUMP * np.exp(-(u * u + v * v) / 2 / S_BUMP ** 2)


def bump_curvature(u, v):
    """K = (1/2) d_u d_v ln(Om) / Om, worked out by hand."""
    g = A_BUMP * np.exp(-(u * u + v * v) / 2 / S_BUMP ** 2)
    O, s2 = 1 + g, S_BUMP ** 2
    return 0.5 * (g * u * v / s2 ** 2 / O - (g * u / s2) * (g * v / s2) / O ** 2) / O


def bump_events(n):
    """About n golden-grid events slid along v until their density is Om. Returns u, v and events per unit area."""
    from math import erf
    e = np.vectorize(erf)
    r2 = S_BUMP * 2 ** 0.5

    def area(u, v):
        return (v + 1) + A_BUMP * np.exp(-(u / r2) ** 2) * S_BUMP * np.sqrt(np.pi / 2) * (e(v / r2) + e(1 / r2))
    a, b = golden_patch(n)
    top = float(area(np.array(0.0), np.array(1.0)))
    U, W = 2 * a - 1, b * top
    m = W < area(U, np.ones_like(U))
    U, W = U[m], W[m]
    lo, hi = -np.ones_like(W), np.ones_like(W)
    for _ in range(26):
        mid = (lo + hi) / 2
        low = area(U, mid) < W
        lo, hi = np.where(low, mid, lo), np.where(low, hi, mid)
    return U, (lo + hi) / 2, n / (2 * top) / 2
