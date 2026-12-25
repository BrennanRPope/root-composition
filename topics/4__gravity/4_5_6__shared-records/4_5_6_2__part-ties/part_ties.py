"""Helpers for page 4.5.6.2: a row of cells whose meetings pass on what they hold, with a turn theta, and its lowest state.

Two neighbouring cells meet by [[sin t, cos t], [cos t, -sin t]]: at t = 0 they swap, at a quarter turn they bounce. Layers
alternate, so light covers one cell a layer. The row holds free fermions, so C[x, y] (the chance of finding cell x filled, and the
links between cells) fixes every tie. Two layers make a step; k is the wave number per pair of cells.
"""
import numpy as np
import mpmath as mp


def bloch(k, t, m=np):
    """The step W(k) on (even, odd) cells and its turn E > 0 (per step): W has eigenvalues e^(-iE) and e^(iE)."""
    s, c, z = m.sin(t), m.cos(t), m.exp(1j * k)
    W = ((c * c / z - s * s, -2 * s * c * (1 / z + 1) / 2), (s * c * (1 + z), c * c * z - s * s))
    return W, m.arccos(c * c * m.cos(k) - s * s) if m is np else m.acos(c * c * m.cos(k) - s * s)


def sea(k, t, m=np):
    """The projector on the filled modes: those with W = e^(iE), whose turn per step is -E."""
    W, E = bloch(k, t, m); u = m.exp(1j * E); d = u - 1 / u
    return ((W[0][0] - 1 / u) / d, W[0][1] / d), (W[1][0] / d, (W[1][1] - 1 / u) / d), E


def momenta(n):
    """n wave numbers, antiperiodic so that none sits on a gapless point."""
    return 2 * np.pi * (np.arange(n) + 0.5) / n - np.pi


def filled(L, t, n=4000):
    """C on L cells of the empty row (n pairs of cells around the ring)."""
    k = momenta(n); a, b, _ = sea(k, t); P = np.array([a, b]); q = np.arange(-(L // 2) + 1, L // 2)
    F = np.einsum('abk,kq->abq', P, np.exp(1j * np.outer(k, q))) / n
    j = np.arange(L // 2); C = np.zeros((L, L), complex)
    for x in (0, 1):
        for y in (0, 1): C[x::2, y::2] = F[x, y][j[:, None] - j[None, :] + L // 2 - 1]
    return C


def filled_exact(L, t, n=1000):
    """The same to many digits (needed where a mode is empty to one part in e^40)."""
    h, F = L // 2, {}
    ks = [2 * mp.pi * (i + mp.mpf(1) / 2) / n - mp.pi for i in range(n)]
    Ps = [sea(k, t, mp) for k in ks]; z = [mp.expj(k) for k in ks]; w = [mp.mpc(1)] * n
    for q in range(h):
        for x in (0, 1):
            for y in (0, 1): F[x, y, q] = mp.fsum(P[x][y] * u for P, u in zip(Ps, w)) / n
        w = [u * v for u, v in zip(w, z)]
    C = mp.matrix(L, L)
    for x in range(L):
        for y in range(L):
            q = x // 2 - y // 2
            C[x, y] = F[x % 2, y % 2, q] if q >= 0 else mp.conj(F[y % 2, x % 2, -q])
    return C


def tie(C):
    """Entropy of the cells C covers, in natural units (a cell filled half the time counts ln 2)."""
    v = np.clip(np.linalg.eigvalsh(C), 1e-300, 1 - 1e-16)
    return float(-(v * np.log(v) + (1 - v) * np.log1p(-v)).sum())


def slope_matrix(C):
    """K = ln((1 - C)/C): a small change dC changes the tie by tr(K dC)."""
    v, U = mp.eighe(C); K = mp.matrix(C.rows, C.rows)
    g = [mp.log((1 - a) / a) for a in v]
    U = np.array(U.tolist(), dtype=object); g = np.array(g, dtype=object)
    return ((U * g) @ np.array([[mp.conj(a) for a in r] for r in U]).T).astype(complex)


def packet(L, t, p, w, x0, way, n=4000):
    """An extra packet on L cells: momentum p per cell, width w, centre x0 (cells from the left end), way 'R', 'L' or 'both'.
    Returns its amplitudes, and its energy density times nothing (per layer) on each cell."""
    k = momenta(n); a, b, E = sea(k, t); P = np.array([a, b]); out = np.zeros((2, n), complex)
    for d, c in ((1, 0), (-1, 1)):
        if way in ('both', 'R' if d > 0 else 'L'):
            out[c] += np.exp(-((k / 2 - d * p) * w) ** 2 - 1j * k * (x0 - c) / 2)
    out -= np.einsum('abk,bk->ak', P, out); out /= np.sqrt((abs(out) ** 2).sum())
    j = np.exp(1j * np.outer(np.arange(L // 2), k)) / 1
    def put(v):
        r = np.zeros(L, complex); r[0::2], r[1::2] = j @ v[0], j @ v[1]; return r
    f = 1 / np.sqrt(n)
    A, H = put(out) * f, put(out * E / 2) * f
    return A, (A.conj() * H).real, float((abs(out) ** 2 * E / 2).sum())


def predicted(density, L):
    """2 pi times the energy, weighted by (R^2 - x^2) / 2R across the stretch."""
    R = L / 2; x = np.arange(L) + 0.5 - R
    return float(2 * np.pi * (density * (R * R - x * x) / (2 * R)).sum())


def layer(C, angles, start):
    """Let cells start, start + 1 meet with angles[0], the next pair with angles[1], and so on (around the ring)."""
    n = len(C); C = C.copy(); i = (start + 2 * np.arange(len(angles))) % n; j = (i + 1) % n
    s, c = np.sin(angles), np.cos(angles)
    a, b = C[i].copy(), C[j].copy(); C[i], C[j] = s[:, None] * a + c[:, None] * b, c[:, None] * a - s[:, None] * b
    a, b = C[:, i].copy(), C[:, j].copy(); C[:, i], C[:, j] = s * a + c * b, c * a - s * b
    return C
