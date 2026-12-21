"""Round 70: Coulomb's law from the centre's turn. Run as fixed in the README before computing. A charge q sits in one
cell; the neighbour pull of axiom 3 moves each cell's value toward its neighbours' average; the steady state solves
the grid's neighbour-average (Laplace) equation with the source, value zero at the grid's edge. Measured: the flux
through cube shells (Gauss), the shell-averaged field, the field's log-slope along an axis, in 3 and 2 dimensions."""
import numpy as np
from scipy.sparse.linalg import cg, LinearOperator


def solve(N, D, q=1.0):
    shape = (N,) * D
    def lap(v):
        u = v.reshape(shape); out = 2 * D * u.copy()
        for ax in range(D):
            for s in (1, -1):
                r = np.roll(u, s, axis=ax)
                idx = [slice(None)] * D; idx[ax] = 0 if s == 1 else -1
                r[tuple(idx)] = 0.0
                out -= r
        return out.ravel()
    A = LinearOperator((N ** D, N ** D), matvec=lap)
    b = np.zeros(shape); b[(N // 2,) * D] = q
    x, info = cg(A, b.ravel(), rtol=1e-12, maxiter=20000)
    return x.reshape(shape), info


def shell_flux(phi, c, r):
    """outward flux through the faces of the cube of half-width r around c (3D): sum of value drops across them"""
    lo, hi = c - r, c + r
    box = phi[lo:hi + 1, lo:hi + 1, lo:hi + 1]
    f = 0.0
    f += (phi[hi, lo:hi + 1, lo:hi + 1] - phi[hi + 1, lo:hi + 1, lo:hi + 1]).sum()
    f += (phi[lo, lo:hi + 1, lo:hi + 1] - phi[lo - 1, lo:hi + 1, lo:hi + 1]).sum()
    f += (phi[lo:hi + 1, hi, lo:hi + 1] - phi[lo:hi + 1, hi + 1, lo:hi + 1]).sum()
    f += (phi[lo:hi + 1, lo, lo:hi + 1] - phi[lo:hi + 1, lo - 1, lo:hi + 1]).sum()
    f += (phi[lo:hi + 1, lo:hi + 1, hi] - phi[lo:hi + 1, lo:hi + 1, hi + 1]).sum()
    f += (phi[lo:hi + 1, lo:hi + 1, lo] - phi[lo:hi + 1, lo:hi + 1, lo - 1]).sum()
    return f


N = 81; c = N // 2
phi, info = solve(N, 3)
print("== K2: Gauss on the grid (3D, %d cells a side, solver status %d) ==" % (N, info))
for r in (1, 2, 4, 8, 15, 30):
    f = shell_flux(phi, c, r)
    faces = 6 * (2 * r + 1) ** 2
    print("  shell half-width %2d: flux %.10f; faces %5d; average field %.6e = 1/(6(2r+1)^2) = %.6e"
          % (r, f, faces, f / faces, 1 / faces))
print("  every shell carries the whole charge: the discrete fundamental theorem of calculus along each grid line")

print("\n== K3: the field along an axis ==")
E = [phi[c + r, c, c] - phi[c + r + 1, c, c] for r in range(0, 25)]
ok = True
for r in range(6, 16):
    s = np.log(E[r + 1] / E[r]) / np.log((r + 1.5) / (r + 0.5))
    ok &= -2.05 <= s <= -1.95
    print("  r = %2d to %2d: log-slope %.3f" % (r, r + 1, s))
print("  K3(b) %s" % ("passes" if ok else "fails"))

print("\n== K4: the same on a 2D grid ==")
p2, info2 = solve(401, 2)
c2 = 200
E2 = [p2[c2 + r, c2] - p2[c2 + r + 1, c2] for r in range(0, 30)]
for r in (6, 10, 15):
    s = np.log(E2[r + 1] / E2[r]) / np.log((r + 1.5) / (r + 0.5))
    print("  r = %2d: log-slope %.3f (power D - 1 = 1)" % (r, s))
