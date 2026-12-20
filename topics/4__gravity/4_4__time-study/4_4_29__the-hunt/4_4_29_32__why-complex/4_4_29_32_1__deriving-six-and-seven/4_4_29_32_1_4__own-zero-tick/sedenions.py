"""Round 36: the sedenion level. One more doubling of the octonions (the repo's 0.4.4.2) gives the sedenions, read as a
possible deeper level. This script counts their small symmetries (derivations) exactly, finds the whole symmetries
that commute with the octonions' own (a three-fold turn and mirrors of each plane (e_i, e_i e8)), and asks what they
allow: how many independent generation copies, and how many masses on colour's triplets."""
import itertools, math
import numpy as np
import sys, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).parent))
from octonions import mul, flat, build, derivation_rows, nullspace

N = 16
P = 1000003
E = [build([int(i == k) for i in range(N)]) for k in range(N)]
C = np.array([[flat(mul(E[i], E[j])) for j in range(N)] for i in range(N)])


def rank_mod_p(A):
    A = A.copy() % P; r = 0
    for c in range(A.shape[1]):
        piv = next((i for i in range(r, A.shape[0]) if A[i, c]), None)
        if piv is None:
            continue
        A[[r, piv]] = A[[piv, r]]
        A[r] = (A[r] * pow(int(A[r, c]), P - 2, P)) % P
        for i in np.nonzero(A[:, c])[0]:
            if i != r:
                A[i] = (A[i] - A[i, c] * A[r]) % P
        r += 1
    return r


def derivation_nullity_mod_p():
    rows = []
    for i, j, out in itertools.product(range(N), repeat=3):
        row = np.zeros(N * N, dtype=np.int64)
        for m in range(N):
            row[out * N + m] += C[i][j][m]
        for a in range(N):
            row[a * N + i] -= C[a][j][out]
            row[a * N + j] -= C[i][a][out]
        rows.append(row % P)
    return N * N - rank_mod_p(np.array(rows, dtype=np.int64))


def plane_map(p, q, r, s, b):
    """1 fixed, e8 -> b e8, and on each plane (e_i, e_(i+8)): e_i -> p e_i + q e_(i+8), e_(i+8) -> r e_i + s e_(i+8)."""
    A = np.zeros((N, N)); A[0, 0] = 1; A[8, 8] = b
    for i in range(1, 8):
        A[i, i] = p; A[i + 8, i] = q; A[i, i + 8] = r; A[i + 8, i + 8] = s
    return A


def keeps_product(A):
    Cf = C.astype(float)
    return all(np.abs(A @ Cf[i, j] - np.einsum("a,b,abm->m", A[:, i], A[:, j], Cf)).max() < 1e-9
               for i in range(N) for j in range(N))


def commutant(mats, idx, sym=False):
    n = len(idx); rows = []
    for D in mats:
        D = D[np.ix_(idx, idx)]
        for r_, c_ in itertools.product(range(n), repeat=2):
            row = np.zeros(n * n)
            for k in range(n):
                row[r_ * n + k] += D[k][c_]; row[k * n + c_] -= D[r_][k]
            rows.append(row)
    if sym:
        for r_ in range(n):
            for c_ in range(r_ + 1, n):
                row = np.zeros(n * n); row[r_ * n + c_] = 1; row[c_ * n + r_] = -1; rows.append(row)
    sv = np.linalg.svd(np.array(rows), compute_uv=False)
    return n * n - int((sv > 1e-9).sum())


if __name__ == "__main__":
    # Lower bound 14: each octonion symmetry D acts as (D, D) on (a, b). Upper bound: nullity mod a prime.
    print("sedenion small symmetries: at most", derivation_nullity_mod_p(), "(mod-p nullity), at least 14 (the octonions')")
    h = math.sqrt(3) / 2
    vals = [0, 1, -1, 0.5, -0.5, h, -h]
    found = [(p, q, r, s, b) for p, q, r, s in itertools.product(vals, repeat=4) for b in (1, -1)
             if abs(p * s - q * r) > 1e-9 and keeps_product(plane_map(p, q, r, s, b))]
    print("whole symmetries turning each plane (e_i, e_i e8):", len(found))
    for f in found:
        print("  p, q, r, s =", tuple(round(x, 4) for x in f[:4]), "e8 ->", f[4], "e8")
    psi = plane_map(-0.5, h, -h, -0.5, 1); tau = plane_map(1, 0, 0, -1, -1)
    v = np.array([1.0, 0.0]); R = np.array([[-0.5, -h], [h, -0.5]])
    print("the three-fold turn's three copies of a direction span:",
          np.linalg.matrix_rank(np.array([v, R @ v, R @ R @ v])), "directions, not 3")
    colour = []
    for w in nullspace(derivation_rows((7,)), 64):
        D = np.array([[float(w[a * 8 + b]) for b in range(8)] for a in range(8)])
        B = np.zeros((N, N)); B[:8, :8] = D; B[8:, 8:] = D; colour.append(B)
    idx = [1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14]   # colour's triplet and its partners
    print("maps on the triplets and partners kept by colour:", commutant(colour, idx), "; mass maps:",
          commutant(colour, idx, True))
    print("  also kept by the three-fold turn:", commutant(colour + [psi], idx), "; mass maps:",
          commutant(colour + [psi], idx, True))
    print("  also kept by the turn and the mirrors:", commutant(colour + [psi, tau], idx), "; mass maps:",
          commutant(colour + [psi, tau], idx, True), "(one mass for every copy)")
