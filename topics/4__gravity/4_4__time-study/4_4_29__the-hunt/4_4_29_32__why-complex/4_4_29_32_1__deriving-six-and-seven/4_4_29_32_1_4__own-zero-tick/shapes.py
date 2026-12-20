"""Round 24: enclosures of mirror cells in three directions (cube, regular tetrahedron, octahedron, sphere: the sphere
and the two kinds of hole that packed spheres leave). Each shape is a set of open cells; every cell outside it
is a mirror (held at zero). The tick is round 20's edge tick in three directions (strength 1/3 per link), so a standing
wave with graph-Laplacian eigenvalue lam rests at angle w per tick with 2 - 2 cos w = lam / 3. Prints, for each shape and
size, the lowest rest rate (turns per tick) and the ladder of rates divided by the lowest one."""
import numpy as np
from scipy.sparse import lil_matrix
from scipy.sparse.linalg import eigsh


def cells(shape, s):
    out = []
    rng = range(-s - 2, s + 3)
    for i in rng:
        for j in rng:
            for k in rng:
                if shape == "cube":
                    ok = 1 <= i <= s and 1 <= j <= s and 1 <= k <= s
                elif shape == "sphere":
                    ok = i * i + j * j + k * k <= (s / 2) ** 2
                elif shape == "tetrahedron":
                    # regular tetrahedron with corners s*(0,0,0), s*(1,1,0), s*(1,0,1), s*(0,1,1), cell centres strictly inside
                    x, y, z = i + 0.5, j + 0.5, k + 0.5
                    ok = (x + y - z > 0) and (x - y + z > 0) and (-x + y + z > 0) and (x + y + z < 2 * s)
                elif shape == "octahedron":
                    ok = abs(i) + abs(j) + abs(k) <= s / 2
                out.append((i, j, k)) if ok else None
    return out


def ladder(shape, s, n=8):
    cs = cells(shape, s)
    idx = {c: a for a, c in enumerate(cs)}
    m = len(cs)
    A = lil_matrix((m, m))
    for c, a in idx.items():
        A[a, a] = 6.0
        for d in ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)):
            b = idx.get((c[0] + d[0], c[1] + d[1], c[2] + d[2]))
            if b is not None:
                A[a, b] = -1.0
    if m <= 600:
        lam = np.sort(np.linalg.eigvalsh(A.toarray()))[:n]
    else:
        # ask for more than needed so a degenerate level is never cut in half, then keep the lowest n
        lam = np.sort(eigsh(A.tocsc(), k=n + 8, sigma=0, which="LM", return_eigenvectors=False,
                            v0=np.ones(m)))[:n]
    w = np.arccos(1 - lam / 6)
    return m, w / (2 * np.pi)


if __name__ == "__main__":
    print("shape        size  cells  lowest rate   size*lowest   ladder (rate / lowest)")
    for shape in ("cube", "tetrahedron", "octahedron", "sphere"):
        for s in (4, 8, 12, 16, 20):
            m, r = ladder(shape, s)
            print(f"{shape:12s} {s:4d} {m:6d}  {r[0]:.5f}      {s * r[0]:.4f}        " + " ".join(f"{x:.3f}" for x in r / r[0]))
