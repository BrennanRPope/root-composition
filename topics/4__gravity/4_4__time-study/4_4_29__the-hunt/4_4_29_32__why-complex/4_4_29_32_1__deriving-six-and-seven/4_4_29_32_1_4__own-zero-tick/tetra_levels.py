"""Round 27: the held modes of the two cells of the tetrahedral-octahedral packing, a regular tetrahedron and an
octahedron, each walled by mirror cells (round 24's shapes). Both sit on the grid with their full symmetry, so equal
levels are exact. Prints the lowest levels of each cell as rest rate over the lowest, with how many modes share each
level (a three means a triplet of equal masses)."""
import sys, pathlib
import numpy as np
sys.path.insert(0, str(pathlib.Path(__file__).parent))
from shapes import cells
from scipy.sparse import lil_matrix


def levels(shape, s, n=20):
    cs = cells(shape, s)
    idx = {c: a for a, c in enumerate(cs)}
    A = np.zeros((len(cs), len(cs)))
    for c, a in idx.items():
        A[a, a] = 6.0
        for d in ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)):
            b = idx.get((c[0] + d[0], c[1] + d[1], c[2] + d[2]))
            if b is not None:
                A[a, b] = -1.0
    lam = np.linalg.eigvalsh(A)[:n]
    w = np.arccos(1 - lam / 6) / (2 * np.pi)
    out = []
    for x in w:
        if out and abs(x - out[-1][0]) < 1e-9:
            out[-1][1] += 1
        else:
            out.append([x, 1])
    return len(cs), out


if __name__ == "__main__":
    for shape, s in (("tetrahedron", 16), ("octahedron", 16)):
        m, out = levels(shape, s)
        print(f"{shape}, size {s}, {m} open cells: level (rate / lowest) x how many")
        print("  " + "   ".join(f"{x / out[0][0]:.4f} x{k}" for x, k in out))
