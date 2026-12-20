"""Round 26: which tile does a packing of shared-wall enclosures pick? Neighbouring enclosures share their mirror walls,
so a wall moves to where the total rest rate is least; with a fixed number of enclosures in a fixed space, that is the
tile shape whose lowest rest rate is least at a given size (cell count). This prints, for tiles that fill the plane and
space (and the disc and ball for reference, which don't), the lowest rest rate times area^(1/2) (flat) or volume^(1/3)
(three directions), and the same over that of a disc or ball with the same number of cells: 1 is as light as a round
enclosure can be, and every tile is above it. Round 20's edge tick: strength 1/2 per
link on the plane, 1/3 in three directions."""
import itertools
import numpy as np
from scipy.sparse import lil_matrix
from scipy.sparse.linalg import eigsh

OFF2 = np.array([0.371, 0.213])
OFF3 = np.array([0.371, 0.213, 0.117])


def lowest_rate(pts, dim):
    idx = {p: a for a, p in enumerate(pts)}
    m = len(pts)
    A = lil_matrix((m, m))
    steps = [tuple(int(i == j) * s for j in range(dim)) for i in range(dim) for s in (1, -1)]
    for p, a in idx.items():
        A[a, a] = 2.0 * dim
        for d in steps:
            b = idx.get(tuple(p[j] + d[j] for j in range(dim)))
            if b is not None:
                A[a, b] = -1.0
    lam = eigsh(A.tocsc(), k=3, sigma=0, which="LM", return_eigenvectors=False, v0=np.ones(m)).min()
    w = np.arccos(1 - lam / (2 * dim))
    return m, w / (2 * np.pi)


def voronoi(vectors, dim, h):
    """Open cells nearer the origin than any lattice point h * v."""
    V = np.array(vectors, float) * h
    R = int(np.ceil(np.abs(V).max())) + 2
    off = OFF2 if dim == 2 else OFF3
    pts = []
    for p in itertools.product(range(-R, R + 1), repeat=dim):
        x = np.array(p) + off
        if np.all(V @ x <= 0.5 * (V * V).sum(axis=1)):
            pts.append(p)
    return pts


def region(test, dim, R):
    off = OFF2 if dim == 2 else OFF3
    return [p for p in itertools.product(range(-R, R + 1), repeat=dim) if test(np.array(p) + off)]


def flat(h):
    s3 = np.sqrt(3)
    square = voronoi([(1, 0), (-1, 0), (0, 1), (0, -1)], 2, h)
    hexagon = voronoi([(np.cos(a), np.sin(a)) for a in np.arange(6) * np.pi / 3], 2, h)
    area = len(hexagon)
    side = np.sqrt(4 * area / s3)  # equilateral triangle of the same area
    tri = region(lambda x: x[1] >= -side * s3 / 6 and s3 * x[0] - x[1] <= side * s3 / 3 and
                 -s3 * x[0] - x[1] <= side * s3 / 3, 2, int(side) + 2)
    r = np.sqrt(area / np.pi)
    disc = region(lambda x: x @ x <= r * r, 2, int(r) + 2)
    return {"square": square, "hexagon (honeycomb)": hexagon, "triangle": tri, "disc (does not tile)": disc}


def solid(h):
    sc = voronoi([v for v in itertools.product((-1, 0, 1), repeat=3) if sum(map(abs, v)) == 1], 3, 2 * h)
    fcc = voronoi([v for v in itertools.product((-1, 0, 1), repeat=3) if sum(map(abs, v)) == 2], 3, h)
    bcc = voronoi([v for v in itertools.product((-1, 1), repeat=3)] +
                  [tuple(2 * x for x in v) for v in itertools.product((-1, 0, 1), repeat=3) if sum(map(abs, v)) == 1], 3, h)
    vol = len(bcc)
    r = (3 * vol / (4 * np.pi)) ** (1 / 3)
    ball = region(lambda x: x @ x <= r * r, 3, int(r) + 2)
    return {"cube (simple cubic)": sc, "rhombic dodecahedron (face-centred cubic)": fcc,
            "truncated octahedron (body-centred cubic)": bcc, "ball (does not tile)": ball}


def round_ref(m, dim):
    if dim == 2:
        r = np.sqrt(m / np.pi)
        return region(lambda x: x @ x <= r * r, 2, int(r) + 2)
    r = (3 * m / (4 * np.pi)) ** (1 / 3)
    return region(lambda x: x @ x <= r * r, 3, int(r) + 2)


if __name__ == "__main__":
    print("plane: tile, open cells, lowest rate x area^(1/2), over a disc of the same area")
    for h in (40, 60):
        for name, pts in flat(h).items():
            if "disc" in name:
                continue
            m, r = lowest_rate(pts, 2)
            mr, rr = lowest_rate(round_ref(m, 2), 2)
            print(f"  h={h:3d}  {name:28s} {m:6d}   {r * np.sqrt(m):.4f}   {r * np.sqrt(m) / (rr * np.sqrt(mr)):.4f}")
    print("three directions: tile, open cells, lowest rate x volume^(1/3), over a ball of the same volume")
    for h in (11, 14, 18):
        for name, pts in solid(h).items():
            if "ball" in name or ("cube" in name and h > 11):
                continue
            m, r = lowest_rate(pts, 3)
            mr, rr = lowest_rate(round_ref(m, 3), 3)
            print(f"  h={h:3d}  {name:42s} {m:6d}   {r * m ** (1 / 3):.4f}   {r * m ** (1 / 3) / (rr * mr ** (1 / 3)):.4f}")
