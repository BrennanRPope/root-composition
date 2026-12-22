"""Round 81, part S, checked again: the lowest rate of three packed cells on a grid fitted to their true faces.

Round 78 filled each cell with whole grid cubes, so its rates were still climbing at the finest grid and round 81's ranking
rested on a long extrapolation. Here the grid's last link before a face is cut to the face's true distance
(the Shortley-Weller rule), which leaves an error that falls as the square of
the grid step. One octant is enough, since each cell is its own mirror image in all three planes.
Controls with known answers: the ball (ratio 1) and the cube (ratio 3 / (3/(4 pi))^(-2/3), 1.15450).
Run: python3 packed_cell_rates.py (about 15 seconds).
"""
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sl

BALL_RADIUS = (3 / (4 * np.pi)) ** (1 / 3)          # unit volume
BALL_RATE2 = np.pi ** 2 / BALL_RADIUS ** 2
c = 0.5 ** (1 / 3)                                  # rhombic dodecahedron: |x|+|y|, |x|+|z|, |y|+|z| <= c, volume 2c^3
a = 0.25 ** (1 / 3)                                 # truncated octahedron: |x|,|y|,|z| <= a, |x|+|y|+|z| <= 3a/2, volume 4a^3
CELLS = {  # name: (reach along an axis, face normals, face distances, area)
    "ball": (BALL_RADIUS, None, None, 4 * np.pi * BALL_RADIUS ** 2),
    "cube": (0.5, np.eye(3), np.full(3, 0.5), 6.0),
    "rhombic dodecahedron": (c, np.array([[1, 1, 0], [1, 0, 1], [0, 1, 1.0]]), np.full(3, c), 12 * c * c / 2 ** 0.5),
    "truncated octahedron": (a, np.vstack([np.eye(3), np.ones((1, 3))]), np.array([a, a, a, 1.5 * a]),
                             (6 + 12 * 3 ** 0.5) * a * a / 2),
}
GRIDS = (12, 16, 20, 24, 30)


def rate2(name, n):
    """The square of the lowest rate of the cell `name`, with about n grid steps from its centre to its reach."""
    reach, normals, dist, _ = CELLS[name]
    h, m = reach / (n + 0.37), n + 2
    g = (np.arange(m) + 0.5) * h                    # half-step offset: the mirror planes sit between grid points
    pts = np.stack(np.meshgrid(g, g, g, indexing="ij"), -1).reshape(-1, 3)
    inside = (pts ** 2).sum(1) < reach ** 2 * (1 - 1e-12) if normals is None else (pts @ normals.T < dist - 1e-12).all(1)
    keep = np.where(inside)[0]
    idx = -np.ones(len(pts), int)
    idx[keep] = np.arange(len(keep))
    x, me = pts[keep], np.arange(len(keep))
    rows, cols, vals, diag = [], [], [], np.zeros(len(keep))
    for d, stride in enumerate((m * m, m, 1)):
        if normals is None:
            to_face = np.sqrt(np.maximum(reach ** 2 - (x ** 2).sum(1) + x[:, d] ** 2, 0)) - x[:, d]
        else:
            hits = normals[:, d] > 0
            to_face = ((dist - x @ normals.T)[:, hits] / normals[hits, d]).min(1)
        first = np.rint(x[:, d] / h - 0.5) == 0
        up = idx[keep + stride]
        step = np.where(up >= 0, h, np.minimum(to_face, h))
        diag += 2 / (step * h)
        has = up >= 0
        rows += [me[has], me]
        cols += [up[has], np.where(first, me, idx[keep - stride])]
        vals += [-2 / (step * (step + h))[has], -2 / (h * (step + h))]
    A = sp.csc_matrix((np.concatenate(vals + [diag]), (np.concatenate(rows + [me]), np.concatenate(cols + [me]))))
    guess = sl.LinearOperator(A.shape, sl.spilu(A, drop_tol=1e-3, fill_factor=12).solve)
    u, last = np.ones(len(keep)) / len(keep) ** 0.5, 0.0
    for _ in range(40):                             # inverse iteration
        w, info = sl.bicgstab(A, u, M=guess, rtol=1e-10)
        assert info == 0
        now = 1 / np.linalg.norm(w)
        u = w * now
        if abs(now - last) < 1e-9 * now:
            break
        last = now
    return now


if __name__ == "__main__":
    print("lowest rate squared over the ball's of the same volume, by grid steps from centre to reach")
    print("  %-22s" % "" + "".join("%9d" % n for n in GRIDS) + "   smooth limit    area  energy measure")
    measure = {}
    h2 = 1 / (np.array(GRIDS) + 0.37) ** 2
    for name, (_, _, _, area) in CELLS.items():
        r = np.array([rate2(name, n) for n in GRIDS]) / BALL_RATE2
        limit = np.polyfit(h2, r, 2)[-1]
        measure[name] = ((r * area) ** (1 / 3), (limit * area) ** (1 / 3))
        print("  %-22s" % name + "".join("%9.5f" % v for v in r) + "      %8.5f  %6.4f        %.4f" % (limit, area, measure[name][1]))
    rd, to = measure["rhombic dodecahedron"], measure["truncated octahedron"]
    print("controls: ball 1, cube %.5f" % (3 * np.pi ** 2 / BALL_RATE2))
    print("the truncated octahedron is below the rhombic dodecahedron at every grid: %s; in the limit by %.4f"
          % (bool((to[0] < rd[0]).all()), rd[1] - to[1]))
    # round 78's grids of whole cubes (settling_output.txt), read the same way
    cubes = {10: (0.94855, 0.97873), 14: (0.97764, 1.00033), 18: (0.99395, 1.01232), 22: (1.00439, 1.01994), 26: (1.01165, 1.02521)}
    A = [CELLS[k][3] for k in ("rhombic dodecahedron", "truncated octahedron")]
    print("on round 78's grids of whole cubes: " + "; ".join(
        "%d: %.4f and %.4f" % (h, (r * A[0]) ** (1 / 3), (t * A[1]) ** (1 / 3)) for h, (r, t) in cubes.items())
        + " (rhombic dodecahedron, truncated octahedron): the order there is the other way round")
