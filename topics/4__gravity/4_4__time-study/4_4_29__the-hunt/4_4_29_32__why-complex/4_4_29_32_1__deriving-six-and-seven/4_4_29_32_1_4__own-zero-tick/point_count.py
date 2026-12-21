"""Round 73: from a winding to a point source. Run as fixed in the README before computing. A field of directions
(points on a sphere) on a 3D grid; over each cube shell, the signed solid angles of the shell's triangles, mapped to
the field's directions, add to a whole number of full spheres (the degree)."""
import numpy as np

rng = np.random.default_rng(1)


def solid_angle(a, b, c):
    num = np.dot(a, np.cross(b, c))
    den = 1 + np.dot(a, b) + np.dot(b, c) + np.dot(c, a)
    return 2 * np.arctan2(num, den)


def shell_squares(r):
    """outward-oriented unit squares (corner lists) on the surface of the cube [-r, r]^3 of grid points"""
    sq = []
    for ax in range(3):
        for sgn in (1, -1):
            o = [a for a in range(3) if a != ax]
            for u in range(-r, r):
                for v in range(-r, r):
                    pts = []
                    for du, dv in ((0, 0), (1, 0), (1, 1), (0, 1)):
                        p = [0, 0, 0]; p[ax] = sgn * r; p[o[0]] = u + du; p[o[1]] = v + dv
                        pts.append(tuple(p))
                    # orient outward: normal of (p1-p0)x(p2-p0) must point along sgn on ax
                    n = np.cross(np.subtract(pts[1], pts[0]), np.subtract(pts[2], pts[0]))
                    if n[ax] * sgn < 0:
                        pts = pts[::-1]
                    sq.append(pts)
    return sq


def degree(field, r, centre=(0, 0, 0)):
    tot = 0.0
    for pts in shell_squares(r):
        q = [field(tuple(np.add(p, centre))) for p in pts]
        tot += solid_angle(q[0], q[1], q[2]) + solid_angle(q[0], q[2], q[3])
    return tot / (4 * np.pi)


print("== P1: random fields of directions ==")
worst = 0.0; seen = {}
for trial in range(2000):
    r = int(rng.integers(1, 5))
    cache = {}
    def f(p):
        if p not in cache:
            v = rng.normal(size=3); cache[p] = v / np.linalg.norm(v)
        return cache[p]
    d = degree(f, r)
    worst = max(worst, abs(d - round(d))); seen[round(d)] = seen.get(round(d), 0) + 1
print("  2000 fields, shells of half-width 1 to 4: largest distance from a whole number %.1e" % worst)
print("  counts seen: " + ", ".join("%+d: %d" % (k, seen[k]) for k in sorted(seen)))
print("  P1 %s" % ("passes" if worst < 1e-9 else "fails"))

print("\n== P2: hedgehogs ==")
def hedgehog(at, sign=1):
    def f(p):
        v = np.subtract(p, np.add(at, 0.5))   # the hedgehog sits at a cell's centre, off the grid points
        v = v / np.linalg.norm(v)
        return v if sign > 0 else np.array([v[0], v[1], -v[2]])
    return f
h = hedgehog((0, 0, 0))
print("  one hedgehog in the cell at the centre: shells 1..4 give " + ", ".join("%.6f" % degree(h, r) for r in range(1, 5)))
print("  a shell away from it (centred 10 cells off): %.6f" % degree(h, 2, (10, 0, 0)))
def pair(p):
    """a source at x = -4 and a sink at x = +4: the direction of (x-a)/|x-a|^3 - (x-b)/|x-b|^3, an outward hedgehog
    near the source and an inward one (degree -1) near the sink"""
    x = np.asarray(p, float) + 0.5
    a, b = np.array([-4.0, 0, 0]), np.array([4.0, 0, 0])
    v = (x - a) / np.linalg.norm(x - a) ** 3 - (x - b) / np.linalg.norm(x - b) ** 3
    return v / np.linalg.norm(v)
print("  outward hedgehog at x = -4 and inward one at x = +4:")
print("    shell round both (half-width 7): %.6f" % degree(pair, 7))
print("    shell round the hedgehog only: %.6f;  round the anti-hedgehog only: %.6f"
      % (degree(pair, 2, (-4, 0, 0)), degree(pair, 2, (4, 0, 0))))
