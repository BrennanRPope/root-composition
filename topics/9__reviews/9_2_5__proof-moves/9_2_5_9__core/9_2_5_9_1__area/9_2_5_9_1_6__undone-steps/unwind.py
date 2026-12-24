"""The proof of page 9.2.5.9.1.6 run as a program: unwind a chain whose layer aggregates are those of rest, by trades and cancellations alone.
A chain is a list of (step, mark), mark +1 taken and -1 undone. Every move made is tested to be one of the allowed ones."""
from fractions import Fraction


class Mod:
    """The whole numbers mod a prime."""
    def __init__(self, p): self.p = p
    def __call__(self, a): return a % self.p
    def inv(self, a): return pow(a, self.p - 2, self.p)


class Fractions:
    def __call__(self, a): return Fraction(a)
    def inv(self, a): return 1 / Fraction(a)


def solve(K, A, b):
    """One solution of A x = b by elimination, or None."""
    n = len(A[0]); M = [r[:] + [c] for r, c in zip(A, b)]; piv = []
    for c in range(n):
        r = len(piv); t = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if t is None: continue
        M[r], M[t] = M[t], M[r]; iv = K.inv(M[r][c]); M[r] = [K(x * iv) for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]; M[i] = [K(x - f * y) for x, y in zip(M[i], M[r])]
        piv.append(c)
    if any(M[i][n] != 0 for i in range(len(piv), len(M))): return None
    x = [K(0)] * n
    for i, c in enumerate(piv): x[c] = M[i][n]
    return x


def heights(K, chain):
    """Walk the chain from its last step. Returns the walls (one step w per height), the points in coordinates, and the edges
    (step taken, step undone), last edge first in the chain."""
    d = len(chain[0][0]); zero = (K(0),) * d
    off = [[[K(0)]] for _ in range(d)]      # off[x][j]: coordinates of basis point j with first letter x taken off
    walls, pts, edges = [None], [[K(1)]], []
    for v, mark in reversed(chain):
        a, b = (v, zero) if mark == 1 else (zero, v)
        r = len(walls); q = pts[-1] + [K(0)] * (r - len(pts[-1]))
        rhs = [[K(sum(q[j] * off[x][j][i] for j in range(r)) + a[x] * q[i]) for i in range(r)] for x in range(d)]
        A = [[K(1)] * r]; B = [K(1)]
        for x in range(d):
            for i in range(r):
                A.append([K(off[x][j][i] + (b[x] if i == j else 0)) for j in range(r)]); B.append(rhs[x][i])
        s = solve(K, A, B)
        if s is None:                       # a new point: one more height, and its wall is the step just undone
            for x in range(d): off[x] = [row + [K(0)] for row in off[x]] + [rhs[x] + [K(-b[x])]]
            walls.append(b); s = [K(0)] * r + [K(1)]
        pts.append(s); edges.append((a, b))
    return walls, [q + [K(0)] * (len(walls) - len(q)) for q in pts], edges


def reads_nothing(K, chain):
    if not chain: return True
    _, pts, _ = heights(K, chain); return pts[0] == pts[-1]


def on_one_line(K, a, b, c):
    n = range(len(a)); return all(K((a[i] - b[i]) * (c[j] - b[j]) - (a[j] - b[j]) * (c[i] - b[i])) == 0 for i in n for j in n)


def as_chain(edges):
    """Edges, first edge walked first, as a chain without its steps of nothing."""
    return [s for a, b in reversed(edges) for s in ((b, -1), (a, 1)) if any(s[0])]


def unwind(K, chain):
    """Returns every chain on the way to the empty one, or None if its layer aggregates are not those of rest."""
    if not chain: return [[]]
    walls, pts, edges = heights(K, chain)
    if pts[0] != pts[-1]: return None
    seen = [as_chain(edges)]
    for t in range(len(walls) - 1, 0, -1):
        w = walls[t]; done = []; carried = None    # carried = the step taken in the edge that undoes w
        P = pts; newpts = [P[0]]
        show = lambda rest: seen.append(as_chain(done + ([(carried, w)] if carried is not None else []) + rest))
        for n, (a, b) in enumerate(edges):
            f, h, rest = P[n][t], P[n + 1][t], edges[n + 1:]
            assert all(K(h * (b[x] - w[x]) - f * (a[x] - w[x])) == 0 for x in range(len(w)))      # the height rule
            if f == 0 and h == 0: done.append((a, b)); newpts.append(P[n + 1])
            elif f == 0: assert b == w; carried = a                                                # off the floor by undoing w
            elif h == 0: assert a == w; done.append((carried, b)); carried = None; newpts.append(P[n + 1]); show(rest)   # back by taking w
            elif f == h: assert a == b; show(rest)
            else:                                                                                  # a trade: b and w around a
                assert on_one_line(K, b, a, w)
                s = K.inv(K(h - f)); z = [K(s * (h * x - f * y)) for x, y in zip(P[n], P[n + 1])]; assert z[t] == 0
                done.append((carried, b)); newpts.append(z); carried = a; show(rest)
        assert carried is None
        edges, pts = done, newpts
    assert all(a == b for a, b in edges)
    seen.append([])
    out = [seen[0]]
    for c in seen[1:]:
        if c != out[-1]: out.append(c)
    return out
