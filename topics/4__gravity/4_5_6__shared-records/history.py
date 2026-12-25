"""Helpers for page 4.5.6: a history of meetings, how strongly it ties two regions, and how much past two places share.

A history is a row of cells in layers. In each layer every other neighbouring pair meets, and between layers fresh cells
may be slipped in (births), so the row can grow. A meeting is taken to tie its two cells as fully as it can.

  tie        the cheapest cut through the history, counted in strands. For fully tying meetings it equals the entropy
             of the region, which `ranks` computes exactly with whole numbers mod a prime (checks.py compares them).
  shared     how many meetings lie in the past of both places: the log entries both have heard of.
"""
import math
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import dijkstra

PRIME = 10007


# ---- histories --------------------------------------------------------------------------------------------------------
def history(cells, growth, rng):
    """growth[t] is the expected growth of the row before layer t (0.01 for one percent). Births are fresh pairs at
    random bonds, untied to anything. Returns [(cells in the layer, 0 or 1 for which pairs meet, birth bonds)]."""
    out, n = [], cells
    for t, g in enumerate(growth):
        pos = sorted(np.nonzero(rng.random(n) < g / 2)[0].tolist()) if t and g else []
        n += 2 * len(pos)
        out.append((n, t % 2, pos))
    return out


def widen(n_old, pos):
    """The bond above each layer, sent to the bond it was below the births."""
    born, out = set(pos), []
    for b in range(n_old + 1):
        out += [b] * (3 if b in born else 1)
    return out


# ---- the cheapest cut ---------------------------------------------------------------------------------------------------
class Cuts:
    """Cheapest cuts through a history. Crossing a strand costs 1. A cut can't pass between two cells while they meet."""
    def __init__(self, h):
        self.h, off = h, [0]
        for n, _, _ in h: off.append(off[-1] + n + 1)
        self.top, self.floor = off[-2], off[-1]
        R, C, W = [], [], []
        for t, (n, o, pos) in enumerate(h):
            b = np.arange(n)
            R.append(off[t] + b); C.append(off[t] + b + 1); W.append(np.ones(n))
            free = np.array([x for x in range(n + 1) if not (x > o and x < n and (x - o) % 2 == 1)])
            down = np.full(len(free), self.floor) if t == 0 else off[t - 1] + np.array(widen(h[t - 1][0], pos))[free]
            R.append(off[t] + free); C.append(down); W.append(np.full(len(free), 1e-7))     # going down is free
        N = self.floor + 1
        self.G = coo_matrix((np.concatenate(W), (np.concatenate(R), np.concatenate(C))), shape=(N, N)).tocsr()

    def to_start(self):
        """Strands cut between each top bond and the start: the entropy of everything on one side of it."""
        d = dijkstra(self.G, directed=False, indices=self.floor)
        return np.rint(d[self.top:self.top + self.h[-1][0] + 1]).astype(int)

    def between(self, bonds):
        d = dijkstra(self.G, directed=False, indices=[self.top + b for b in bonds])
        return np.rint(d[:, self.top:self.top + self.h[-1][0] + 1]).astype(int)


# ---- the shared past ------------------------------------------------------------------------------------------------------
def past(h, i):
    """The past of the top meeting of cells i, i+1: the stretch of cells it reaches in each layer, latest first."""
    out, (l, r) = [], (i, i + 1)
    for t in range(len(h) - 1, -1, -1):
        n, o, pos = h[t]
        if l >= o: l -= (l - o) % 2
        if (r - o) % 2 == 0 and r + 1 < n: r += 1
        out.append((l, r))
        if t:
            w = widen(h[t - 1][0], pos)              # cell c sits between bonds c and c + 1
            l, r = w[l], w[r + 1] - 1
            if r < l: break
    return out


def shared(p, q):
    """Meetings in both pasts."""
    return sum(max(min(a[1], b[1]) - max(a[0], b[0]) + 1, 0) // 2 for a, b in zip(p, q))


# ---- exact entropies ------------------------------------------------------------------------------------------------------
def rank(M):
    M, r = M % PRIME, 0
    for c in range(M.shape[1]):
        nz = np.nonzero(M[r:, c])[0]
        if not len(nz): continue
        M[[r, r + nz[0]]] = M[[r + nz[0], r]]
        M[r] = M[r] * pow(int(M[r, c]), -1, PRIME) % PRIME
        f = M[:, c].copy(); f[r] = 0
        M = (M - np.outer(f, M[r])) % PRIME
        r += 1
        if r == M.shape[0]: break
    return r


J = np.array([[0, 1, 0, 0], [-1, 0, 0, 0], [0, 0, 0, 1], [0, 0, -1, 0]])


def meeting(rng):
    """A random reversible meeting of two cells with PRIME values each (a symplectic matrix, by transvections)."""
    M = np.eye(4, dtype=np.int64)
    for _ in range(8):
        v, c = rng.integers(0, PRIME, 4), int(rng.integers(1, PRIME))
        M = (M + c * np.outer(M @ v % PRIME, v @ J % PRIME) % PRIME) % PRIME
    return M


def ranks(h, rng):
    """Entropy of every region [0, k), in units of one full cell, by running the history on cells that start untied."""
    n = h[0][0]
    G = np.zeros((n, 2 * n), np.int64); G[np.arange(n), 2 * np.arange(n) + 1] = 1
    for n_t, o, pos in h:
        for q in reversed(pos):
            for _ in (0, 1):
                m = G.shape[0]; H = np.zeros((m + 1, 2 * m + 2), np.int64)
                H[:m, :2 * q], H[:m, 2 * q + 2:], H[m, 2 * q + 1] = G[:, :2 * q], G[:, 2 * q:], 1
                G = H
        for i in range(o, n_t - 1, 2):
            G[:, 2 * i:2 * i + 4] = G[:, 2 * i:2 * i + 4] @ meeting(rng).T % PRIME
    return G, [0] + [rank(G[:, :2 * k].copy()) - k for k in range(1, G.shape[0])] + [0]


# ---- what a known expansion predicts ----------------------------------------------------------------------------------------
def predicted(growth, gap):
    """For a row that grows by growth[t] a layer, two places a gap apart now: how many layers ago their pasts met, counted
    as layers left before that (h), and the meetings both have heard of. Continuous formulas, summed layer by layer."""
    T, L, h = len(growth), float(gap), float(len(growth))
    for t in range(T - 1, -1, -1):                       # follow the gap back: it closes by 2 a layer and shrinks
        if L <= 2: h -= L / 2; break
        L = (L - 2) * math.exp(-growth[t]); h -= 1
    else:
        return 0.0, 0.0
    w, N, top = 0.0, 0.0, int(h)
    for t in range(top - 1, -1, -1):
        w = w * math.exp(-growth[t]) + 2; N += w / 2
    w2, N2 = 0.0, 0.0
    for t in range(min(top, T - 1), -1, -1):
        w2 = w2 * math.exp(-growth[t]) + 2; N2 += w2 / 2
    return h, N + (h - top) * (N2 - N)
