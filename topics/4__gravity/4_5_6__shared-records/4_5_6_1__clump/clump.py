"""Helpers for page 4.5.6.1: histories whose layers list their meetings one by one, so a patch can have more or fewer."""
import os, sys
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import dijkstra
sys.path.append(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from history import history, widen


def layers(h):
    """4.5.6's history with each layer's meetings written out as left cells."""
    return [(n, list(range(o, n - 1, 2)), pos) for n, o, pos in h]


def extra(ly, t0, x, w, e):
    """After layer t0, let the w cells from x on meet e extra layers among themselves: about w*e/2 extra meetings."""
    n = ly[t0][0]; add = [(n, list(range(x + (k + 1) % 2, x + w - 1, 2)), []) for k in range(e)]
    return ly[:t0 + 1] + add + ly[t0 + 1:], sum(len(a[1]) for a in add)


def missing(ly, t0, x, w, e):
    """In layers t0 + 1 to t0 + e, drop the meetings inside cells x to x + w - 1 (flat histories only)."""
    out, m = list(ly), 0
    for t in range(t0 + 1, t0 + 1 + e):
        n, p, pos = out[t]; q = [i for i in p if not (x <= i and i + 1 < x + w)]; m += len(p) - len(q); out[t] = (n, q, pos)
    return out, m


def tie_between(ly, a, b):
    """Cheapest cut between top bonds a and b, in strands: the entropy of cells a to b - 1 (unless a cut to the start is cheaper)."""
    off = [0]
    for n, _, _ in ly: off.append(off[-1] + n + 1)
    floor = off[-1]; R, C, W = [], [], []
    for t, (n, p, pos) in enumerate(ly):
        k = np.arange(n); R.append(off[t] + k); C.append(off[t] + k + 1); W.append(np.ones(n))
        free = np.setdiff1d(np.arange(n + 1), np.array(p, int) + 1)
        down = np.full(len(free), floor) if t == 0 else off[t - 1] + np.array(widen(ly[t - 1][0], pos))[free]
        R.append(off[t] + free); C.append(down); W.append(np.full(len(free), 1e-7))
    G = coo_matrix((np.concatenate(W), (np.concatenate(R), np.concatenate(C))), shape=(floor + 1,) * 2).tocsr()
    return int(round(dijkstra(G, directed=False, indices=off[-2] + a)[off[-2] + b]))


def readings(ly, i, j):
    """Places are the top meetings of cells i, i+1 and j, j+1. Returns (tie of the stretch between, meetings in both pasts,
    steps back to the first shared meeting and up again along the longest chains)."""
    par, last, top = [], [None] * (ly[0][0] - 2 * len(ly[0][2])), {}
    for n, p, pos in ly:
        for q in reversed(sorted(pos)): last[q:q] = [None, None]
        for c in p:
            par.append([m for m in (last[c], last[c + 1]) if m is not None]); last[c] = last[c + 1] = len(par) - 1
    def back(m):
        """Longest chain from every meeting in the past of m up to m."""
        d = np.full(len(par), -1); d[m] = 0
        for k in range(m, -1, -1):
            if d[k] >= 0:
                for q in par[k]: d[q] = max(d[q], d[k] + 1)
        return d
    A, B = back(last[i]), back(last[j]); both = (A >= 0) & (B >= 0)
    return tie_between(ly, i + 1, j + 1), int(both.sum()), int((A + B)[both].min()) if both.any() else None
