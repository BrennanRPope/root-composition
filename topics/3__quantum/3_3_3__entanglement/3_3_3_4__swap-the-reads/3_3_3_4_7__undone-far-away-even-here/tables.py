"""3.3.3.4.7: whole-number tables, and a log of two readings that writes either end first. Exact."""
from math import gcd
TIES = [[[1, 0], [0, 1]], [[2, 1], [-1, 2]], [[12, 5], [-5, 12]], [[1, 2, 2], [2, 1, -2], [2, -2, 1]], [[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]]]
def times(a, b): return [[sum(x * y for x, y in zip(r, c)) for c in zip(*b)] for r in a]
def flip(a): return [list(r) for r in zip(*a)]
def still(n, q=1): return [[q * (i == j) for j in range(n)] for i in range(n)]
def exchange(m, i, j): m = [list(r) for r in m]; m[i], m[j] = m[j], m[i]; return m
def undo(u, i, j): return times(flip(u), exchange(u, i, j))
def counts(table):
    """Quantum theory's counts, the squares, for the pair of answers (row, column), the table's scale taken out."""
    d = gcd(*(x for r in table for x in r)); return [[(x // d) ** 2 for x in r] for r in table]
def log(table, runs, here_first):
    """One fixed list of runs. The first end's answer is read off the run; the second looks at the first's answer and at both settings."""
    c = counts(table); n = len(c); block = runs // n; out = {}
    if not here_first: c = flip(c)
    for u in range(runs):
        first, rest = divmod(u, block); row = c[first]; scale = block // sum(row); k = 0
        while rest >= row[k] * scale: rest -= row[k] * scale; k += 1
        out[u] = (first, k) if here_first else (k, first)
    return out
def tally(answers):
    t = {}
    for a in answers.values(): t[a] = t.get(a, 0) + 1
    return t
def here(t, n): return [sum(v for (a, _), v in t.items() if a == k) for k in range(n)]
