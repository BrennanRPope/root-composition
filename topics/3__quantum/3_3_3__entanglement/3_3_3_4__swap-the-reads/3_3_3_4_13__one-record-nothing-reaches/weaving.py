"""A log grown birth by birth on strands, with one record for all strands together. Exact, whole numbers.
A birth waits for the births before it on its own strands (its parents), reads their words, and acts on its own strands. It is handed nothing else."""
import random
from itertools import product
def turn(a, b): return ((a, -b), (b, a))
def meeting(t):  # the rule of 3.3.3.4.10: its first column is the table t
    (a, b), (c, d) = t
    return ((a, -b, -c, -d), (b, a, -d, c), (c, d, a, -b), (d, -c, b, a))
PLAIN, SLANT = ((1, 0), (0, 1)), ((1, 1), (1, -1))
def act(v, strands, m):
    """The matrix m on the given strands of the record v, a dict from values to arrows."""
    out = {}
    for x, n in v.items():
        old = sum(x[s] << i for i, s in enumerate(reversed(strands)))
        for new in range(len(m)):
            if m[new][old]:
                y = list(x)
                for i, s in enumerate(reversed(strands)): y[s] = new >> i & 1
                y = tuple(y); out[y] = out.get(y, 0) + m[new][old] * n
    return {x: n for x, n in out.items() if n}
def look(g, p): return tuple(tuple(g[r][c] if r == p else 0 for c in (0, 1)) for r in (0, 1))
class Rule:
    """Named births, each on one or two strands. What a birth does, and whether it happens, hangs on its parents' words and its own mark on the tape of answers."""
    def __init__(self, rng, strands, births):
        self.n = strands; self.seed = rng.random(); self.on = {}; self.parents = {}; last = {}
        for e in range(births):
            s = tuple(rng.sample(range(strands), rng.choice((1, 1, 2)))); self.on[e] = s
            self.parents[e] = tuple(sorted({last[k] for k in s if k in last}))
            for k in s: last[k] = e
    def word(self, e, h, tape):
        f = random.Random(repr((self.seed, e, [h[p] for p in self.parents[e]])))
        if self.parents[e] and f.random() < .12: return None
        if len(self.on[e]) == 2:
            t = tuple(tuple(f.randint(-2, 2) for _ in (0, 1)) for _ in (0, 1))
            return ("meet", t if any(map(any, t)) else ((1, 0), (0, 1)))
        return ("turn", f.choice(((1, 1), (2, 1), (3, 2)))) if f.random() < .3 else ("look", f.choice((PLAIN, SLANT)), tape[e])
    def matrix(self, w): return meeting(w[1]) if w[0] == "meet" else turn(*w[1]) if w[0] == "turn" else look(w[1], w[2])
    def behind(self, e):
        out = set(self.parents[e])
        for p in self.parents[e]: out |= self.behind(p)
        return out
def grow(rule, tape, rng):
    """One legal order of births, picked at random. The events, their words, the record, the order."""
    h, v, order = {}, {(0,) * rule.n: 1}, []
    while True:
        ready = [e for e in rule.on if e not in h and all(p in h for p in rule.parents[e]) and rule.word(e, h, tape)]
        if not ready: return h, v, order
        e = rng.choice(ready); h[e] = rule.word(e, h, tape); v = act(v, rule.on[e], rule.matrix(h[e])); order.append(e)
