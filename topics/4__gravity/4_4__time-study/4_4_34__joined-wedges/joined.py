"""Helpers for page 4.4.34: the golden grid after a beginning, with strands that cross from wedge to wedge.
An event a + b*phi is the whole-number pair (a, b); steps and turns are whole-number arithmetic. Plain Python."""
from bisect import bisect_right
from collections import defaultdict, deque
from math import cosh, exp, log, sinh, sqrt, tanh

S5 = 5 ** 0.5
PHI = (1 + S5) / 2
W = 2 * log(PHI)                    # rapidity from one golden unit to the next


def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def mul(p, q):
    (a, b), (c, d) = p, q
    return a * c + b * d, a * d + b * c + b * d


def unit(n):
    r, s = (1, 0), ((1, 1) if n >= 0 else (2, -1))
    for _ in range(abs(n)):
        r = mul(r, s)
    return r


def mirror(p):
    """Swap left and right."""
    return p[0] + p[1], -p[1]


def add(p, q):
    return p[0] + q[0], p[1] + q[1]


def light(p):
    return p[0] + p[1] * PHI, p[0] + p[1] * (1 - PHI)


def size(p):
    """Age squared since the beginning: a whole number."""
    a, b = p
    return a * a + a * b - b * b


def rapidity(p):
    u, v = light(p)
    return 0.5 * log(u / v)


def right_of(p, q):
    """A whole number: positive when q points further right than p."""
    return p[0] * q[1] - p[1] * q[0]


class Rule:
    """Marks: `base` events and all their golden boosts, sorted by direction. An event between two neighbouring marks sends
    its right strand along the next mark, boosted k times; its left strand is the mirror image of the same rule. With
    base (1, 0) the marks are the wedge edges, and k = 0 is the unjoined history of 4.4.33."""

    def __init__(self, base, k):
        self.k, self.marks_per_wedge = k, len(base)
        self.marks = [mul(b, unit(n)) for n in range(-16, 17) for b in base]
        self.dirs = [rapidity(m) for m in self.marks]
        self.steps = [mul(m, unit(k)) for m in self.marks]

    def right(self, p):
        i = bisect_right(self.dirs, rapidity(p) + 1e-9)
        while right_of(self.marks[i], p) >= 0:          # settle ties exactly, in whole numbers
            i += 1
        while right_of(self.marks[i - 1], p) < 0:
            i -= 1
        return self.steps[i]

    def left(self, p):
        return mirror(self.right(mirror(p)))

    def outgoing(self, p):
        return add(p, self.left(p)), add(p, self.right(p))


BASES = {1: [(1, 0)], 2: [(2, 0), (2, 1)], 4: [(4, 0), (4, 1), (4, 2), (4, 3)]}


def events(age0, age1, width):
    """Grid events with age between age0 and age1 and rapidity within +-width of the middle."""
    out = []
    B = int(2 * age1 * sinh(width) / S5) + 2
    for b in range(-B, B + 1):
        lo = int(max(-b * PHI, -b * (1 - PHI))) - 1
        for a in range(lo, lo + int(2 * age1 * cosh(width)) + 4):
            u, v = light((a, b))
            if u <= 0 or v <= 0:
                continue
            if u * v >= age1 * age1:
                break
            if u * v >= age0 * age0 and abs(0.5 * log(u / v)) < width:
                out.append((a, b))
    return out


def crossing(p, q, age):
    """Rapidity at which the straight strand from p to q reaches the given age."""
    (ua, va), (ub, vb) = light(p), light(q)
    A, B, C = (ub - ua) * (vb - va), ua * (vb - va) + va * (ub - ua), ua * va - age * age
    s = (-B + sqrt(B * B - 4 * A * C)) / (2 * A)
    return 0.5 * log((ua + s * (ub - ua)) / (va + s * (vb - va)))


class History:
    def __init__(self, rule, age0, age1, width):
        self.rule, self.age = rule, age1
        self.ev = events(age0, age1, width)
        at = {e: i for i, e in enumerate(self.ev)}
        self.edges, self.ends, self.into = [], [], defaultdict(int)
        for i, e in enumerate(self.ev):
            for side, f in enumerate(rule.outgoing(e)):
                self.into[f, side] += 1
                if f in at:
                    self.edges.append((i, at[f]))
                elif size(f) >= age1 * age1:
                    self.ends.append((crossing(e, f, age1), i))
        self.ends.sort()

    def tie(self, lo, hi):
        """The cheapest cut, in strands, between the strands ending at rapidities lo to hi and all the others (max flow, by
        blocking flows). A strand that starts inside the history is a free end: nothing ties it to the past."""
        n = len(self.ev)
        S, T = n, n + 1
        to, cap, adj = [], [], [[] for _ in range(n + 2)]

        def join(a, b, back):
            adj[a].append(len(to)); to.append(b); cap.append(1)
            adj[b].append(len(to)); to.append(a); cap.append(back)
        for a, b in self.edges:
            join(a, b, 1)
        for x, a in self.ends:
            join(*((S, a) if lo <= x < hi else (a, T)), 0)
        total = 0
        while True:
            level = [-1] * (n + 2)
            level[S] = 0
            q = deque([S])
            while q:
                a = q.popleft()
                for e in adj[a]:
                    if cap[e] and level[to[e]] < 0:
                        level[to[e]] = level[a] + 1
                        q.append(to[e])
            if level[T] < 0:
                return total
            it = [0] * (n + 2)
            path, a = [], S
            while True:
                if a == T:
                    for e in path:
                        cap[e] -= 1
                        cap[e ^ 1] += 1
                    total += 1
                    path, a = [], S
                    continue
                while it[a] < len(adj[a]):
                    e = adj[a][it[a]]
                    if cap[e] and level[to[e]] == level[a] + 1:
                        break
                    it[a] += 1
                if it[a] < len(adj[a]):
                    path.append(e)
                    a = to[e]
                elif a == S:
                    break
                else:
                    level[a] = -1
                    a = to[path.pop() ^ 1]


def edge_rate(rule, x):
    """Strands crossed per unit of age by a cut that runs back along a right-moving strand at rapidity x, and how fast it
    moves sideways. Worked out from the rule alone."""
    R = rule.steps[bisect_right(rule.dirs, x)]
    L = mirror(rule.steps[bisect_right(rule.dirs, -x)])
    r, l = rapidity(R), rapidity(L)
    return 2 / S5 * sqrt(size(L)) * sinh(r - l) / cosh(r - x), tanh(r - x)


def ray_rate(rule, x):
    """Strands crossed per unit of age by a cut that runs straight back to the beginning, just before new ones start."""
    R = rule.steps[bisect_right(rule.dirs, x - 1e-6)]
    L = mirror(rule.steps[bisect_right(rule.dirs, -x - 1e-6)])
    return 2 / S5 * (sqrt(size(R)) * sinh(rapidity(R) - x) + sqrt(size(L)) * sinh(x - rapidity(L)))


def expected(rule, lo, hi, age, d=1 / 1500):
    """Nothing fitted: run both cuts back along the strands until they meet. Gives the tie and the log of how far back."""
    s = cost = 0.0
    while lo < hi:
        t = age * exp(-s)
        c1, v1 = edge_rate(rule, -lo)           # the left end, by mirror
        c2, v2 = edge_rate(rule, hi)
        cost += (c1 + c2) * t * d
        lo, hi, s = lo + v1 * d, hi - v2 * d, s + d
    return cost, s
