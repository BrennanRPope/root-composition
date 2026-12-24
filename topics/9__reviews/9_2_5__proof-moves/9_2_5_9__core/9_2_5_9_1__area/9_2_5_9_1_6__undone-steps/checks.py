"""Page 9.2.5.9.1.6: what layer aggregates forget when steps can be undone.
Run through tools/run_checks.py. Exact arithmetic throughout: whole numbers mod a prime, or fractions."""
import itertools, random
from fractions import Fraction as Q
import numpy as np
from unwind import Mod, Fractions, unwind, reads_nothing, on_one_line

passed = 0


def check(name, ok, note=""):
    global passed
    print(("PASS " if ok else "FAIL ") + name + (f"  ({note})" if note else "")); passed += bool(ok)
    if not ok: raise SystemExit(1)


# 1. The proof run as a program, on closed chains built by hiding trades and cancellations in one another
def closed_chain(K, draw, d, n):
    out = []
    for _ in range(n):
        b, e = [tuple(draw() for _ in range(d)) for _ in "be"]
        a, c = [tuple(K(b[j] + t * e[j]) for j in range(d)) for t in (draw(), draw())]
        loop = [(a, 1), (b, -1), (c, 1), (a, -1), (b, 1), (c, -1)]
        j, i = random.randrange(6), random.randrange(len(out) + 1); out[i:i] = loop[j:] + loop[:j]
    kept = []
    for s in out:
        if not any(s[0]): continue
        if kept and kept[-1] == (s[0], -s[1]): kept.pop()
        else: kept.append(s)
    return kept


random.seed(1)
for name, K, draw, d, tries in [("mod 3", Mod(3), lambda: random.randrange(3), 2, 300), ("mod 3, three directions", Mod(3), lambda: random.randrange(3), 3, 200),
                                ("mod 5", Mod(5), lambda: random.randrange(5), 2, 300), ("mod 101", Mod(101), lambda: random.randrange(101), 2, 200),
                                ("fractions", Fractions(), lambda: Q(random.randint(-3, 3), random.randint(1, 2)), 2, 40)]:
    longest = 0
    for _ in range(tries):
        c = closed_chain(K, draw, d, random.randrange(1, 7)); s = unwind(K, c); longest = max(longest, len(c))
        assert s is not None and s[-1] == []
        assert all(len(y) <= len(x) and set(y) <= set(x) for x, y in zip(s, s[1:]))
    check(f"every closed chain unwinds, never longer and with no new step: {name}", True, f"{tries} chains, up to {longest} steps")

K = Mod(5); hits = 0
for _ in range(400):
    c = [(tuple(random.randrange(5) for _ in "xy"), random.choice([1, -1])) for _ in range(7)]
    hits += reads_nothing(K, c)
check("random chains do not read as nothing", hits <= 2, f"{hits} of 400")


# 2. Every short chain: group by layer aggregates, then join by trades and cancellations that never lengthen
def every_chain(p, d, L):
    V = [v for v in itertools.product(range(p), repeat=d) if any(v)]; m = len(V); n = 2 * m; T = 2 * L; VA = np.array(V)   # letter i, its undo i + m
    words = []
    for l in range(L + 1):
        W = np.zeros((1, 0), np.int64)
        for _ in range(l):
            W = np.concatenate([np.repeat(W, n, 0), np.tile(np.arange(n), len(W))[:, None]], 1)
            if W.shape[1] > 1: W = W[(W[:, -1] - W[:, -2]) % n != m]
        words.append(W)
    digits = int(np.ceil(100 / np.log2(p))); half = digits // 2
    H = np.random.default_rng(0).integers(0, p, (sum(d**k for k in range(T + 1)), digits)).astype(np.float32)
    P1, P2 = [np.array([p**i for i in range(k)], np.int64) for k in (half, digits - half)]

    def keys(W):                            # all layers up to 2L settle a pair of chains of length L; kept as 100 random bits
        rec = [np.ones((len(W), 1), np.int32)] + [np.zeros((len(W), d**k), np.int32) for k in range(1, T + 1)]
        for c in range(W.shape[1] - 1, -1, -1):
            taken, v, new = W[:, c] < m, VA[W[:, c] % m], [rec[0]]
            for k in range(1, T + 1):
                src = np.where(taken[:, None], rec[k - 1], -new[k - 1]); new.append((rec[k] + (v[:, :, None] * src[:, None, :]).reshape(len(W), -1)) % p)
            rec = new
        h = ((np.concatenate(rec, 1).astype(np.float32) @ H) % p).astype(np.int64)
        return np.stack([h[:, :half] @ P1, h[:, half:] @ P2], 1)

    size = max(200, int(2e7 // d**T)); K = np.concatenate([keys(W[s:s + size]) for W in words for s in range(0, len(W), size)])
    record = np.unique(K, axis=0, return_inverse=True)[1].ravel(); off = np.cumsum([0] + [len(W) for W in words])
    code = [W @ np.array([n**(l - 1 - i) for i in range(l)], np.int64) if l else np.zeros(1, np.int64) for l, W in enumerate(words)]

    def index(W):                           # cancel neighbours that undo each other, then look the chain up
        out = np.empty(len(W), np.int64); l = W.shape[1]; hit = (W[:, 1:] - W[:, :-1]) % n == m if l > 1 else np.zeros((len(W), 1), bool); bad = hit.any(1)
        out[~bad] = off[l] + np.searchsorted(code[l], W[~bad] @ np.array([n**(l - 1 - i) for i in range(l)], np.int64))
        if bad.any():
            B, c = W[bad], hit[bad].argmax(1); keep = np.ones(B.shape, bool); r = np.arange(len(B)); keep[r, c] = keep[r, c + 1] = False
            out[bad] = index(B[keep].reshape(len(B), l - 2))
        return out

    F, zero = Mod(p), (0,) * d
    two = np.array([[i != j and on_one_line(F, V[i % m], zero, V[j % m]) for j in range(n)] for i in range(n)])
    three = np.zeros((n, n, n), bool)
    for i, j, k in itertools.permutations(range(m), 3):
        if on_one_line(F, V[i], V[j], V[k]): three[i, j + m, k] = three[i + m, j, k + m] = True
    A, B = [np.zeros(0, np.int64)], [np.zeros(0, np.int64)]
    for l in range(2, L + 1):
        W, base = words[l], off[l] + np.arange(len(words[l]))
        for gap, allowed in [(1, lambda i: two[W[:, i], W[:, i + 1]]), (2, lambda i: three[W[:, i], W[:, i + 1], W[:, i + 2]])]:
            for i in range(l - gap):
                s = allowed(i); X = W[s].copy(); X[:, [i, i + gap]] = X[:, [i + gap, i]]; A.append(base[s]); B.append(index(X))
    A, B = np.concatenate(A), np.concatenate(B); assert (record[A] == record[B]).all()
    lab = np.arange(off[-1])
    while True:
        low, old = np.minimum(lab[A], lab[B]), lab.copy(); np.minimum.at(lab, A, low); np.minimum.at(lab, B, low); lab = lab[lab]
        if (lab == old).all(): return int(off[-1]), int(record.max()) + 1, len(np.unique(lab))


for p, d, L in [(2, 2, 6), (2, 3, 3), (3, 2, 4), (3, 3, 2), (5, 2, 3), (7, 2, 2)]:
    total, records, classes = every_chain(p, d, L)
    check(f"mod {p}, {d} directions, every chain of up to {L} steps: trades and cancellations explain every equal set of layer aggregates", records == classes,
          f"{total} chains, {records} sets of layer aggregates")
print(f"{passed} checks passed")
