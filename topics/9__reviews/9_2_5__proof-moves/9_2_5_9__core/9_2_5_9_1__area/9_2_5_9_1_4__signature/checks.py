"""What layer aggregates lose when steps may be undone (page 9.2.5.9.1.4, Next steps).

A word is a chain of steps, each done (1 + v) or undone (the inverse of 1 + v), in the free algebra on two directions. Two
words are joined when one turns into the other by these moves:
  cancel      a step next to its own undo goes away;
  through 0   two neighbours along one line, done or undone, trade places;
  three tips  a, undo b, c becomes c, undo b, a when the tips of a, b, c lie on one straight line (and the same with done
              and undone swapped).
The first two are the known losses. The check lists every word up to a length, works out each word's layer aggregates up to a layer, and asks
whether words with equal layer aggregates are always joined. It is evidence on these steps and lengths, not a proof.

Arithmetic is on whole numbers wrapped at a prime far above every number that comes up by hand. Wrapping or stopping at a layer
could only make layer aggregates look equal when they are not, so "nothing unexplained" doesn't rest on either.
"""
from collections import defaultdict
import numpy as np

P = 1000003


def letter(v, done, layers):
    """The layers of 1 + v, or of its inverse 1 - v + v*v - ..."""
    out = [np.array([1], dtype=np.int64)]
    for d in range(1, layers + 1):
        if done:
            top = np.array(v, dtype=np.int64) % P if d == 1 else np.zeros(2 ** d, dtype=np.int64)
        else:
            top = -np.outer(out[-1], np.array(v)).ravel() % P
        out.append(top)
    return out


def times(a, b, layers):
    out = []
    for d in range(layers + 1):
        t = np.zeros(2 ** d, dtype=np.int64)
        for i in range(d + 1):
            t = (t + np.outer(a[i], b[d - i]).ravel()) % P
        out.append(t)
    return out


def on_a_line(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) == (b[1] - a[1]) * (c[0] - a[0])


def unexplained(steps, length, layers, three_tips=True):
    signed = [(v, s) for v in steps for s in (True, False)]
    factor = {g: letter(g[0], g[1], layers) for g in signed}
    record = {(): [np.array([1])] + [np.zeros(2 ** d, dtype=np.int64) for d in range(1, layers + 1)]}
    words, last = [()], [()]
    for _ in range(length):
        new = []
        for w in last:
            for g in signed:
                record[w + (g,)] = times(record[w], factor[g], layers)
                new.append(w + (g,))
        words, last = words + new, new
    parent = {w: w for w in words}

    def find(w):
        while parent[w] != w:
            parent[w] = parent[parent[w]]
            w = parent[w]
        return w

    for w in words:
        for i in range(len(w) - 1):
            (a, s), (b, r) = w[i], w[i + 1]
            if a == b and s != r:
                parent[find(w)] = find(w[:i] + w[i + 2:])
            if on_a_line((0, 0), a, b):
                parent[find(w)] = find(w[:i] + (w[i + 1], w[i]) + w[i + 2:])
            if three_tips and i + 2 < len(w):
                c, q = w[i + 2]
                if s == q != r and on_a_line(a, b, c):
                    parent[find(w)] = find(w[:i] + (w[i + 2], w[i + 1], w[i]) + w[i + 3:])
    same = defaultdict(set)
    for w in words:
        same[b"".join(x.tobytes() for x in record[w])].add(find(w))
    joined = {find(w) for w in words}
    return len(words), len(same), len(joined), sum(len(c) - 1 for c in same.values())


EIGHT = [(1, 0), (0, 1), (1, 1), (2, 0), (2, 1), (1, 2), (-1, 1), (3, 0)]
FIVE = [(1, 0), (0, 1), (2, -1), (2, 0), (1, 1)]

if __name__ == "__main__":
    good = 0

    def check(name, ok):
        global good
        good += ok
        print(("PASS " if ok else "FAIL ") + name)

    n, records, joined, left = unexplained(EIGHT, 3, 6, three_tips=False)
    check(f"without the three-tips move, {n} words of up to 3 steps leave {left} pairs with equal layer aggregates unexplained", left > 0)
    for steps, length, layers in ((EIGHT, 3, 6), (EIGHT, 4, 6), (FIVE, 5, 7)):
        n, records, joined, left = unexplained(steps, length, layers)
        check(f"{len(steps)} steps, words of up to {length}, layers to {layers}: {n} words, {records} sets of layer aggregates, "
              f"{joined} groups, {left} unexplained", left == 0 and records == joined)
    print(f"{good} of 4 checks pass")
