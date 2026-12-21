"""Round 71: why like charges repel and like masses attract, from one neighbour pull. Run as fixed in the README
before computing. One settled response G(x, y) of a 3D grid (61 cells a side, zero at the edge) to a unit count; two
sources holding counts (charge) or values (mass's clock offset); spring energy read from G."""
import numpy as np
from scipy.sparse.linalg import cg, LinearOperator

N = 61; c = N // 2; D = 3
shape = (N,) * D


def lap(v):
    u = v.reshape(shape); out = 2 * D * u.copy()
    for ax in range(D):
        for s in (1, -1):
            r = np.roll(u, s, axis=ax); idx = [slice(None)] * D; idx[ax] = 0 if s == 1 else -1
            r[tuple(idx)] = 0.0; out -= r
    return out.ravel()


b = np.zeros(shape); b[c, c, c] = 1.0
x, info = cg(LinearOperator((N ** 3, N ** 3), matvec=lap), b.ravel(), rtol=1e-12, maxiter=20000)
phi = x.reshape(shape)
G0 = phi[c, c, c]
G = [phi[c + d, c, c] for d in range(0, 13)]
print("solver status %d; G(0,0) = %.6f" % (info, G0))

print("\n== R3: the table along an axis ==")
pos = all(g > 0 for g in G); fall = all(G[d + 1] < G[d] for d in range(12))
print("  G(0,d) for d = 1..12: " + ", ".join("%.5f" % g for g in G[1:]))
print("  positive: %s; falling with distance: %s" % (pos, fall))

print("\n== R1: counts held fixed (charge) ==")
def Wc(q1, q2, d):
    return 0.5 * (q1 * q1 + q2 * q2) * G0 + q1 * q2 * G[d]
like = [Wc(1, 1, d) for d in range(1, 13)]; opp = [Wc(1, -1, d) for d in range(1, 13)]
r1 = all(like[i + 1] < like[i] for i in range(11)) and all(opp[i + 1] > opp[i] for i in range(11))
for d in (1, 2, 4, 8, 12):
    print("  d = %2d: like %.5f, opposite %.5f" % (d, Wc(1, 1, d), Wc(1, -1, d)))
print("  like counts: energy falls as they part (repel); opposite: rises (attract): R1 %s" % ("passes" if r1 else "fails"))

print("\n== R2: values held fixed (a mass's clock offset) ==")
def Wv(v1, v2, d):
    G2 = np.array([[G0, G[d]], [G[d], G0]]); v = np.array([v1, v2], float)
    return 0.5 * v @ np.linalg.solve(G2, v)
like = [Wv(1, 1, d) for d in range(1, 13)]; opp = [Wv(1, -1, d) for d in range(1, 13)]
r2 = all(like[i + 1] > like[i] for i in range(11)) and all(opp[i + 1] < opp[i] for i in range(11))
for d in (1, 2, 4, 8, 12):
    print("  d = %2d: like %.5f, opposite %.5f" % (d, Wv(1, 1, d), Wv(1, -1, d)))
print("  like values: energy rises as they part (attract); opposite: falls (repel): R2 %s" % ("passes" if r2 else "fails"))
print("\n  one table, two signs: with counts held, like sources share field and cost more together;")
print("  with values held, like sources need less drop between them and cost less together")
print("  closed forms: like counts 1 x (G00 + G0d), like values 1 / (G00 + G0d): one rises where the other falls")
