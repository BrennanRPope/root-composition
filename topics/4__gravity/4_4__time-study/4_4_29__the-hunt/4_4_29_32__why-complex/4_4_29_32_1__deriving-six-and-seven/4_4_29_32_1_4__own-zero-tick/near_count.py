"""Round 77: tests near a count, run as fixed in the README before computing. The field of one count on the cubic,
face-centred and body-centred grids, solved on a periodic box by Fourier sums; the box's constant and slow curvature
fitted far out and removed; then the departure from the smooth inverse square near the count (P1) and the energy of
one count (P2), each in fair units (same far field, same cell volume; and same far field, same neighbour distance)."""
import itertools, math
import numpy as np

N = 128
WATSON = {"cubic": 1.516386059, "face-centred": 1.344661070, "body-centred": 1.393203929}   # random-walk sums, 1939
GRIDS = {   # name: (sublattice test, neighbour steps, cell volume in integer units)
    "cubic": (lambda x, y, z: np.ones_like(x, bool), [v for v in itertools.product((-1, 0, 1), repeat=3) if sorted(map(abs, v)) == [0, 0, 1]], 1),
    "face-centred": (lambda x, y, z: (x + y + z) % 2 == 0, [v for v in itertools.product((-1, 0, 1), repeat=3) if sorted(map(abs, v)) == [0, 1, 1]], 2),
    "body-centred": (lambda x, y, z: (x % 2 == y % 2) & (y % 2 == z % 2), list(itertools.product((-1, 1), repeat=3)), 4),
}
k = 2 * np.pi * np.fft.fftfreq(N)
KX, KY, KZ = np.meshgrid(k, k, k, indexing="ij")
c = np.fft.fftfreq(N) * N
X, Y, Z = np.meshgrid(c, c, c, indexing="ij")
R = np.sqrt(X ** 2 + Y ** 2 + Z ** 2)
out = {}
for name, (sub, vecs, V) in GRIDS.items():
    lam = sum(1 - np.cos(KX * v[0] + KY * v[1] + KZ * v[2]) for v in vecs)
    inv = np.where(lam > 1e-12, 1.0 / np.where(lam > 1e-12, lam, 1), 0.0)
    G = np.real(np.fft.ifftn(inv))            # source at the origin: its transform is 1
    mask = sub(X.astype(int), Y.astype(int), Z.astype(int))
    z, v2 = len(vecs), sum(c * c for c in vecs[0])
    D = z * v2 / 6.0; a = V / (4 * math.pi * D)
    fit = mask & (R >= 12) & (R <= 30)
    A = np.stack([np.ones(fit.sum()), R[fit] ** 2], 1)
    (C, B), *_ = np.linalg.lstsq(A, G[fit] - a / R[fit], rcond=None)
    Ginf = G - C - B * R ** 2
    G0 = Ginf[0, 0, 0]; w = WATSON[name] / z
    resid = np.abs(G[fit] - a / R[fit] - C - B * R[fit] ** 2).max() / (a / 30)
    print("== %s: %d neighbours, cell volume %d, far coefficient %.6f ==" % (name, z, V, a))
    print("  check of the method: field at the count %.6f, Watson's value %.6f, off by %.2e (relative) -> %s"
          % (G0, w, abs(G0 - w) / w, "passes" if abs(G0 - w) / w < 1e-3 else "FAILS"))
    print("  largest misfit in the fitting window, as a share of the field at 30 steps: %.2e" % resid)
    near = mask & (R > 0) & (R < 12)
    dep = (Ginf[near] - a / R[near]) / (a / R[near])
    rr = R[near]
    out[name] = dict(V=V, vl=math.sqrt(v2), a=a, G0=G0, r=rr, dep=dep)
    for label, unit in (("cell widths", V ** (1 / 3)), ("neighbour steps", math.sqrt(v2))):
        bands = []
        for lo in (1, 2, 3):
            s = (rr / unit >= lo) & (rr / unit < lo + 1)
            bands.append((s.sum(), math.sqrt(np.mean(dep[s] ** 2)) if s.sum() else float("nan")))
        out[name][label] = [b[1] for b in bands]
        print("  P1 in %-15s bands 1-2, 2-3, 3-4: %s" % (label, ", ".join("%.4f%% (%d sites)" % (100 * d, n) for n, d in bands)))
    nn = np.isclose(rr, math.sqrt(v2))
    print("  departure at the nearest neighbours: %.3f%%" % (100 * dep[nn].mean()))
    U1 = G0 * V ** (1 / 3) / (4 * math.pi * a) / 2
    U2 = G0 * math.sqrt(v2) / (4 * math.pi * a) / 2
    out[name]["U"] = (U1, U2)
    print("  P2 energy of one count: %.5f (same cell volume), %.5f (same neighbour distance); "
          "a smooth ball of one cell's volume would hold %.5f" % (U1, U2, 3 / (20 * math.pi) * (4 * math.pi / 3) ** (1 / 3)))

print("\n== Verdict ==")
names = list(GRIDS)
def pick1(label):
    best = None
    for i in range(3):
        vals = sorted((out[n][label][i], n) for n in names)
        if vals[1][0] < 1.5 * vals[0][0]:
            return None
        if best not in (None, vals[0][1]):
            return None
        best = vals[0][1]
    return best
p1 = [pick1("cell widths"), pick1("neighbour steps")]
p1 = p1[0] if p1[0] == p1[1] else None
def pick2(i):
    vals = sorted((out[n]["U"][i], n) for n in names)
    return vals[0][1] if vals[1][0] >= 1.02 * vals[0][0] else None
p2 = [pick2(0), pick2(1)]
p2 = p2[0] if p2[0] == p2[1] else None
print("  P1 (most even spread) picks: %s" % (p1 or "none"))
print("  P2 (least energy for one count) picks: %s" % (p2 or "none"))
print("  P3: not testable (no measured near-charge fact free of a grid and of other theories)")
print("  chosen: %s" % (p1 if p1 and p1 == p2 else "none"))
