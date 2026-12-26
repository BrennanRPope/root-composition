"""The 120-cell on the dial map (DRAFT, Nov 28 2026).

Goal: see whether anything interesting sits at 120 cells, a spot on the map that is empty so far.

Section 7 glued a polygon's edges in pairs and found that the gluing forces the curvature. This file does the same one
dimension up, with the 120-cell's own cell, the dodecahedron: glue each face to the opposite face with a twist of
k x 36 degrees. Three twists close up (k = 1, 3, 5). Known (Poincare 1904; Weber-Seifert 1933; Threlfall-Seifert):
  k = 1  Poincare's dodecahedral space: edges meet 3 at a time -> dihedral 120 deg -> spherical; its unwrapping is
         the 120-cell (120 copies of the cell tile the 3-sphere)
  k = 3  Seifert-Weber space: edges meet 5 at a time -> dihedral 72 deg -> hyperbolic
  k = 5  real projective 3-space: edges meet 2 at a time -> dihedral 180 deg -> a hemisphere of the 3-sphere
Run: python3 cell120.py   (writes cell120_output.txt, cell120_results.json)
"""
import itertools
import json
import os
import time

import numpy as np
from scipy.spatial import ConvexHull

import facedial as FD
from wythoff import roots_for, chamber_corners, orbit

HERE = os.path.dirname(os.path.abspath(__file__))
PHI = (1 + 5 ** 0.5) / 2
OUT, RES = [], {}
t0 = time.time()


def check(cid, desc, ok, detail=""):
    OUT.append(f"[{'PASS' if ok else 'FAIL'}] {cid}: {desc}" + (f"  ({detail})" if detail else ""))
    RES[cid] = {"desc": desc, "ok": bool(ok), "detail": detail}


# ================================================================ integer Smith normal form (invariant factors)
def invariant_factors(A):
    A = [list(map(int, r)) for r in A]
    m, n = len(A), len(A[0]) if A else 0
    out = []
    r0 = 0
    while r0 < min(m, n):
        nz = [(abs(A[i][j]), i, j) for i in range(r0, m) for j in range(r0, n) if A[i][j] != 0]
        if not nz:
            break
        _, pi, pj = min(nz)
        A[r0], A[pi] = A[pi], A[r0]
        for row in A:
            row[r0], row[pj] = row[pj], row[r0]
        while True:
            changed = False
            p = A[r0][r0]
            for i in range(r0 + 1, m):
                q = A[i][r0] // p
                if q:
                    A[i] = [a - q * b for a, b in zip(A[i], A[r0])]
                if A[i][r0] != 0:
                    A[r0], A[i] = A[i], A[r0]; changed = True; break
            if changed:
                continue
            for j in range(r0 + 1, n):
                q = A[r0][j] // p
                if q:
                    for row in A:
                        row[j] -= q * row[r0]
                if A[r0][j] != 0:
                    for row in A:
                        row[r0], row[j] = row[j], row[r0]
                    changed = True; break
            if changed:
                continue
            bad = [(i, j) for i in range(r0 + 1, m) for j in range(r0 + 1, n) if A[i][j] % p]
            if bad:
                i, _ = bad[0]
                A[r0] = [a + b for a, b in zip(A[r0], A[i])]
                continue
            break
        out.append(abs(A[r0][r0]))
        r0 += 1
    return out


# ================================================================ part A: the 120-cell itself
def build_120cell():
    R = roots_for("H4"); C = chamber_corners(R)
    V = orbit(R, C[0])                         # 600 vertices
    D = V @ V.T
    np.fill_diagonal(D, -2)
    cmax = D.max()
    E = [(i, j) for i, j in zip(*np.where(D > cmax - 1e-9)) if i < j]
    centres = orbit(R, C[3])                   # 120 cell centres
    cells = [np.argsort(-(V @ c))[:20] for c in centres]
    fcent = orbit(R, C[2])                     # 720 face centres
    faces = [np.argsort(-(V @ f))[:5] for f in fcent]
    return dict(R=R, C=C, V=V, E=E, centres=centres, cells=cells, faces=faces,
                counts=[len(orbit(R, C[k])) for k in range(4)])


def sphere_angle(at, a, b):
    """Angle at point `at` (unit, on S^3) between geodesics toward points a and b."""
    ta = a - (a @ at) * at; tb = b - (b @ at) * at
    return np.arccos(np.clip(ta @ tb / np.linalg.norm(ta) / np.linalg.norm(tb), -1, 1))


# ================================================================ part B: gluing a dodecahedron
def dodeca():
    V = np.asarray(FD.dodecahedron(), float)
    V /= np.linalg.norm(V[0])
    hull = ConvexHull(V)
    normals, faces = [], []
    for eq in hull.equations:
        n = eq[:3]
        if any(np.allclose(n, m, atol=1e-8) for m in normals):
            continue
        normals.append(n)
        idx = [i for i in range(len(V)) if abs(V[i] @ n + eq[3]) < 1e-8]
        c = V[idx].mean(0)
        u = V[idx[0]] - c; u /= np.linalg.norm(u); w = np.cross(n, u)
        ang = np.arctan2((V[idx] - c) @ w, (V[idx] - c) @ u)
        faces.append([idx[i] for i in np.argsort(ang)])      # counter-clockwise seen from outside
    return V, np.array(normals), faces


def rot(n, t):
    n = n / np.linalg.norm(n)
    K = np.array([[0, -n[2], n[1]], [n[2], 0, -n[0]], [-n[1], n[0], 0]])
    return np.eye(3) + np.sin(t) * K + (1 - np.cos(t)) * K @ K


class UF:
    def __init__(s, n): s.p = list(range(n))
    def f(s, x):
        while s.p[x] != x:
            s.p[x] = s.p[s.p[x]]; x = s.p[x]
        return x
    def u(s, a, b): s.p[s.f(a)] = s.f(b)


def glue(k):
    """Glue each face to the opposite face: rotate by k*36 degrees about the axis, then reflect across the mid-plane."""
    V, N, F = dodeca()
    nV = len(V)
    edges = sorted({tuple(sorted((f[i], f[(i + 1) % 5]))) for f in F for i in range(5)})
    eidx = {e: i for i, e in enumerate(edges)}
    ufv, ufe = UF(nV), UF(len(edges))
    esign = {}                                  # directed edge -> (class rep orientation bookkeeping later)
    pairs = []
    vmaps = []
    for a in range(len(F)):
        b = [j for j in range(len(F)) if np.allclose(N[j], -N[a], atol=1e-8)][0]
        if a > b:
            continue
        n = N[a]
        M = (np.eye(3) - 2 * np.outer(n, n)) @ rot(n, k * np.pi / 5)
        img = {}
        for v in F[a]:
            w = M @ V[v]
            j = int(np.argmin(np.linalg.norm(V - w, axis=1)))
            assert np.linalg.norm(V[j] - w) < 1e-8 and j in F[b], "twist does not land on vertices"
            img[v] = j
        pairs.append((a, b)); vmaps.append(img)
        for v, w in img.items():
            ufv.u(v, w)
    # directed edge gluing: (v1,v2) on face a  ~  (img v1, img v2) on face b
    # edge classes with orientation: union-find on directed edges (2 per edge), identifying (x,y)~(X,Y) and (y,x)~(Y,X)
    dir_id = {}
    for (u, w) in edges:
        dir_id[(u, w)] = len(dir_id); dir_id[(w, u)] = len(dir_id)
    ufd = UF(len(dir_id))
    for (a, b), img in zip(pairs, vmaps):
        f = F[a]
        for i in range(5):
            x, y = f[i], f[(i + 1) % 5]
            X, Y = img[x], img[y]
            ufd.u(dir_id[(x, y)], dir_id[(X, Y)]); ufd.u(dir_id[(y, x)], dir_id[(Y, X)])
    # each undirected edge class = pair of directed classes
    dcls = {}
    for d, i in dir_id.items():
        dcls.setdefault(ufd.f(i), []).append(d)
    classes = []
    seen = set()
    for rep, ds in dcls.items():
        if rep in seen:
            continue
        rev = ufd.f(dir_id[(ds[0][1], ds[0][0])])
        assert rev != rep, "an edge is glued to itself reversed"
        seen |= {rep, rev}
        classes.append((rep, rev))
    cls_of = {}
    for ci, (rep, rev) in enumerate(classes):
        cls_of[rep] = (ci, 1); cls_of[rev] = (ci, -1)
    nE = len(classes)
    vclass = sorted({ufv.f(v) for v in range(nV)})
    nVc = len(vclass)
    sizes = sorted(len(ds) for rep, ds in dcls.items() if cls_of[rep][1] == 1)
    # boundary maps
    d1 = np.zeros((nVc, nE), int)
    for ci, (rep, rev) in enumerate(classes):
        (x, y) = dcls[rep][0]
        d1[vclass.index(ufv.f(y)), ci] += 1; d1[vclass.index(ufv.f(x)), ci] -= 1

    def bd(face):
        vec = np.zeros(nE, int)
        for i in range(5):
            x, y = face[i], face[(i + 1) % 5]
            ci, s = cls_of[ufd.f(dir_id[(x, y)])]
            vec[ci] += s
        return vec
    d2 = np.array([bd(F[a]) for a, b in pairs]).T          # nE x 6
    orientable = all(np.array_equal(bd(F[b]), -bd(F[a])) for a, b in pairs)
    assert not np.any(d1 @ d2)
    rank_d1 = np.linalg.matrix_rank(d1)
    inv = invariant_factors(d2.tolist())
    free = (nE - rank_d1) - len([x for x in inv if x])
    torsion = [x for x in inv if x > 1]
    chi = nVc - nE + len(pairs) - 1
    return dict(k=k, V=nVc, E=nE, F=len(pairs), chi=chi, edge_class_sizes=sizes, orientable=orientable,
                H1_free=free, H1_torsion=torsion, dihedral_needed=360 / sizes[0] if len(set(sizes)) == 1 else None)


def face_angle_for_dihedral(theta_deg):
    """Regular dodecahedron (3 faces per corner): cos(dihedral) = c / (1 + c), c = cos(face angle). Invert."""
    ct = np.cos(np.radians(theta_deg))
    return np.degrees(np.arccos(ct / (1 - ct)))


# ================================================================ part C: the group that does the wrapping
def binary_icosahedral():
    U = []
    for i in range(4):
        for s in (1, -1):
            e = np.zeros(4); e[i] = s; U.append(e)
    for s in itertools.product((0.5, -0.5), repeat=4):
        U.append(np.array(s))
    base = [PHI / 2, 0.5, 1 / (2 * PHI), 0.0]
    even = [p for p in itertools.permutations(range(4))
            if sum(1 for i in range(4) for j in range(i + 1, 4) if p[i] > p[j]) % 2 == 0]
    for p in even:
        for s in itertools.product((1, -1), repeat=3):
            x = np.array(base) * np.array(list(s) + [1])
            y = np.zeros(4); y[list(p)] = x
            U.append(y)
    Q = np.unique(np.round(np.array(U), 12), axis=0)
    return Q


def qmul(a, b):
    a1, b1, c1, d1 = a; a2, b2, c2, d2 = b
    return np.array([a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2, a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2,
                     a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2, a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2])


if __name__ == "__main__":
    # ---------------- A
    P = build_120cell()
    V, E = P["V"], P["E"]
    deg = np.bincount(np.array(E).ravel(), minlength=len(V))
    check("C1", "the H4 kaleidoscope's four corner orbits are the 120-cell's vertices, edges, faces and cells",
          P["counts"] == [600, 1200, 720, 120] and len(E) == 1200 and set(deg) == {4},
          f"orbits {P['counts']}; 1200 edges, every vertex on 4")
    chi4 = 600 - 1200 + 720 - 120
    cell_sets = [set(c) for c in P["cells"]]
    edge_cells = [sum(1 for s in cell_sets if i in s and j in s) for i, j in E]
    face_cells = [sum(1 for s in cell_sets if set(f) <= s) for f in P["faces"]]
    check("C2", "each edge lies in exactly 3 cells and each face in 2; the surface (a 3-sphere) has chi = 0",
          set(edge_cells) == {3} and set(face_cells) == {2} and chi4 == 0,
          f"cells per edge {sorted(set(edge_cells))}, per face {sorted(set(face_cells))}; 600-1200+720-120 = {chi4}")
    # spherical angles of one cell, measured on the 3-sphere
    c0 = P["cells"][0]
    f0 = [f for f in P["faces"] if set(f) <= set(c0)][0]
    # order pentagon by adjacency instead (robust): walk neighbours
    ESET = set((int(a), int(b)) for a, b in E)
    adj = {i: [j for j in f0 if j != i and (min(i, j), max(i, j)) in ESET] for i in f0}
    a0 = f0[0]; ring = [a0, adj[a0][0]]
    while len(ring) < 5:
        ring.append([j for j in adj[ring[-1]] if j != ring[-2]][0])
    alpha = np.degrees(sphere_angle(V[ring[0]], V[ring[1]], V[ring[-1]]))
    # dihedral angle of the cell along one of its edges, on the sphere: angle between the two face directions
    i, j = ring[0], ring[1]
    fpair = [f for f in P["faces"] if set(f) <= set(c0) and i in f and j in f]
    m = (V[i] + V[j]); m /= np.linalg.norm(m)
    e = V[j] - V[i]; e -= (e @ m) * m; e /= np.linalg.norm(e)

    def tdir(f):
        c = V[f].mean(0); c /= np.linalg.norm(c)
        t = c - (c @ m) * m - (c @ e) * e
        return t / np.linalg.norm(t)
    dih = np.degrees(np.arccos(np.clip(tdir(fpair[0]) @ tdir(fpair[1]), -1, 1)))
    check("C3", "each cell, measured on the 3-sphere, is a regular dodecahedron with 109.47 deg corners and 120 deg "
          "dihedral angles (cos = -1/3 and -1/2)",
          abs(np.cos(np.radians(alpha)) + 1 / 3) < 1e-9 and abs(dih - 120) < 1e-7,
          f"face corner {alpha:.4f} deg, dihedral {dih:.6f} deg")
    RES["C3"].update(alpha=alpha, dihedral=dih)

    # ---------------- B
    G = {k: glue(k) for k in (1, 3, 5)}
    names = {1: "Poincare dodecahedral space", 3: "Seifert-Weber space", 5: "real projective 3-space"}
    rows = []
    for k, g in G.items():
        rows.append(f"k={k} ({names[k]}): {g['V']} corner classes, {g['E']} edge classes of size "
                    f"{g['edge_class_sizes'][0]}, chi = {g['chi']}, orientable = {g['orientable']}, "
                    f"H1 = Z^{g['H1_free']} + {g['H1_torsion'] or 'nothing'}")
    ok = (all(g["chi"] == 0 and g["orientable"] for g in G.values())
          and [len(set(g["edge_class_sizes"])) for g in G.values()] == [1, 1, 1]
          and [g["edge_class_sizes"][0] for g in G.values()] == [3, 5, 2]
          and [g["V"] for g in G.values()] == [5, 1, 10])
    check("D1", "the three twists close up into closed 3-spaces: edges meet 3, 5 and 2 at a time, chi = 0", ok,
          "; ".join(rows))
    ok = (G[1]["H1_free"] == 0 and G[1]["H1_torsion"] == [] and G[3]["H1_free"] == 0 and
          sorted(G[3]["H1_torsion"]) == [5, 5, 5] and G[5]["H1_free"] == 0 and G[5]["H1_torsion"] == [2])
    check("D2", "holes-and-twists count (first homology): Poincare's space has none (it fools homology into seeing a "
          "3-sphere), Seifert-Weber has (Z/5)^3, projective space Z/2", ok,
          "; ".join(f"k={k}: Z^{g['H1_free']} x {g['H1_torsion']}" for k, g in G.items()))
    need = {k: face_angle_for_dihedral(360 / G[k]["edge_class_sizes"][0]) for k in G}
    flat_alpha = 108.0
    geom = {k: ("spherical" if need[k] > flat_alpha + 1e-9 else "hyperbolic" if need[k] < flat_alpha - 1e-9 else "flat")
            for k in G}
    ok = (geom == {1: "spherical", 3: "hyperbolic", 5: "spherical"} and abs(need[1] - alpha) < 1e-7
          and abs(need[5] - 120) < 1e-9)
    flat_dih = np.degrees(np.arccos(np.cos(np.radians(108)) / (1 + np.cos(np.radians(108)))))
    check("D3", "the gluing forces the geometry: corners of 109.47 deg (spherical, the 120-cell's own cell), 63.43 deg "
          "(hyperbolic), 120 deg (a hemisphere); no gluing is flat since the flat dihedral 116.57 deg is not 360/m",
          ok and all(abs(360 / m - flat_dih) > 1 for m in range(2, 8)),
          "; ".join(f"k={k}: needs dihedral {360 / G[k]['edge_class_sizes'][0]:.0f} deg -> face corner "
                    f"{need[k]:.2f} deg, {geom[k]}" for k in G) + f"; flat dihedral {flat_dih:.2f} deg")
    RES["D3"].update(need=need, flat_dihedral=flat_dih)
    RES["gluings"] = {k: {kk: (vv if not isinstance(vv, np.generic) else vv.item()) for kk, vv in g.items()}
                      for k, g in G.items()}

    # ---------------- the ladder {5,3,m}: dodecahedra meeting m around each edge
    ladder = []
    for mm in range(2, 7):
        th = 360 / mm
        ct = np.cos(np.radians(th))
        c = ct / (1 - ct)
        al = float(np.degrees(np.arccos(np.clip(c, -1, 1))))
        g = "spherical" if al > 108 + 1e-9 else ("ideal hyperbolic (corners at infinity)" if al < 1e-6 else "hyperbolic")
        ladder.append(dict(m=mm, dihedral=th, face_corner=al, geometry=g, single_cell_possible=(30 % mm == 0 and al > 1e-6)))
    ok = ([l["geometry"] for l in ladder] == ["spherical", "spherical", "hyperbolic", "hyperbolic",
                                                 "ideal hyperbolic (corners at infinity)"]
          and [l["single_cell_possible"] for l in ladder] == [True, True, False, True, False])
    check("D4", "a ladder of dodecahedron sizes: m = 2 (hemisphere), 3 (the 120-cell), 4 and 5 (hyperbolic), 6 (corners "
          "at infinity); the flat point (m = 3.09) is not a whole number, and m = 4 cannot close from one dodecahedron "
          "(30 edges do not split into 4s)", ok,
          "; ".join(f"m={l['m']}: dihedral {l['dihedral']:.0f}, corner {l['face_corner']:.2f}, {l['geometry']}" for l in ladder))
    RES["D4"]["ladder"] = ladder

    # ---------------- C
    Q = binary_icosahedral()
    keys = {tuple(np.round(q, 9)) for q in Q}
    closed = all(tuple(np.round(qmul(a, b), 9)) in keys for a in Q for b in Q)
    check("W1", "the 120 unit quaternions (binary icosahedral group) are closed under multiplication: a group of order 120",
          len(Q) == 120 and closed, f"{len(Q)} elements")
    # they are the cell centres of a 120-cell: nearest neighbours of 1 are 12 at 36 degrees -> Voronoi cell a dodecahedron
    one = np.array([1.0, 0, 0, 0])
    angs = np.degrees(np.arccos(np.clip(Q @ one, -1, 1)))
    nn = np.sort(angs)[1:13]
    # left multiplication by a nearest neighbour moves every point by 36 deg (a Clifford screw): translate + twist 36 deg
    q = Q[np.argsort(angs)[1]]
    X = np.random.default_rng(0).normal(size=(2000, 4)); X /= np.linalg.norm(X, axis=1, keepdims=True)
    moved = np.degrees(np.arccos(np.clip(np.einsum("ij,ij->i", np.array([qmul(q, x) for x in X]), X), -1, 1)))
    # frees: no element but 1 fixes a point
    free_action = all(np.allclose(g, one) or not np.isclose(g[0], 1) for g in Q)
    check("W2", "the group's 12 nearest elements to 1 sit at 36 deg (so one cell is a dodecahedron), and each moves every "
          "point of the 3-sphere by exactly 36 deg with no fixed points: the k = 1 twist, so the 120 cells wrap to one",
          np.allclose(nn, 36) and np.ptp(moved) < 1e-7 and abs(moved.mean() - 36) < 1e-7 and free_action,
          f"neighbour angles {nn.min():.4f}..{nn.max():.4f}; displacement {moved.min():.6f}..{moved.max():.6f} deg")

    n_ok = sum(v["ok"] for k, v in RES.items() if isinstance(v, dict) and "ok" in v)
    n_all = sum(1 for k, v in RES.items() if isinstance(v, dict) and "ok" in v)
    OUT.append(f"\n{n_ok}/{n_all} pass in {time.time() - t0:.0f} s")
    txt = "\n".join(OUT)
    print(txt)
    open(os.path.join(HERE, "cell120_output.txt"), "w").write(txt + "\n")
    json.dump(RES, open(os.path.join(HERE, "cell120_results.json"), "w"), indent=1, default=str)
