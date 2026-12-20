"""Round 45: the three generations as the three slots of round 44's nine-part numbers. The clock Z (slot n turned by n
third-turns) and the shift X (each slot to the next) act on the slots. Which mass table do they give, with nothing
chosen? Fixed before computing: (1) tables kept by the symmetries alone; (2) the table built from the generators and
their undos, X + X^2 + Z + Z^2, with the weights every symmetry of rung 2 that permutes the generators must keep;
(3) the two-step words; (4) all eight words. Each table's levels are read as square roots of masses (Koide's reading,
as in rounds 33 to 41); its phase comes from the traceless part, and the stay (the multiple of 1) is set as noted."""
import itertools, math
import numpy as np

w = np.exp(2j * np.pi / 3)
Z = np.diag([1, w, w * w]); X = np.roll(np.eye(3), 1, axis=0); I3 = np.eye(3)
D = lambda A: A.conj().T
F = np.array([[w ** (j * k) for k in range(3)] for j in range(3)])
LEPTON = (0.51099895, 105.6583755, 1776.86)


def phase(H):
    e = np.linalg.eigvalsh(H); e = e - e.mean()
    b2 = (e ** 2).sum() / 6
    return math.degrees(math.acos(max(-1, min(1, np.prod(e) / (2 * b2 ** 1.5))))) / 3


def basis_dim(cond):
    """Dimension of the 3x3 tables M with cond(M) = 0 (real-linear count over the 18 real parts)."""
    rows = []
    for k in range(18):
        E = np.zeros(9, complex); E[k % 9] = 1 if k < 9 else 1j
        rows.append(np.concatenate([cond(E.reshape(3, 3)).real.ravel(), cond(E.reshape(3, 3)).imag.ravel()]))
    return 18 - np.linalg.matrix_rank(np.array(rows).T)


print("== 1. Symmetry alone (Schur) ==")
print("tables kept by the shift (cycle of generations):", basis_dim(lambda M: X @ M - M @ X), "real numbers (circulants;",
      "Hermitian ones carry 3: Koide's a, |b|, phase)")
print("tables kept by the clock:", basis_dim(lambda M: Z @ M - M @ Z), "real numbers (diagonal: any three masses)")
print("tables kept by both:", basis_dim(lambda M: np.concatenate([X @ M - M @ X, Z @ M - M @ Z])), "real numbers (a multiple of 1: one mass)")

print("\n== 2. The generators and their undos ==")
sl23 = [m for m in itertools.product(range(3), repeat=4) if (m[0] * m[3] - m[1] * m[2]) % 3 == 1]
gens = {(1, 0), (2, 0), (0, 1), (0, 2)}                     # exponents (a, b) of Z^a X^b: Z, Z^2, X, X^2
def act(m, p):
    return ((m[0] * p[0] + m[1] * p[1]) % 3, (m[2] * p[0] + m[3] * p[1]) % 3)
stab = [m for m in sl23 if {act(m, p) for p in gens} == gens]
print("symmetries of rung 2 that map the generators to generators:", len(stab), "(the Fourier turn and its powers)")
print("F Z = X^2 F:", np.allclose(F @ Z, X @ X @ F), " F X = Z F:", np.allclose(F @ X, Z @ F))
T = X + X @ X + Z + Z @ Z
print("T = X + X^2 + Z + Z^2 =\n", np.round(T.real).astype(int), "\nkept by F:", np.allclose(F @ T, T @ F))
for t in (0.5, 2):
    Tt = X + X @ X + t * (Z + Z @ Z)
    print(f"  weight {t} on the clock: kept by F: {np.allclose(F @ Tt, Tt @ F)}, phase {phase(Tt):.4f} deg")
e = np.sort(np.linalg.eigvalsh(T))
print("levels of T:", np.round(e, 6), "(-2, 1 - sqrt3, 1 + sqrt3); phase", round(phase(T), 6), "deg")
print("stay s: Koide 2/3 needs s^2 = 4; the least stay keeping every level >= 0 is", -e[0])
lv = e + 2
m = np.sort(lv ** 2)
print("levels with stay 2:", np.round(lv, 6), " = 0, 3 - sqrt3, 3 + sqrt3 (round 35's 15 deg tables)")
print("masses heaviest/middle:", round(m[2] / m[1], 4), " leptons:", round(LEPTON[2] / LEPTON[1], 4),
      " lightest:", round(m[0], 6), " electron/muon:", round(LEPTON[0] / LEPTON[1], 6))
Q = (lv ** 2).sum() / lv.sum() ** 2
print("Koide quotient:", round(Q, 6))

print("\n== 3. Two-step words and all eight words ==")
def favg(H):
    return sum(np.linalg.matrix_power(F, k) @ H @ np.linalg.matrix_power(np.linalg.inv(F), k) for k in range(4))
B = favg(X @ Z + D(X @ Z))
print("two-step table (F-averaged XZ + its undo): phase", round(phase(B), 4), "deg; commutes with T:", np.allclose(B @ T, T @ B))
Wd = lambda a, b: w ** (a * b) * np.linalg.matrix_power(Z, a) @ np.linalg.matrix_power(X, b)   # W(a,b)' = W(-a,-b)
assert all(np.allclose(D(Wd(a, b)), Wd((-a) % 3, (-b) % 3)) for a in range(3) for b in range(3))
W8 = sum(Wd(a, b) for a in range(3) for b in range(3) if (a, b) != (0, 0))
print("all eight words (all eight alike): levels", np.round(np.sort(np.linalg.eigvalsh(W8)), 4),
      "-> two equal masses")
lep = np.sqrt(LEPTON); e0 = lep - lep.mean()
target = phase(np.diag(e0))
print("leptons' phase:", round(target, 4), "deg")
print("\n== 4. What the leptons' phase would need ==")
print("phase 15 deg at weight 1 (the only weight F keeps); weight t and 1/t give the same phase:",
      [round(phase(X + X @ X + t * (Z + Z @ Z)), 4) for t in (0.25, 0.5, 0.75, 1, 2, 4)])
lo, hi = 0.5, 1.0
for _ in range(60):
    mid = (lo + hi) / 2
    (lo, hi) = (mid, hi) if phase(X + X @ X + mid * (Z + Z @ Z)) < target else (lo, mid)
print("clock weight for the leptons' phase: t = %.5f (or 1/t = %.5f); t = 1/2 gives 12.13 deg" % (lo, 1 / lo))
lo, hi = 0.0, 0.3
for _ in range(60):
    mid = (lo + hi) / 2
    (lo, hi) = (mid, hi) if phase(2 * T + mid * B) > target else (lo, mid)
print("mixing the two-step table at weight t = %.5f (no whole-number or simple fraction) gives the leptons' phase" % lo)
