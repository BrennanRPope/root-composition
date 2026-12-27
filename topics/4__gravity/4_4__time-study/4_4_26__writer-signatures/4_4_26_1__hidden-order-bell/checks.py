# Can a hidden writer beat Bell's bound while its order stays unseen? (4.4.26.1)
# The lead from 4.4.26: the scalar law commutes, so a writer of its log hides its order, and a local writer that hides
# its order is held to Bell's bound |CHSH| <= 2 (C56). Here we test the three ways out that are left:
#   H1 a hidden signal faster than light but of finite speed (the writer writes one side, then the other);
#   H2 the quantum way: stop commuting inside a site, keep commuting across sites (microcausality);
#   H3 and H4 "writing the future": the hidden state already knows the detector settings (measurement dependence,
#      the superdeterminism route). H3 measures how much it must know; H4 asks whether the law's own log puts that
#      knowledge there.
# The law: a o_k b = a + b + k*a*b; element a on dial k is y = m x + b with slope m = 1 + k*a. Off the wall the slopes
# multiply, so the log's write L_i(t+1) = L_{i-1}(t) o undo(L_i(t-1)) o L_{i+1}(t) is, on slopes,
# m_i(t+1) = m_{i-1}(t) * m_i(t-1)^-1 * m_{i+1}(t).
#   H5 to H7, the edges of the no-signalling rule: can anyone read the probability cloud's shape, or
#      the way it leans, before it settles? H5 any local operation, H6 weak values (the future's lean seen in
#      hindsight), H7 how far ahead a local reader of the law's log can see.
# H1 and H2 are floating point (Monte Carlo and 4x4 matrices); H3 is a convex optimisation; H4 is exact (ranks over
# prime fields) with a direct run of the law mod p as a cross-check.
import json, math, itertools
import numpy as np

rng = np.random.default_rng(20261201)
R = {}
def chk(name, ok, info, **nums):
    R[name.split()[0]] = {"pass": bool(ok), "check": name, "info": info, **nums}
    print(("PASS " if ok else "FAIL ") + name + "  " + info)

# CHSH angles (in a plane): a0 = 0, a1 = 90 deg, b0 = 45 deg, b1 = -45 deg. Singlet: E(a, b) = -cos(a - b).
ANG_A = [0.0, math.pi / 2]; ANG_B = [math.pi / 4, -math.pi / 4]
def unit(th): return np.array([math.cos(th), math.sin(th), 0.0])
def chsh(E): return E[0][0] + E[0][1] + E[1][0] - E[1][1]

# ------------------------------------------------------------------ H1: a hidden signal of finite speed
# Toner and Bacon 2003: shared random unit vectors l1, l2; A = -sgn(a.l1); one bit c = sgn(a.l1) sgn(a.l2) goes to B;
# B = sgn(b.(l1 + c l2)). This gives the singlet exactly, E = -a.b. The bit has to travel. Give it a finite speed v
# (in the writer's own frame). The two measurements are a distance D apart and the later one comes a time dt after the
# earlier; the bit arrives in time only if D <= v * dt. When it doesn't, B has only the shared vectors and answers
# B = sgn(b.l1), the best a local writer can do on these angles (|CHSH| = 2). So the writer's speed shows: push the
# detectors apart (or make them more simultaneous) and the correlation falls from 2 sqrt 2 to 2.
def sphere(n):
    x = rng.normal(size=(n, 3)); return x / np.linalg.norm(x, axis=1, keepdims=True)
def tb_E(a, b, n, reached):
    l1, l2 = sphere(n), sphere(n)
    s1 = np.sign(l1 @ a); A = -s1
    c = s1 * np.sign(l2 @ a)
    B = np.where(reached, np.sign((l1 + c[:, None] * l2) @ b), np.sign(l1 @ b))
    return float(np.mean(A * B)), A, B
NRUN = 200000
ratios = np.linspace(0.0, 3.0, 13)      # D / (v * T), with dt uniform on [0, T]
curve = []
for r in ratios:
    E = [[0, 0], [0, 0]]
    for i, a in enumerate(ANG_A):
        for j, b in enumerate(ANG_B):
            dt = rng.uniform(0, 1, size=NRUN)
            E[i][j] = tb_E(unit(a), unit(b), NRUN, r <= dt)[0]
    curve.append(abs(chsh(E)))
reach_all, reach_none = curve[0], curve[-1]
pred = [2 * math.sqrt(2) * max(0.0, 1 - r) + 2 * min(1.0, r) for r in ratios]
dev = max(abs(c - p) for c, p in zip(curve, pred))
chk("H1 a finite-speed hidden writer shows its speed",
    abs(reach_all - 2 * math.sqrt(2)) < 0.02 and abs(reach_none - 2) < 0.02 and dev < 0.03,
    f"|CHSH| = {reach_all:.3f} when the bit always arrives, {reach_none:.3f} when it never does; between, it follows "
    f"2*sqrt2*P(reach) + 2*(1-P) within {dev:.3f}. Experiments see no fall: the influence would have to be at least "
    f"~10^4 c in the frames tested (Salart et al. 2008, Yin et al. 2013), and Bancal et al. 2012 proved any finite "
    f"speed lets four parties signal, so the order would show",
    ratios=[float(x) for x in ratios], chsh_curve=[float(x) for x in curve])

# ------------------------------------------------------------------ H2: the quantum way, commute across, not within
# Elements of the matrix law at two different sites act on different factors (X (x) I and I (x) Y), so they commute
# and the order of the two readings is gauge; at one site they don't commute (4.4.26 matrix_order_shows), and that
# is where the order shows. No hidden writer: the singlet itself reaches Tsirelson's 2 sqrt 2.
I2 = np.eye(2); Xp = np.array([[0, 1], [1, 0]], float); Zp = np.array([[1, 0], [0, -1]], float)
def obs(th): return math.cos(th) * Zp + math.sin(th) * Xp
psi = np.array([0, 1, -1, 0], float) / math.sqrt(2)                  # singlet
def proj(Ob, s): return (np.eye(2) + s * Ob) / 2
Eq = [[float(psi @ np.kron(obs(a), obs(b)) @ psi) for b in ANG_B] for a in ANG_A]
S_q = chsh(Eq)
# order across sites: read A then B, or B then A
def joint(first, second):
    out = {}
    for s1 in (1, -1):
        for s2 in (1, -1):
            v = second(s2) @ first(s1) @ psi; out[(s1, s2)] = float(v @ v)
    return out
pa = lambda s: np.kron(proj(obs(ANG_A[0]), s), I2); pb = lambda s: np.kron(I2, proj(obs(ANG_B[0]), s))
AB = joint(pa, pb); BA = {(s1, s2): v for (s2, s1), v in joint(pb, pa).items()}
across = max(abs(AB[key] - BA[key]) for key in AB)
# order within one site: read a0 then a1, or a1 then a0, on the state |0> (any state not an eigenstate shows it)
st = np.array([1.0, 0.0])
def seq(O1, O2):
    return {(s1, s2): float(np.linalg.norm(proj(O2, s2) @ proj(O1, s1) @ st) ** 2) for s1 in (1, -1) for s2 in (1, -1)}
o01 = seq(obs(ANG_A[0]), obs(ANG_A[1])); o10 = seq(obs(ANG_A[1]), obs(ANG_A[0]))
p_a0_plus_first = o01[(1, 1)] + o01[(1, -1)]; p_a0_plus_second = o10[(1, 1)] + o10[(-1, 1)]
within = abs(p_a0_plus_first - p_a0_plus_second)
comm = float(np.abs(np.kron(obs(ANG_A[0]), I2) @ np.kron(I2, obs(ANG_B[0]))
                    - np.kron(I2, obs(ANG_B[0])) @ np.kron(obs(ANG_A[0]), I2)).max())
chk("H2 the quantum way keeps order hidden across sites and shows it within one",
    abs(abs(S_q) - 2 * math.sqrt(2)) < 1e-12 and across < 1e-12 and comm < 1e-12 and within > 0.4,
    f"|CHSH| = {abs(S_q):.6f} (Tsirelson 2 sqrt 2); readings at two sites commute (largest entry of the commutator "
    f"{comm:.0e}) and give the same joint odds in either order (difference {across:.0e}); at one site, P(a0 = +1) is "
    f"{p_a0_plus_first:.2f} read first and {p_a0_plus_second:.2f} read after a1",
    chsh_quantum=abs(S_q), within_site_shift=within)

# ------------------------------------------------------------------ H3: how much must the hidden state know the settings?
# A local deterministic writer: the hidden state lam fixes all four answers (A0, A1, B0, B1), 16 strategies. If lam is
# allowed to depend on the settings (x, y), any CHSH up to 4 is reachable. The price is the mutual information
# I(lam; x, y). Minimising it at a given CHSH is a rate-distortion problem; Blahut-Arimoto solves it exactly (convex).
# Hall 2010 and 2011 worked out such minimum costs; this is the CHSH version on these four settings.
strats = list(itertools.product((1, -1), repeat=4))             # (A0, A1, B0, B1)
settings = [(0, 0), (0, 1), (1, 0), (1, 1)]
Cmat = np.array([[(-1 if (x, y) == (1, 1) else 1) * s[x] * s[2 + y] for s in strats] for (x, y) in settings], float)
def blahut(beta, iters=4000):
    r = np.full(16, 1 / 16)
    for _ in range(iters):
        q = r[None, :] * np.exp(beta * Cmat); q /= q.sum(axis=1, keepdims=True)
        r = q.mean(axis=0)
    ratio = np.divide(q, r[None, :], out=np.ones_like(q), where=q > 0)
    Ival = float(np.sum(0.25 * q * np.log2(ratio)))
    S = float(4 * np.mean(np.sum(q * Cmat, axis=1)))
    return S, Ival, q
betas = np.concatenate([np.linspace(0, 1, 41), np.linspace(1.05, 8, 60)])
rd = [blahut(b)[:2] for b in betas]
rd.sort()
Ss = np.array([s for s, _ in rd]); Is = np.array([i for _, i in rd])
I_at_q = float(np.interp(2 * math.sqrt(2), Ss, Is))
I_at_2 = float(np.interp(2.0, Ss, Is))
I_at_4 = float(Is[-1]); S_top = float(Ss[-1])
chk("H3 writing the future: what the hidden state must know to reach the quantum odds",
    I_at_2 < 5e-3 and 0.01 < I_at_q < 1.0 and S_top > 3.9,
    f"free to cost nothing up to |CHSH| = 2 (I = {I_at_2:.1e} bits); Tsirelson's 2 sqrt 2 needs I(lam; settings) = "
    f"{I_at_q:.4f} bits; {S_top:.2f} needs {I_at_4:.3f} bits. Small, but not zero: the source's hidden state has to "
    f"carry a share of the detectors' later choices",
    rd_S=[float(x) for x in Ss], rd_I=[float(x) for x in Is], I_at_tsirelson=I_at_q)

# ------------------------------------------------------------------ H4: does the law's own log write the future?
# On slopes the log is m_i(t+1) = m_{i-1}(t) m_i(t-1)^-1 m_{i+1}(t) in the cyclic group Z_p^* ~ Z_(p-1). Taking
# exponents, every cell is a fixed linear combination (mod p-1) of the two starting rows. Start uniformly at random
# (a typical start, every off-wall start equally likely). Then any set of cells is uniform on the image of its linear
# map, and for squarefree p-1 the mutual information between two sets of cells is exactly
#   I = sum over primes q | p-1 of log2(q) * (rank_q(F) + rank_q(G) - rank_q(F;G)),
# ranks taken mod q. The source's hidden state is a whole block of cells, two rows deep (all a local writer could
# hold); the settings are cells at two far detectors, chosen after the source has emitted and spacelike to it.
def coeffs(N, T):
    # E[t][i] = coefficient vector (length 2N) of cell i at row t over the starting rows 0 and 1
    E = [np.zeros((N, 2 * N), dtype=np.int64) for _ in range(T + 1)]
    for i in range(N): E[0][i, i] = 1; E[1][i, N + i] = 1
    for t in range(1, T):
        E[t + 1] = np.roll(E[t], 1, axis=0) - E[t - 1] + np.roll(E[t], -1, axis=0)
    return E
def rank_mod(M, q):
    M = (np.array(M, dtype=np.int64) % q).copy(); r = 0; rows, cols = M.shape
    for c in range(cols):
        piv = next((i for i in range(r, rows) if M[i, c] % q), None)
        if piv is None: continue
        M[[r, piv]] = M[[piv, r]]; M[r] = M[r] * pow(int(M[r, c]), q - 2, q) % q
        for i in range(rows):
            if i != r and M[i, c]: M[i] = (M[i] - M[i, c] * M[r]) % q
        r += 1
        if r == rows: break
    return r
def mi_bits(F, G, n):
    qs = [q for q in range(2, n + 1) if n % q == 0 and all(q % d for d in range(2, q))]
    assert math.prod(qs) == n, "p-1 must be squarefree"
    return sum(math.log2(q) * (rank_mod(F, q) + rank_mod(G, q) - rank_mod(np.vstack([F, G]), q)) for q in qs)
spacelike_max = 0.0; n_space = 0; timelike = []
for p in (3, 7, 11, 23):
    n = p - 1
    T = 14; N = 4 * T + 3; E = coeffs(N, T); c0 = N // 2
    for h in (0, 1, 2):                      # source block: cells c0-h .. c0+h at rows ts-1 and ts
        for ts in (2, 5):
            lam = np.vstack([E[ts][c0 - h:c0 + h + 1], E[ts - 1][c0 - h:c0 + h + 1]])
            for tm in range(ts, T + 1):
                for d in range(1, T):
                    sA, sB = E[tm][c0 - d], E[tm][c0 + d]
                    S = np.vstack([sA, sB])
                    Ival = mi_bits(lam, S, n)
                    gap = d - h - (tm - (ts - 1))       # > 0: both detectors outside the block's future cone
                    if gap > 0:
                        spacelike_max = max(spacelike_max, Ival); n_space += 1
                    elif tm - ts <= h and d <= h - (tm - ts):
                        timelike.append(Ival)           # inside the block's own reach: fixed by it
# direct run of the law (not exponents) as a cross-check: p = 7, dial 2, a ring of 25, source cell 12 at row 3,
# detectors at cells 12 -+ 6 at row 5 (spacelike), and one detector at cell 13 at row 4 (inside the cone)
p, kd, Nr = 7, 2, 25
def circ(x, y): return (x + y + kd * x * y) % p
def undo(x): return (-x) * pow((1 + kd * x) % p, p - 2, p) % p
off = [x for x in range(p) if (1 + kd * x) % p]
M = 120000
rows0 = rng.choice(off, size=(M, Nr)); rows1 = rng.choice(off, size=(M, Nr))
CI = np.array([[circ(x, y) for y in range(p)] for x in range(p)]); UN = np.array([undo(x) for x in range(p)])
hist = [rows0, rows1]
for t in range(1, 5):
    prev, cur = hist[-2], hist[-1]
    hist.append(CI[CI[np.roll(cur, 1, axis=1), UN[prev]], np.roll(cur, -1, axis=1)])
def plugin_mi(xs, ys):
    xs = [tuple(r) for r in xs]; ys = [tuple(r) for r in ys]
    from collections import Counter
    cx, cy, cxy = Counter(xs), Counter(ys), Counter(zip(xs, ys)); m = len(xs)
    return sum(v / m * math.log2(v * m / (cx[a] * cy[b])) for (a, b), v in cxy.items())
lam_sim = hist[3][:, [12]]
mi_space = plugin_mi(lam_sim, hist[5][:, [6, 18]])
mi_cone = plugin_mi(np.hstack([hist[3][:, [12, 13, 14]], hist[2][:, [12, 13, 14]]]), hist[4][:, [13]])
# plug-in bias for 6 x 36 cells with M samples is about (6-1)(36-1)/(2 M ln 2)
bias = (6 - 1) * (36 - 1) / (2 * M * math.log(2))
chk("H4 the law's log from a typical start does not write the future",
    spacelike_max == 0.0 and n_space > 1000 and min(timelike) > 0 and mi_space < 3 * bias
    and abs(mi_cone - math.log2(6)) < 0.01,
    f"over {n_space} placements (p = 3, 7, 11, 23; source blocks 1 to 5 cells wide, two rows deep) the source's "
    f"hidden state shares exactly {spacelike_max:.0f} bits with the two far detectors' settings, though their past "
    f"cones overlap; inside the block's own reach it fixes the cell ({min(timelike):.2f} bits or more). Direct run "
    f"of the law mod 7: {mi_space:.4f} bits spacelike (sampling bias ~{bias:.4f}), {mi_cone:.3f} bits in the cone "
    f"(log2 6 = {math.log2(6):.3f}). Writing the future would need the {I_at_q:.3f} bits of H3 put into the start "
    f"by hand",
    spacelike_placements=n_space, spacelike_max_bits=spacelike_max, sim_spacelike_bits=mi_space,
    sim_cone_bits=mi_cone)

# ------------------------------------------------------------------ H5: no-signalling, tried at its edges
# Bob's whole "cloud" is his reduced state rho_B. Whatever Alice does locally (a sharp measurement, a weak one, any
# quantum operation, kept or thrown away) and whatever she later learns, rho_B averaged over her results is unchanged:
# Tr_A[(K (x) I) rho (K (x) I)^dag] summed over Kraus K equals Tr_A rho because sum K^dag K = I. Test on random
# states and random operations of Alice, including operations with many outcomes.
def rand_state(d):
    v = rng.normal(size=d) + 1j * rng.normal(size=d); v /= np.linalg.norm(v); return np.outer(v, v.conj())
def rand_kraus(nk):
    # a random isometry C^2 -> C^(2 nk), cut into nk Kraus operators
    Z = rng.normal(size=(2 * nk, 2)) + 1j * rng.normal(size=(2 * nk, 2))
    Q, _ = np.linalg.qr(Z); return [Q[2 * i:2 * i + 2, :] for i in range(nk)]
def trA(rho):
    return np.einsum('ijik->jk', rho.reshape(2, 2, 2, 2))
worst = 0.0
for trial in range(400):
    rho = rand_state(4); before = trA(rho)
    Ks = rand_kraus(int(rng.integers(1, 7)))
    after = sum(trA(np.kron(K, I2) @ rho @ np.kron(K, I2).conj().T) for K in Ks)
    worst = max(worst, float(np.abs(after - before).max()))
# the singlet with each of Alice's CHSH settings and a weak reading: Bob's odds stay 1/2
bob = []
for a in ANG_A + [0.3, 1.1]:
    for strength in (1.0, 0.2):               # sharp, or a weak (partial) reading
        Kp = math.sqrt((1 + strength) / 2) * proj(obs(a), 1) + math.sqrt((1 - strength) / 2) * proj(obs(a), -1)
        Km = math.sqrt((1 - strength) / 2) * proj(obs(a), 1) + math.sqrt((1 + strength) / 2) * proj(obs(a), -1)
        r = np.outer(psi, psi)
        rb = sum(trA(np.kron(K, I2) @ r @ np.kron(K, I2).T) for K in (Kp, Km))
        bob.append(float(rb[0, 0]))
chk("H5 no-signalling holds at every edge tried",
    worst < 1e-13 and max(abs(b - 0.5) for b in bob) < 1e-13,
    f"400 random two-qubit states, random operations of Alice with 1 to 6 outcomes: Bob's cloud moves by at most "
    f"{worst:.0e}; singlet, sharp and weak readings at four settings: Bob's odds {min(bob):.3f} to {max(bob):.3f}. "
    f"It is a theorem (sum of K^dag K = 1), so no edge of it leaks",
    worst_change=worst)

# ------------------------------------------------------------------ H6: the future's lean, seen only in hindsight
# Aharonov, Albert and Vaidman 1988: read a qubit weakly now (a pointer shifted by +-eps, blurred by a Gaussian of
# width sigma >> eps), then later measure it in a basis chosen later (angle phi). Sort the earlier pointer readings
# by the later outcome and their mean is eps * Re(weak value), which depends on the later choice and can lie far
# outside [-eps, eps]: the record leans toward the future. But the earlier record as a whole, before sorting, is the
# same for every later choice. The lean is there, and only visible once the future has been written.
alpha = math.pi / 8                                   # pre-state cos(a)|0> + sin(a)|1>
pre = np.array([math.cos(alpha), math.sin(alpha)])
eps, sig = 0.05, 1.0
qgrid = np.linspace(-8, 8, 8001); dq = qgrid[1] - qgrid[0]
def gamp(x): return (2 * math.pi * sig ** 2) ** -0.25 * np.exp(-x ** 2 / (4 * sig ** 2))
amp0 = pre[0] * gamp(qgrid - eps); amp1 = pre[1] * gamp(qgrid + eps)   # sigma_z = +1 on |0>, -1 on |1>
phis = np.linspace(0, math.pi, 7)
lean = []; uncond = []; wv = []
for phi in phis:
    post = [np.array([math.cos(phi), math.sin(phi)]), np.array([-math.sin(phi), math.cos(phi)])]
    dens = [np.abs(o[0] * amp0 + o[1] * amp1) ** 2 for o in post]
    tot = dens[0] + dens[1]
    uncond.append(tot)
    p0 = dens[0].sum() * dq
    if p0 > 1e-3:
        lean.append(float((qgrid * dens[0]).sum() * dq / p0 / eps))
        wv.append(float(((post[0] @ np.diag([1, -1]) @ pre) / (post[0] @ pre))))
    else:
        lean.append(float('nan')); wv.append(float('nan'))
uncond_diff = max(float(np.abs(u - uncond[0]).max()) for u in uncond)
okv = [(l, w) for l, w in zip(lean, wv) if not math.isnan(l) and abs(w) < 6]
wv_err = max(abs(l - w) for l, w in okv)
spread = max(l for l, _ in okv) - min(l for l, _ in okv)
outside = max(abs(l) for l, _ in okv)
chk("H6 the record leans toward the future, but only sorted by it",
    uncond_diff < 1e-12 and spread > 1.5 and wv_err < 0.15 and outside > 1.5,
    f"sorted by the later outcome, the earlier mean reading is {min(l for l, _ in okv):.2f} to "
    f"{max(l for l, _ in okv):.2f} eps across later choices, matching the weak value within {wv_err:.2f} (and up "
    f"to {outside:.1f}x outside the eigenvalues); unsorted, the earlier record is identical for every later choice "
    f"(largest difference {uncond_diff:.0e}). No reader before the later choice can tell which way it went",
    phis=[float(x) for x in phis], lean=lean, weak_values=wv)

# ------------------------------------------------------------------ H7: how far ahead a local reader of the log sees
# A reader holds a block of 2h+1 cells, two rows deep, of the law's log (exact, exponents as in H4, typical start).
# The log is deterministic, so the reader can simulate forward: it knows the centre cell exactly for h writes, then
# knows nothing about it, or about any cell it cannot reach, from then on. Prediction is real (the fabric does lean,
# inside the reader's own domain of dependence) and has a sharp horizon; past it the reader shares 0 bits with
# what will be written.
horizon = {}
for p in (7, 11):
    n = p - 1; T = 12; N = 4 * T + 3; E = coeffs(N, T); c0 = N // 2; ts = 2
    for h in (0, 1, 2, 3):
        blk = np.vstack([E[ts][c0 - h:c0 + h + 1], E[ts - 1][c0 - h:c0 + h + 1]])
        row = [mi_bits(blk, E[ts + tau][c0:c0 + 1], n) for tau in range(0, 8)]
        horizon[(p, h)] = row
full = {7: math.log2(6), 11: math.log2(10)}
sharp = all(all((abs(v - full[p]) < 1e-9) if tau <= h else (v == 0) for tau, v in enumerate(row))
            for (p, h), row in horizon.items())
chk("H7 a local reader of the log sees exactly h writes ahead, then nothing",
    sharp,
    f"a block 2h+1 cells wide knows its centre cell fully ({full[7]:.2f} bits mod 7) for h writes and shares exactly "
    f"0 bits with it after, for h = 0 to 3 and p = 7, 11: the log's future is readable only inside the reader's own "
    f"cone, by simulation, never by a leak from later",
    horizon_p7=[horizon[(7, h)] for h in range(4)])

allpass = all(v["pass"] for v in R.values())
print(f"\n{sum(v['pass'] for v in R.values())} of {len(R)} checks pass")
json.dump(R, open("results.json", "w"), indent=1)
raise SystemExit(0 if allpass else 1)
