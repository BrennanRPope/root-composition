# Entanglement against the axioms: neighbour trading, a far account, and common descent (3.3.3)
# Starting conjecture (Dec 1, 2026): entanglement doesn't follow from the operation as it stands. Two ideas to test:
# entanglement as a second channel next to neighbour trading, where a trade can reach a partner far away; and common
# descent, as in evolution, where everything forked from one origin pattern.
#
# The axioms: (1) the operation a o_k b = a + b + k ab (slopes m = 1 + k a multiply); (2, 3) each point carries its own
# frame (a clock and three rulers), with no shared clock, and a sync process pulls neighbouring frames toward agreeing.
#
#   E1  rule-it-out: every model built from the axioms as they stand (a pair that meets, syncs frames, then parts;
#       neighbour sync afterwards) stays within Bell's |CHSH| <= 2.
#   E2  what the loophole-free experiments measured.
#   Main line: a neighbour may mean something other than nearby in space; the space is the same space, and entangled
#   particles are the same particle:
#   E3  two kinds of neighbour: a far link that syncs like any other sends messages and bends gravity; one that
#       carries no sync does neither.
#   E4  the far account / one cell read at two spots, with the axioms' half turn: the quantum curve.
#   E5  what caps it at 2 sqrt 2: no trade on every account forces the half-turn reading.
#   E6  nothing is traded, and the order of the draws doesn't matter (no shared clock needed).
#   E7  links are opened only by meetings, can be chained, and fade when an outsider trades.
#   E8  one cell in two places and in three (GHZ); outside contact splits it.
#   E9  looser threads (partial entanglement), longer threads, and why most threads are short.
#   Side comparisons:
#   E10 common descent (evolution): matching traits yes, the angle curve no; variation erases the 0.046 bits.
#   E11 selection (survivorship) is the detection loophole.
#   E12 writing the future / whole-log consistency: the price in bits.
#   E13 contextuality alone is no way out.
import json, math, itertools
import numpy as np

rng = np.random.default_rng(20261201)
R = {}
def chk(name, ok, info, **nums):
    R[name.split()[0]] = {"pass": bool(ok), "check": name, "info": info, **nums}
    print(("PASS " if ok else "FAIL ") + name + "  " + info)

def unit(th): return np.array([math.cos(th), 0.0, math.sin(th)])     # directions in the x-z plane
def chsh(E): return E[0][0] + E[0][1] + E[1][0] - E[1][1]
STD = ([0.0, math.pi / 2], [math.pi / 4, -math.pi / 4])               # the standard CHSH angles
def best_chsh(Efun, n=48):
    """Largest |CHSH| over a grid of four plane angles (a0 fixed at 0 by symmetry), for a correlation that depends
    only on the angle gap. Efun must take numpy arrays."""
    th = np.linspace(0, 2 * math.pi, n, endpoint=False)
    a1, b0, b1 = np.meshgrid(th, th, th, indexing="ij")
    v = Efun(-b0) + Efun(-b1) + Efun(a1 - b0) - Efun(a1 - b1)
    return float(np.max(np.abs(v)))
def sphere(n):
    x = rng.normal(size=(n, 3)); return x / np.linalg.norm(x, axis=1, keepdims=True)

# ------------------------------------------------------------------ E1: the axioms as they stand
# (a) Any local deterministic model: each side's answer fixed by its setting and what it carries (16 strategies).
strats = list(itertools.product((1, -1), repeat=4))   # (A0, A1, B0, B1)
vals = [s[0] * s[2] + s[0] * s[3] + s[1] * s[2] - s[1] * s[3] for s in strats]
# (b) The pair meets and syncs frames: they leave sharing one random frame (a random turn R; its third axis n).
#     Then each reads its own setting against its own frame. Sharp reading: A = sgn(a.n), B = -sgn(b.n) (opposite
#     turns, so same settings disagree). Soft reading: each side's own frame wobble gives the half-turn chance
#     P(+) = (1 + a.n)/2, independently at each side.
N = 400000
nvec = sphere(N)
def sharp_E(gap):
    a, b = unit(0.0), unit(-gap)
    return float(np.mean(np.sign(nvec @ a) * -np.sign(nvec @ b)))
def soft_E(gap):                     # exact: E = -(a.n)(b.n) averaged = -cos(gap)/3
    return -np.cos(gap) / 3
sharp_gaps = np.linspace(0, math.pi, 13)
sharp_curve = [sharp_E(g) for g in sharp_gaps]
lin_pred = [-1 + 2 * g / math.pi for g in sharp_gaps]
lin_dev = max(abs(x - y) for x, y in zip(sharp_curve, lin_pred))
S_sharp = best_chsh(lambda g: -1 + 2 * np.abs(((g + math.pi) % (2 * math.pi)) - math.pi) / math.pi)
S_soft = best_chsh(soft_E)
# (c) Neighbour sync after they part. A chain of frames; each tick every frame moves toward its neighbours
#     (x_i += kappa (x_{i-1} + x_{i+1} - 2 x_i)), the soft rate sync of 4.4.29.18. Alice's setting nudges cell 0.
#     Does anything reach Bob's cell before the sync has had time to hop there? Exact: track the nudge's linear trace.
L = 41; kappa = 0.3
def run_chain(nudge, T):
    x = rng_chain.copy(); x[0] += nudge; hist = [x.copy()]
    for _ in range(T):
        x = x + kappa * (np.roll(x, 1) + np.roll(x, -1) - 2 * x)
        x[0] = x[0]; hist.append(x.copy())
    return np.array(hist)
rng_chain = np.random.default_rng(7).normal(size=L)
T = 30
diff = run_chain(1e-3, T) - run_chain(0.0, T)           # the nudge's spread (the chain is a ring; distance = ring hops)
dist = np.minimum(np.arange(L), L - np.arange(L))
outside = max(abs(diff[t][i]) for t in range(T + 1) for i in range(L) if dist[i] > t)
inside = abs(diff[10][10])
cone = (np.abs(diff) > 0).astype(int)
chk("E1 the axioms as they stand stay within Bell's 2",
    max(abs(v) for v in vals) == 2 and lin_dev < 0.01 and abs(S_sharp - 2) < 0.02 and S_soft < 1.0
    and outside == 0.0 and inside > 0,
    f"all 16 fixed-answer strategies give CHSH = +-2, so any mix stays within 2. A pair that syncs frames when it "
    f"meets and reads them later: sharp reading gives Bell's straight line E = -1 + 2*gap/pi (off by {lin_dev:.3f}), "
    f"best |CHSH| = {S_sharp:.3f}; soft half-turn reading gives E = -cos(gap)/3, best |CHSH| = {S_soft:.3f}. "
    f"Neighbour sync afterwards: Alice's nudge is exactly 0 at every cell more hops away than ticks gone "
    f"(largest {outside:.0e}), and nonzero inside ({inside:.1e}). With settings chosen too late for the sync to hop "
    f"across, Bob's answer depends only on his setting and the shared past: Bell's case, |CHSH| <= 2",
    S_sharp=S_sharp, S_soft=S_soft, sharp_gaps=list(map(float, sharp_gaps)), sharp_curve=sharp_curve,
    cone=cone.tolist())

# ------------------------------------------------------------------ E2: what was measured
# Public values from the abstracts (arXiv 1508.05949, 1511.03190, 1511.03189, 1808.05966).
data = {
    "Hensen 2015 (Delft, electron spins 1.3 km apart, 245 trials)": {"S": 2.42, "dS": 0.20, "p": 0.039},
    "Giustina 2015 (Vienna, photons, Eberhard's inequality)": {"p": 3.74e-31, "sigma": 11.5},
    "Shalm 2015 (NIST, photons)": {"p": 2.3e-7},
    "Rauch 2018 (cosmic Bell test, settings from quasar light, common cause pushed back to >= 7.8 Gyr)": {"p": 7.4e-21, "sigma": 9.3},
}
hz = (2.42 - 2) / 0.20
chk("E2 the loophole-free experiments break 2",
    hz > 2 and all(v["p"] < 0.05 for v in data.values()),
    f"Hensen S = 2.42 +- 0.20 ({hz:.1f} sd above 2, p = 0.039); Giustina p <= 3.74e-31 (11.5 sd); Shalm p <= 2.3e-7; "
    f"Rauch p <~ 7.4e-21 (9.3 sd, quasar-chosen settings, assumes fair sampling). Quantum mechanics predicts up to "
    f"2 sqrt 2 = {2*math.sqrt(2):.3f}; every model of E1 stops at 2",
    data=data)

# ------------------------------------------------------------------ quantum tools for E3 to E7
I2 = np.eye(2); X = np.array([[0, 1], [1, 0]], complex); Y = np.array([[0, -1j], [1j, 0]]); Z = np.diag([1, -1]).astype(complex)
def proj(n, s):                       # projector onto outcome s = +-1 along unit vector n
    return 0.5 * (I2 + s * (n[0] * X + n[1] * Y + n[2] * Z))
def bloch(rho): return np.real([np.trace(rho @ P) for P in (X, Y, Z)])
def bob_cond(psi, a, s):
    """Alice draws on the account along a and gets s: chance and Bob's settled frame (Bloch vector)."""
    rho = np.outer(psi, psi.conj()); M = np.kron(proj(a, s), I2)
    p = float(np.real(np.trace(M @ rho)))
    if p < 1e-15: return 0.0, np.zeros(3)
    rb = (M @ rho @ M) / p; rb = rb.reshape(2, 2, 2, 2).trace(axis1=0, axis2=2)
    return p, bloch(rb)
def g_rule(b, n, p):                  # Bob's local reading rule: p = 1 is the half turn (1 + b.n)/2
    c = float(np.dot(b, n)); return 0.5 * (1 + math.copysign(abs(c) ** p, c)) if p > 0 else 0.5 * (1 + np.sign(c))
def account(psi, a, b, p):
    """Joint chances when Alice draws first and Bob reads his settled frame with rule p."""
    P = {}
    for s in (1, -1):
        ps, n = bob_cond(psi, a, s)
        gp = g_rule(b, n, p) if ps > 0 else 0.0
        P[(s, 1)] = ps * gp; P[(s, -1)] = ps * (1 - gp)
    return P
def corr(P): return sum(s * t * v for (s, t), v in P.items())
singlet = np.array([0, 1, -1, 0], complex) / math.sqrt(2)

# ------------------------------------------------------------------ E3: what kind of link is the far partner?
# The conjecture: a neighbour may mean something other than nearby in space.
# So a neighbour is a link in the log, not a place. Space is the net of mostly short links; a meeting can leave a link
# that lasts after the two move apart. Which kind of link? Try both on a sync net.
# The net: a 61 x 61 grid of frames, each linked to its four neighbours; a mass at the centre holds its clock offset,
# and the sync settles to the steady field (the discrete Laplace field: the sync pull of 4.4.29.18).
import scipy.sparse as sp, scipy.sparse.linalg as spla
NG = 61; C0 = NG // 2
def gidx(i, j): return i * NG + j
grid_edges = [(gidx(i, j), gidx(i + 1, j)) for i in range(NG - 1) for j in range(NG)] + \
             [(gidx(i, j), gidx(i, j + 1)) for i in range(NG) for j in range(NG - 1)]
def laplacian(edges):
    r = []; c = []; v = []
    for a, b in edges:
        r += [a, b, a, b]; c += [b, a, a, b]; v += [-1, -1, 1, 1]
    return sp.csr_matrix((v, (r, c)), shape=(NG * NG, NG * NG))
border = np.array([gidx(i, j) for i in range(NG) for j in range(NG) if i in (0, NG - 1) or j in (0, NG - 1)])
inner = np.setdiff1d(np.arange(NG * NG), border)
def field(edges):
    Lm = laplacian(edges)[inner][:, inner].tocsc()
    rhs = np.zeros(len(inner)); rhs[np.searchsorted(inner, gidx(C0, C0))] = 1.0
    U = np.zeros(NG * NG); U[inner] = spla.spsolve(Lm, rhs); return U.reshape(NG, NG)
lrng = np.random.default_rng(11)
far_pairs = []
while len(far_pairs) < 6:
    p1, p2 = lrng.integers(3, NG - 3, size=2), lrng.integers(3, NG - 3, size=2)
    if abs(p1 - p2).sum() > 30: far_pairs.append((gidx(*p1), gidx(*p2)))
U_space = field(grid_edges)
U_sync_links = field(grid_edges + far_pairs)       # far links that sync like any other
U_account = field(grid_edges)                      # account links carry no sync, so the sync never sees them
ring = [(i, j) for i in range(NG) for j in range(NG) if 9.5 <= math.hypot(i - C0, j - C0) < 10.5]
ring_change = max(abs(U_sync_links[i, j] - U_space[i, j]) / U_space[i, j] for i, j in ring)
whole_change = float(np.max(np.abs(U_sync_links - U_space)) / np.max(U_space))
acct_change = float(np.max(np.abs(U_account - U_space)))
# A nudge at one end of a far sync link: does the other end feel it next tick? (a trade, so a message)
A_end, B_end = far_pairs[0]
def tick(x, edges, kappa=0.2): return x - kappa * (laplacian(edges) @ x)
x0 = np.zeros(NG * NG); x1 = x0.copy(); x1[A_end] += 1e-3
felt_sync = abs(tick(x1, grid_edges + far_pairs)[B_end] - tick(x0, grid_edges + far_pairs)[B_end])
felt_account = abs(tick(x1, grid_edges)[B_end] - tick(x0, grid_edges)[B_end])
gd = int(abs(A_end // NG - B_end // NG) + abs(A_end % NG - B_end % NG))
radial = [float(np.mean([U_space[i, j] for i, j in ((C0, C0 + r), (C0 + r, C0), (C0, C0 - r), (C0 - r, C0))])) for r in range(1, 28)]
radial_sync = [float(np.mean([U_sync_links[i, j] for i, j in ((C0, C0 + r), (C0 + r, C0), (C0, C0 - r), (C0 - r, C0))])) for r in range(1, 28)]
chk("E3 two kinds of neighbour: a far sync link trades and bends gravity, an account link does neither",
    felt_sync > 1e-5 and felt_account == 0.0 and ring_change > 1e-3 and acct_change == 0.0,
    f"six far links that sync like ordinary ones: a nudge at one end shows at the other end {gd} grid steps away in "
    f"one tick ({felt_sync:.1e}), so it is a channel for messages, and it makes the two ends neighbours in space; the "
    f"sync field around a mass changes by up to {ring_change:.1%} on a ring at radius 10 (a wormhole "
    f"would show in orbits). Far links that carry no sync (the account kind): the nudge is exactly "
    f"{felt_account:.0f} at the far end and the field is unchanged ({acct_change:.0f}), so light bending and Mercury "
    f"(4.4.29.21) stand as they were. Space and gravity are made by the short sync links; the far partner has to be "
    f"the other kind",
    ring_change=ring_change, whole_change=whole_change, felt_sync=float(felt_sync), grid_steps=gd,
    radial=radial, radial_sync=radial_sync)

# ------------------------------------------------------------------ E4: the far account
# Opened at a local meeting (the pair is made by a local interaction, total spin 0). When either side draws on it, it
# settles at once: the partner's frame is set opposite to what was drawn. Each side then reads its own frame with the
# axioms' half-turn chance (1 + b.n)/2 (the quaternion level; the same chance as Penrose's spin networks, C44).
Eacc = [[corr(account(singlet, unit(a), unit(b), 1)) for b in STD[1]] for a in STD[0]]
S_acc = abs(chsh(Eacc))
gaps = np.linspace(0, math.pi, 25)
acc_curve = [corr(account(singlet, unit(0.0), unit(g), 1)) for g in gaps]
cos_dev = max(abs(e + math.cos(g)) for e, g in zip(acc_curve, gaps))
bob_marg = max(abs(sum(v for (s, t), v in account(singlet, unit(a), unit(b), 1).items() if t == 1) - 0.5)
               for a in np.linspace(0, math.pi, 9) for b in np.linspace(0, math.pi, 9))
same_axis = account(singlet, unit(0.3), unit(0.3), 1)
conserve = same_axis[(1, 1)] + same_axis[(-1, -1)]
chk("E4 a far account opened at a local meeting reaches the quantum curve",
    abs(S_acc - 2 * math.sqrt(2)) < 1e-12 and cos_dev < 1e-12 and bob_marg < 1e-12 and conserve < 1e-12,
    f"settle-at-once plus the half-turn reading gives E = -cos(gap) (off by {cos_dev:.0e}), |CHSH| = {S_acc:.6f} = "
    f"2 sqrt 2. Draws along the same axis always balance (chance of a matching pair {conserve:.0e}): the account's "
    f"total stays 0. Bob's own odds stay 1/2 whatever Alice does (largest shift {bob_marg:.0e})",
    S=S_acc, curve=acc_curve, gaps=list(map(float, gaps)))

# ------------------------------------------------------------------ E5: what caps it at 2 sqrt 2
# Keep the account, change Bob's reading rule: P(+) = (1 + sgn(c)|c|^p)/2, c = b.n. On the singlet every p keeps Bob's
# odds at 1/2, and the cap moves: the account alone doesn't stop at 2 sqrt 2.
ps_list = [0.0, 0.25, 0.5, 0.75, 1.0, 1.5, 2.0, 3.0]
def E_p(gap, p):
    c = np.cos(gap); return -(np.sign(c) * np.abs(c) ** p if p > 0 else np.sign(c))
cap = {p: best_chsh(lambda g, p=p: E_p(g, p), n=40) for p in ps_list}
# On a lopsided account cos(al)|00> + sin(al)|11>, does Bob's own chance depend on how Alice draws? (a trade)
def signal(psi, p, n=13):
    worst = 0.0
    for b in np.linspace(0, math.pi, n):
        m = [sum(v for (s, t), v in account(psi, unit(a), unit(b), p).items() if t == 1) for a in np.linspace(0, math.pi, n)]
        worst = max(worst, max(m) - min(m))
    return worst
lop = np.array([3 / 5, 0, 0, 4 / 5], complex)
sig = {p: signal(lop, p) for p in ps_list}
sig_singlet = {p: signal(singlet, p) for p in ps_list}
# the exact case written in Lean: Alice draws along z or x, Bob reads along z
def bob_plus(a, p): return sum(v for (s, t), v in account(lop, a, unit(math.pi / 2), p).items() if t == 1)
ex = {"half_turn": (bob_plus(unit(math.pi / 2), 1), bob_plus(unit(0.0), 1)),
      "sharp": (bob_plus(unit(math.pi / 2), 0), bob_plus(unit(0.0), 0))}
chk("E5 no trade on every account forces the half-turn reading, and with it 2 sqrt 2",
    abs(cap[1.0] - 2 * math.sqrt(2)) < 0.01 and cap[0.0] > 3.99 and all(v < 1e-12 for v in sig_singlet.values())
    and sig[1.0] < 1e-12 and all(sig[p] > 0.02 for p in ps_list if p != 1.0)
    and abs(ex["half_turn"][0] - 9 / 25) < 1e-12 and abs(ex["half_turn"][1] - 9 / 25) < 1e-12
    and abs(ex["sharp"][0] - 9 / 25) < 1e-12 and abs(ex["sharp"][1]) < 1e-12,
    f"on the even account (singlet) every rule keeps Bob at 1/2, and the cap runs from {cap[0.0]:.2f} (sharp, a PR box) "
    f"through {cap[1.0]:.3f} (half turn) to {cap[3.0]:.2f} (p = 3). On a lopsided account (3/5, 4/5) Bob's own chance "
    f"moves with Alice's choice by " + ", ".join(f"{sig[p]:.3f} at p={p:g}" for p in ps_list) +
    f": only the half turn trades nothing. Exact case: Bob reading along z gets 9/25 whether Alice draws along z or x "
    f"with the half turn, but 9/25 or 0 with the sharp rule",
    cap={str(k): v for k, v in cap.items()}, signal_lopsided={str(k): v for k, v in sig.items()},
    exact_case={k: list(v) for k, v in ex.items()})

# ------------------------------------------------------------------ E6: nothing is traded, in either order
def H2(q):
    q = np.clip(q, 1e-300, 1 - 1e-16); return -(q * np.log2(q) + (1 - q) * np.log2(1 - q))
def rand_state():
    v = rng.normal(size=4) + 1j * rng.normal(size=4); return v / np.linalg.norm(v)
def joint_order(psi, a, b, first):
    rho = np.outer(psi, psi.conj()); P = {}
    for s in (1, -1):
        for t in (1, -1):
            MA = np.kron(proj(a, s), I2); MB = np.kron(I2, proj(b, t))
            M = MB @ MA if first == "A" else MA @ MB
            P[(s, t)] = float(np.real(np.trace(M @ rho @ M.conj().T)))
    return P
worst_marg = 0.0; worst_order = 0.0; worst_mi = 0.0
for _ in range(400):
    psi = rand_state(); b = sphere(1)[0]
    rb = np.outer(psi, psi.conj()).reshape(2, 2, 2, 2).trace(axis1=0, axis2=2)
    base = float(np.real(np.trace(proj(b, 1) @ rb)))
    margs = []
    for a in sphere(6):
        PA, PB = joint_order(psi, a, b, "A"), joint_order(psi, a, b, "B")
        worst_order = max(worst_order, max(abs(PA[k] - PB[k]) for k in PA))
        m = PA[(1, 1)] + PA[(-1, 1)]; margs.append(m)
        worst_marg = max(worst_marg, abs(m - base))
    # mutual information between Alice's choice (uniform over the 6) and Bob's outcome
    m = np.array(margs); pm = m.mean()
    worst_mi = max(worst_mi, float(np.mean([H2(x) for x in [pm]]) - np.mean(H2(m))))
chk("E6 nothing passes through the account, and the order of the draws doesn't matter",
    worst_marg < 1e-12 and worst_order < 1e-12 and worst_mi < 1e-12,
    f"400 random accounts, 6 random draws by Alice each: Bob's chance moves by at most {worst_marg:.0e}; the bits "
    f"Alice's choice puts into Bob's result are at most {worst_mi:.0e}; whoever draws first, the joint chances agree to "
    f"{worst_order:.0e}. No message, so no energy or charge either: Bob's average deposit is fixed by his own half of "
    f"the account. Order-blindness is what the axioms need, since they have no shared clock to say who drew first",
    worst_bob_shift=worst_marg, worst_order_gap=worst_order, worst_bits=worst_mi)

# ------------------------------------------------------------------ E7: links are made by meetings, chain, and fade
def rho_of(psi): return np.outer(psi, psi.conj())
def ptrace(rho, keep, dims):
    n = len(dims); rho = rho.reshape(dims + dims)
    for k in sorted(set(range(n)) - set(keep), reverse=True):
        rho = np.trace(rho, axis1=k, axis2=k + rho.ndim // 2)
    d = int(np.prod([dims[k] for k in keep])); return rho.reshape(d, d)
def smax(rho2):
    """Largest CHSH the two-qubit state allows (Horodecki 1995): 2 sqrt(u1 + u2), the two largest eigenvalues of T^T T."""
    P = (X, Y, Z)
    T = np.array([[np.real(np.trace(rho2 @ np.kron(P[i], P[j]))) for j in range(3)] for i in range(3)])
    u = np.sort(np.linalg.eigvalsh(T.T @ T))[::-1]; return 2 * math.sqrt(max(u[0] + u[1], 0))
SW = np.array([[1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]], complex)   # the swap: a full trade of spins
def exchange(t):                     # a meeting that trades spin: exp(-i t SWAP) (Heisenberg exchange)
    return math.cos(t) * np.eye(4) - 1j * math.sin(t) * SW
def rand_u():
    q, r = np.linalg.qr(rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))); return q
# (a) apart, nothing makes a link: product start, any local turns on each side
prod_best = max(smax(rho_of(np.kron(rand_u() @ [1, 0], rand_u() @ [1, 0]))) for _ in range(300))
# (b) a meeting that trades: start |0>|1>, exchange for time t
meet_t = np.linspace(0, math.pi / 2, 31)
meet_S = [smax(rho_of(exchange(t) @ np.array([0, 1, 0, 0], complex))) for t in meet_t]
# (c) chain: accounts A-B and C-D; B and C meet and are read together (a Bell reading); A and D never met
psi4 = np.kron(singlet, singlet)                               # order A, B, C, D
bell = [np.array(v, complex) / math.sqrt(2) for v in ([1, 0, 0, 1], [1, 0, 0, -1], [0, 1, 1, 0], [0, 1, -1, 0])]
swap_S = []
for bv in bell:
    Pbc = np.kron(np.kron(I2, np.outer(bv, bv.conj())), I2)
    out = Pbc @ psi4; pr = float(np.real(out.conj() @ out))
    swap_S.append((pr, smax(ptrace(rho_of(out / math.sqrt(pr)), [0, 3], [2, 2, 2, 2]))))
# (d) fade: an outsider E trades with A (exchange of strength t); where does the account go? (A-B and E-B)
SW_AE = np.zeros((8, 8), complex)                         # swap of A and E in the order A, B, E
for a_ in range(2):
    for b_ in range(2):
        for e_ in range(2):
            SW_AE[e_ * 4 + b_ * 2 + a_, a_ * 4 + b_ * 2 + e_] = 1
fade_t = np.linspace(0, math.pi / 2, 31); fade = []
for t in fade_t:
    psi = np.kron(singlet, np.array([1, 0], complex))         # order A, B, E
    psi2 = (math.cos(t) * np.eye(8) - 1j * math.sin(t) * SW_AE) @ psi
    r = rho_of(psi2)
    fade.append((smax(ptrace(r, [0, 1], [2, 2, 2])), smax(ptrace(r, [1, 2], [2, 2, 2]))))
mono = max(a * a + b * b for a, b in fade)
t_below = float(next(t for t, (a, b) in zip(fade_t, fade) if a <= 2.0))
chk("E7 account links are opened only by meetings, can be chained, and fade when an outsider trades",
    prod_best <= 2 + 1e-9 and abs(max(meet_S) - 2 * math.sqrt(2)) < 1e-9 and
    all(abs(p - 0.25) < 1e-9 and abs(s - 2 * math.sqrt(2)) < 1e-9 for p, s in swap_S) and
    abs(fade[0][0] - 2 * math.sqrt(2)) < 1e-9 and fade[-1][0] < 2.0 and abs(fade[-1][1] - 2 * math.sqrt(2)) < 1e-9 and mono <= 8 + 1e-9,
    f"apart, local turns never open an account (best {prod_best:.3f}); a meeting that trades spin opens one, up to "
    f"{max(meet_S):.3f} at a quarter swap. Chained: A-B and C-D, with B and C meeting, leave A and D an account worth "
    f"{swap_S[0][1]:.3f} for each of the four readings (chance 1/4 each), though A and D never met; this is how the "
    f"Delft test linked its spins 1.3 km apart. Fading: when an outsider trades with A, the A-B account drops below 2 "
    f"at exchange time {t_below:.2f} and passes to the outsider (outsider-B {fade[-1][1]:.3f} after a full trade); "
    f"Bob's two accounts never add past 8 in squares (largest {mono:.3f}; Toner and Verstraete 2006): one account "
    f"can't be spent twice. Seen from A and B, that is decoherence",
    meet_t=list(map(float, meet_t)), meet_S=meet_S, swap=swap_S, fade_t=list(map(float, fade_t)),
    fade_AB=[a for a, _ in fade], fade_EB=[b for _, b in fade], t_below=t_below)
# ------------------------------------------------------------------ E8: one cell in two places, and in three
# The conjecture: it is the same space, and entangled particles are the same particle. The pair is one cell that
# shows up at two spots. (a) Its value is one 2 x 2 table of amplitudes (the tensor level, which the axioms already run
# on, C23), and two separate frames could only ever make a table of rank 1 (an outer product, determinant 0). The
# singlet's table has determinant 1/2 in size: it is not two things. (b) Three spots (GHZ): Mermin's test, local most
# 2, quantum 4; any two spots alone, with the third ignored, look ordinary. (c) After a full outside trade (E7) the
# A-B table is two frames again: the cell has split.
tab = singlet.reshape(2, 2)
det_singlet = abs(np.linalg.det(tab))
prod_dets = max(abs(np.linalg.det(np.outer(rand_u() @ [1, 0], rand_u() @ [1, 0]))) for _ in range(200))
ghz = np.zeros(8, complex); ghz[0] = ghz[7] = 1 / math.sqrt(2)
def k3(a, b, c): return np.kron(np.kron(a, b), c)
mermin = float(np.real(ghz.conj() @ (k3(X, X, X) - k3(X, Y, Y) - k3(Y, X, Y) - k3(Y, Y, X)) @ ghz))
mermin_local = max(abs(a1 * b1 * c1 - a1 * b2 * c2 - a2 * b1 * c2 - a2 * b2 * c1)
                   for a1, a2, b1, b2, c1, c2 in itertools.product((1, -1), repeat=6))
rg = rho_of(ghz)
pair_S = max(smax(ptrace(rg, keep, [2, 2, 2])) for keep in ([0, 1], [0, 2], [1, 2]))
one_marg = max(abs(np.real(np.trace(ptrace(rg, [k], [2, 2, 2]) @ P))) for k in range(3) for P in (X, Y, Z))
psi_end = (math.cos(math.pi / 2) * np.eye(8) - 1j * math.sin(math.pi / 2) * SW_AE) @ np.kron(singlet, np.array([1, 0], complex))
rab = ptrace(rho_of(psi_end), [0, 1], [2, 2, 2])
split_gap = float(np.max(np.abs(rab - np.kron(ptrace(rab, [0], [2, 2]), ptrace(rab, [1], [2, 2])))))
chk("E8 one cell in two places, and in three",
    abs(det_singlet - 0.5) < 1e-12 and prod_dets < 1e-12 and abs(mermin - 4) < 1e-12 and mermin_local == 2
    and pair_S <= 2 + 1e-9 and one_marg < 1e-12 and split_gap < 1e-12,
    f"the pair's table of amplitudes has determinant {det_singlet:.3f}; any two separate frames give 0 (largest "
    f"{prod_dets:.0e}), so the pair's value is one thing, not two. Three spots (GHZ): Mermin's value {mermin:.3f} "
    f"against {mermin_local} for anything local; any two spots alone allow at most {pair_S:.3f}, and each spot alone "
    f"reads pure chance (largest lean {one_marg:.0e}): the cell belongs to all three or none. After a full outside "
    f"trade the A-B table is exactly two frames (gap {split_gap:.0e}): touching the outside splits the cell",
    det_singlet=det_singlet, mermin=mermin, mermin_local=mermin_local, pair_S_in_ghz=pair_S)

# ------------------------------------------------------------------ E9: looser threads, longer threads
# The conjecture: entanglements are the same threads that run between neighbours, only
# longer. (a) Looser thread: a lopsided pair cos(al)|00> + sin(al)|11>; the best CHSH is 2 sqrt(1 + sin^2 2al)
# (Horodecki), above 2 for every al > 0 (Gisin 1991). (b) Length: the account's numbers don't contain the distance at
# all, so the correlation can't fade with length (none seen from Delft's 1.3 km to satellite links of ~1200 km). (c) Why
# most threads are short: a gas of points on a ring, each holding at most one thread (one cell can't be fully shared, E8);
# two points that meet open a thread and drop their old ones. Thread lengths in space then fall off fast, with a mean
# near the free path between meetings; only a pair kept away from everyone else stretches its thread far.
als = np.linspace(0.0, math.pi / 4, 16)
loose = [smax(rho_of(np.array([math.cos(a), 0, 0, math.sin(a)], complex))) for a in als]
loose_pred = [2 * math.sqrt(1 + math.sin(2 * a) ** 2) for a in als]
loose_dev = max(abs(x - y) for x, y in zip(loose, loose_pred))
grng = np.random.default_rng(5)
def thread_gas(npts, ring, steps):
    pos = grng.integers(0, ring, size=npts); partner = -np.ones(npts, int); lengths = []
    for step in range(steps):
        pos = (pos + grng.choice((-1, 1), size=npts)) % ring
        order = np.argsort(pos, kind="stable"); sp_ = pos[order]
        for k in range(npts - 1):
            if sp_[k] == sp_[k + 1]:
                i, j = order[k], order[k + 1]
                for q in (i, j):
                    if partner[q] >= 0: partner[partner[q]] = -1
                partner[i], partner[j] = j, i
        if step > steps // 2 and step % 5 == 0:
            for i in range(npts):
                if partner[i] > i:
                    d = abs(int(pos[i]) - int(pos[partner[i]])); lengths.append(min(d, ring - d))
    return np.array(lengths)
dense = thread_gas(400, 2000, 3000); sparse_ = thread_gas(100, 2000, 3000)
free_dense, free_sparse = 2000 / 400, 2000 / 100
chk("E9 a looser thread is a weaker pair; length changes nothing but its survival, and most threads are short",
    loose_dev < 1e-9 and all(v > 2 for v in loose[1:]) and abs(loose[0] - 2) < 1e-9
    and np.mean(dense) < np.mean(sparse_) and np.median(dense) < 3 * free_dense,
    f"looser threads: best CHSH {loose[0]:.3f} (no thread) rising to {loose[-1]:.3f} (even), matching "
    f"2 sqrt(1 + sin^2 2al) to {loose_dev:.0e}, and above 2 for every thread at all (Gisin 1991). Length: nothing in the "
    f"account's numbers depends on distance. A gas where meeting opens a thread and drops old ones: median thread "
    f"length {np.median(dense):.0f} cells when points are {free_dense:.0f} apart, {np.median(sparse_):.0f} when "
    f"{free_sparse:.0f} apart (90th percentiles {np.percentile(dense, 90):.0f} and {np.percentile(sparse_, 90):.0f}): "
    f"threads stay about as long as the gap between meetings, because every meeting breaks one. A long thread is a "
    f"pair that met and then touched nothing, as in a lab",
    loose_al=list(map(float, als)), loose_S=loose, dense_lengths=np.bincount(np.minimum(dense, 200)).tolist(),
    sparse_lengths=np.bincount(np.minimum(sparse_, 200)).tolist(), median_dense=float(np.median(dense)),
    median_sparse=float(np.median(sparse_)))

# ------------------------------------------------------------------ E10: common descent, inheritance, variation
# A pair born at one meeting is two leaves of one tree: each carries its parent's 'genome' (the shared frame). Given the
# parent, the leaves are independent: that is a tree model, and a tree model is exactly Bell's local hidden variable.
# (i) Matching traits: same settings always disagree (E(0) = -1) as quantum says. (ii) The curve between fails.
E0_sharp, E45_sharp, E45_q = sharp_E(0.0), sharp_E(math.pi / 4), -math.cos(math.pi / 4)
# (iii) Superdeterminism through descent: the settings' choosers (quasar light) are leaves too. The pair's hidden trait
# and a chooser's trait share a common ancestor d forks back, each fork copying with error mu (a binary symmetric
# channel; variation). Shared bits I = 1 - H((1 - c)/2), c = (1 - 2 mu)^(2d). The quantum odds need 0.046 bits (E5).
def shared_bits(mu, d):
    c = np.exp(2 * d * np.log1p(-2 * mu)); return 1 - H2((1 - c) / 2)
# solve for the c where the shared bits fall to I_need
from scipy.optimize import brentq
I_NEED = 0.0463
c_star = brentq(lambda c: 1 - H2((1 - c) / 2) - I_NEED, 1e-6, 1 - 1e-9)
mu_d_star = -math.log(c_star) / 4            # small mu: c ~ exp(-4 mu d)
# Planck ticks since the quasar light left: 7.8 Gyr / 5.39e-44 s
ticks = 7.8e9 * 3.156e7 / 5.39e-44
mus = [1e-3, 1e-2, 1e-1]
d_cross = {m: float(-math.log(c_star) / (-2 * math.log1p(-2 * m))) for m in mus}
mu_max_cosmic = mu_d_star / ticks
chk("E10 common descent gives matching traits, not the angle curve",
    abs(E0_sharp + 1) < 0.01 and E45_sharp > E45_q + 0.15 and 0.2 < c_star < 0.35,
    f"same settings: E = {E0_sharp:.3f} (they always disagree, as measured); at 45 deg common descent gives "
    f"{E45_sharp:.3f} against quantum {E45_q:.3f}. To fake the curve the settings must share ancestry with the pair: "
    f"0.046 bits survive only while the expected copying errors along the two lines stay below {mu_d_star:.2f} in total "
    f"(c* = {c_star:.3f}); at 1% error per fork that is {d_cross[1e-2]:.0f} forks. The quasar light left >= 7.8 Gyr ago, "
    f"{ticks:.1e} Planck ticks, so the trait linking choice and pair must copy with error below {mu_max_cosmic:.0e} per "
    f"tick: inheritance without variation, which is superdeterminism",
    E0=E0_sharp, E45=E45_sharp, E45_quantum=E45_q, c_star=c_star, mu_d_star=mu_d_star, d_cross=d_cross,
    ticks_cosmic=ticks, mu_max_cosmic=mu_max_cosmic)

# ------------------------------------------------------------------ E11: selection is the detection loophole
# Gisin and Gisin 1999: lam uniform on the sphere; Alice clicks with chance |a.lam| and answers sgn(a.lam); Bob always
# clicks and answers -sgn(b.lam). Among pairs that both click, E = -a.b exactly: the singlet, by survivorship alone.
lam = sphere(N)
def gg(a, b):
    pa = np.abs(lam @ a); click = rng.uniform(size=N) < pa
    A = np.sign(lam @ a); B = -np.sign(lam @ b)
    Epost = float(np.mean((A * B)[click]))
    Aall = np.where(click, A, 1.0)                     # count a no-click as +1 (the honest way)
    return Epost, float(np.mean(Aall * B)), float(np.mean(click))
Ep = [[0, 0], [0, 0]]; Ea = [[0, 0], [0, 0]]; eff = []
for i, aa in enumerate(STD[0]):
    for j, bb in enumerate(STD[1]):
        e1, e2, f = gg(unit(aa), unit(bb)); Ep[i][j] = e1; Ea[i][j] = e2; eff.append(f)
S_post, S_all = abs(chsh(Ep)), abs(chsh(Ea))
chk("E11 selection fakes the curve only if the misses are thrown away",
    abs(S_post - 2 * math.sqrt(2)) < 0.03 and S_all <= 2.02 and abs(np.mean(eff) - 0.5) < 0.01,
    f"keeping only the pairs that 'survive' (both click): |CHSH| = {S_post:.3f}, the quantum value, with Alice "
    f"clicking {np.mean(eff):.0%} of the time; counting her misses: {S_all:.3f}. Known thresholds: a CHSH test needs "
    f"detection above 2(sqrt2 - 1) = {2*(math.sqrt(2)-1):.1%} (Garg and Mermin 1987), Eberhard's above 2/3; the 2015 "
    f"photon tests used Eberhard's form above threshold and the Delft test heralds every pair, so this way is closed",
    S_post=S_post, S_all=S_all, click_rate=float(np.mean(eff)))

# ------------------------------------------------------------------ E12: writing the future (superdeterminism, retrocausality)
# Recomputed from 4.4.26.1 H3: least mutual information between the hidden state and the settings at a given CHSH.
Cmat = np.array([[(-1 if (x, y) == (1, 1) else 1) * s[x] * s[2 + y] for s in strats] for (x, y) in
                 [(0, 0), (0, 1), (1, 0), (1, 1)]], float)
def blahut(beta, iters=4000):
    r = np.full(16, 1 / 16)
    for _ in range(iters):
        q = r[None, :] * np.exp(beta * Cmat); q /= q.sum(axis=1, keepdims=True); r = q.mean(axis=0)
    ratio = np.divide(q, r[None, :], out=np.ones_like(q), where=q > 0)
    return float(4 * np.mean(np.sum(q * Cmat, axis=1))), float(np.sum(0.25 * q * np.log2(ratio)))
rd = sorted(blahut(b) for b in np.concatenate([np.linspace(0, 1, 41), np.linspace(1.05, 8, 60)]))
Ss = np.array([s for s, _ in rd]); Is = np.array([i for _, i in rd])
I_need = float(np.interp(2 * math.sqrt(2), Ss, Is))
chk("E12 writing the future costs 0.046 bits, and an append-only log can't pay it backwards",
    abs(I_need - I_NEED) < 0.002,
    f"the hidden state must share {I_need:.4f} bits with the later settings to reach 2 sqrt 2 (same as 4.4.26.1 H3; "
    f"Hall 2010). Paid from the past it is superdeterminism (E10: inheritance with no variation since >= 7.8 Gyr); paid "
    f"from the future it is retrocausality, where an entry depends on later entries, which an append-only log forbids; "
    f"the operation's own log gives exactly 0 bits (4.4.26.1 H4)",
    rd_S=list(map(float, Ss)), rd_I=list(map(float, Is)), I_need=I_need)

# ------------------------------------------------------------------ E13: contextuality alone
# Let each side's answer depend on its whole local context: its setting plus anything else it reads locally (a
# co-measured quantity chosen at random, its own frame's wobble). Sample 20,000 such models with random context tables.
best_ctx = 0.0
for _ in range(20000):
    nctx = 3
    pa = rng.dirichlet(np.ones(nctx)); pb = rng.dirichlet(np.ones(nctx))
    tabA = rng.choice((1, -1), size=(2, nctx)); tabB = rng.choice((1, -1), size=(2, nctx))
    E = [[float(np.sum(np.outer(pa * tabA[x], pb * tabB[y]))) for y in range(2)] for x in range(2)]
    best_ctx = max(best_ctx, abs(chsh(E)))
chk("E13 contextuality alone is no way out",
    best_ctx <= 2 + 1e-12,
    f"20,000 local models whose answers depend on the whole local context: best |CHSH| = {best_ctx:.3f}. A local "
    f"context is still local; Kochen and Specker's contextuality lives inside one site, where the axioms' quaternion "
    f"level already doesn't commute (4.4.26 matrix_order_shows), and it can't by itself reach across",
    best=best_ctx)

# ------------------------------------------------------------------ E14: the thread-length ladder
# Hunch: as a thread gets longer it carries less, in stages, like the number ladder losing order, commutativity,
# associativity; the longest threads keep one bare property. Rule-it-out test: give a long thread a small leftover
# message, strength eps (Alice's choice moves Bob's odds by eps). Repeat over n pairs: Bob reads it once n ~ (3/eps)^2.
need = {}
for eps in (0.1, 0.03, 0.01):
    n = int(math.ceil((3 / eps) ** 2))                 # 3 sigma: eps*sqrt(n) >= 3 (Bob's per-pair noise is 1)
    hits = 0
    for _ in range(200):
        b0 = rng.binomial(n, 0.5); b1 = rng.binomial(n, 0.5 + eps / 2)   # Alice sends 0 or 1
        hits += (b1 > b0)
    need[eps] = (n, hits / 200)
# the light cone: with neighbour sync a message crosses L cells in L ticks; the thread settles in one tick
L_thread = 1203                                         # cells, say; Micius' 1,203 km thread
# what the data say about correlation fading with length: S(L) = S0 exp(-L/lam)
S_weihs, dS_weihs, L_weihs = 2.73, 0.02, 0.4            # Weihs et al. 1998, 400 m, S = 2.73 +- 0.02
S_micius, dS_micius, L_micius = 2.37, 0.09, 1203.0      # Yin et al. 2017, 1,203 km, S = 2.37 +- 0.09
lam_min = (L_micius - L_weihs) / math.log((S_weihs + 2 * dS_weihs) / (S_micius - 2 * dS_micius))
chk("E14 the ladder has two rungs, not many: a long thread carries correlation or a message, nothing in between",
    all(h > 0.9 for _, h in need.values()) and lam_min > 4000,
    "a leftover message of any size is still a message: eps = "
    + ", ".join(f"{e:g} is read after {n:,} pairs ({h:.0%} of 200 tries)" for e, (n, h) in need.items())
    + f". It arrives through the thread in one tick, not L ticks, so it outruns neighbour sync at any length. So every "
    f"rung that outruns the neighbour cone must carry exactly no message, and the rungs between 'everything' and "
    f"'correlation only' are empty. The last rung needn't fade: Weihs 1998 (400 m, 2.73 +- 0.02) and Micius 2017 "
    f"(1,203 km, 2.37 +- 0.09, channel noise included) put any fade length at >= {lam_min:,.0f} km",
    need={str(k): v for k, v in need.items()}, lam_min=lam_min)

# ------------------------------------------------------------------ E15: force range is a dial on the sync channel
# Short range can't come from thread length (E14). It can come from sync that leaks a little at every hop:
# (Laplacian + mu) u = source. On a 3D grid this gives Yukawa's e^{-m r}/r with m = 2 asinh(sqrt(mu)/2).
# mu = 0 is the no-leak case: crowding across the whole net, 1/r, gravity's shape (4.4.29), which stays off
# the ladder: it isn't carried by one thread at all.
N3 = 81; c3 = N3 // 2
def lap3(n):
    I = sp.identity(n, format="csr"); D = sp.diags([2 * np.ones(n), -np.ones(n - 1), -np.ones(n - 1)], [0, -1, 1])
    return (sp.kron(sp.kron(D, I), I) + sp.kron(sp.kron(I, D), I) + sp.kron(sp.kron(I, I), D)).tocsc()
L3 = lap3(N3); src = np.zeros(N3 ** 3); src[(c3 * N3 + c3) * N3 + c3] = 1
yuk = {}
for mu in (0.0, 0.01, 0.04, 0.16):
    u, info = spla.cg((L3 + mu * sp.identity(N3 ** 3)).tocsr(), src, rtol=1e-11, maxiter=20000)
    u = u.reshape(N3, N3, N3)
    rr = np.arange(3, 12); prof = u[c3, c3, c3 + rr]
    m_fit = -np.polyfit(rr, np.log(prof * rr), 1)[0]                     # e^{-m r}/r: log(u r) falls with slope m
    yuk[mu] = (float(m_fit), 2 * math.asinh(math.sqrt(mu) / 2), list(map(float, u[c3, c3, c3 + np.arange(1, 19)])))
chk("E15 short range comes from sync that leaks at each hop (Yukawa), not from thread length; no leak is gravity's 1/r",
    abs(yuk[0.0][0]) < 0.04 and all(abs(a - b) < 0.03 for mu, (a, b, _) in yuk.items() if mu > 0),
    "fitted range m against Yukawa's 2 asinh(sqrt(mu)/2): "
    + ", ".join(f"leak {mu:g}: {a:.3f} vs {b:.3f}" for mu, (a, b, _) in yuk.items())
    + " (81-cell box; the small m at no leak is the box's edge). The leak is a dial on the neighbour channel (in physics, the carrier's mass). Gravity is the no-leak, "
    "whole-net case (crowding), so it isn't on the thread ladder at all. Confinement is a third shape: a thread "
    "whose cost grows with length snaps once it pays for a new pair (the QCD string, known physics)",
    yuk={str(k): v for k, v in yuk.items()})

# ------------------------------------------------------------------ E16: entangle a big mass with a big mass
# Question: if a very large mass of particles were arranged to be entangled with another very large mass of particles,
# would that bend spacetime? Two bodies of 25 cells each, 30 cells apart, one
# holding a mass. Measure the sync field and its pull (gradient) at the other body, with threads between the bodies:
# (a) account threads (the proposed kind), (b) threads that sync (ruled out in E3, shown for scale), (c) the in-between
# variant where each long thread uses up one short link at each end (a particle has only so many threads).
def field_at(edges, src_idx):
    Lm = laplacian(edges)[inner][:, inner].tocsc()
    rhs = np.zeros(len(inner)); rhs[np.searchsorted(inner, src_idx)] = 1.0
    U = np.zeros(NG * NG); U[inner] = spla.spsolve(Lm, rhs); return U.reshape(NG, NG)
cA, cB = (C0, C0 - 15), (C0, C0 + 15)
bodyA = [gidx(cA[0] + di, cA[1] + dj) for di in range(-2, 3) for dj in range(-2, 3)]
bodyB = [gidx(cB[0] + di, cB[1] + dj) for di in range(-2, 3) for dj in range(-2, 3)]
def pull(U): return float(U[cB[0], cB[1] - 2] - U[cB[0], cB[1] + 2]) / 4     # gradient across body B
U0 = field_at(grid_edges, gidx(*cA)); P0 = pull(U0); V0 = float(U0[cB])
threads = list(zip(bodyA, bodyB))                                    # 25 threads, one per cell pair
Uacc = field_at(grid_edges, gidx(*cA))                               # account threads: sync never sees them
sync_rel = {}
for n in (1, 5, 25):
    Us = field_at(grid_edges + threads[:n], gidx(*cA)); sync_rel[n] = (float(Us[cB]) / V0, pull(Us) / P0)
inA = set(bodyA); inB = set(bodyB)
inside = [e for e in grid_edges if (e[0] in inA and e[1] in inA) or (e[0] in inB and e[1] in inB)]
use_rel = {}
for n in (1, 5, 20):
    cut = set(inside[:n]) | set(inside[-n:])
    Uu = field_at([e for e in grid_edges if e not in cut], gidx(*cA)); use_rel[n] = abs(pull(Uu) / P0 - 1)
per_link = use_rel[1] / 2                                            # change per short link used up
# a lab case: 1 kg of atoms entangled pair by pair with another 1 kg, bodies 10 cm across
l_P = 1.616e-35; atoms = 1.0 / 1.67e-27; cells = (0.1 / l_P) ** 3
frac = atoms / cells                                                 # share of a body's cells that carry a thread
bits_m2 = 1 / (4 * l_P ** 2 * math.log(2))                           # entanglement of empty space across 1 m^2 (Bekenstein-Hawking)
chk("E16 a big mass entangled with another big mass bends nothing through the threads; only the energy weighs",
    float(np.max(np.abs(Uacc - U0))) == 0.0 and sync_rel[25][0] > 1.5 and frac < 1e-70,
    f"25 account threads between two bodies 30 cells apart: the field and its pull at the far body are exactly "
    f"unchanged. If they synced (ruled out, E3) the bodies would act as neighbours: field at B x{sync_rel[1][0]:.2f} with "
    f"one thread, x{sync_rel[25][0]:.2f} with 25. If each thread used up a short link at each end, the pull changes by "
    f"{per_link:.1e} per link; a lab case (1 kg of atoms, about {atoms:.0e}, paired with another 1 kg, bodies 10 cm "
    f"across, about {cells:.0e} cells) uses up a share {frac:.0e} of the cells, so the effect is about "
    f"{frac * per_link * 25:.0e} of the body's own pull. Empty space already holds about {bits_m2:.0e} bits of short "
    f"entanglement across each square metre (Bekenstein-Hawking, the Van Raamsdonk and Jacobson picture); a lab adds "
    f"{atoms / bits_m2:.0e} of that. The energy spent making the pairs weighs as any energy does (E = mc^2), "
    f"entangled or not",
    sync_rel={str(k): v for k, v in sync_rel.items()}, use_rel={str(k): v for k, v in use_rel.items()},
    per_link=per_link, frac=frac, bits_m2=bits_m2, atoms=atoms, cells=cells)

allpass = all(v["pass"] for v in R.values())
print(f"\n{sum(v['pass'] for v in R.values())} of {len(R)} checks pass")
json.dump(R, open("results.json", "w"), indent=1)
raise SystemExit(0 if allpass else 1)
