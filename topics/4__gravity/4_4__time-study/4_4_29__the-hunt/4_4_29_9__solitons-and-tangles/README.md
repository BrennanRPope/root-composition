# Solitons and tangles: are the old solitons the untangled case of the coil tangles?

**Tree [4.4.29.9-O](../../../../../docs/TREE.md)** · **forced fit** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../README.md) · also at 5.4 (waves and solitons)

> **Question (Dec 1, 2026).** Solitons turned up early in this work as something the operation points to. Is it a
> coincidence that they turn up again here, or are solitons just a basic idea? The early page is [5.4.1 Solitons on
> the rungs](../../../../5__fields/5_4_1__solitons-rungs/README.md) (KdV), with the pair weights of
> [1.4.3](../../../../1__dials/1_4_3__corner-weights/) and [1.4.4](../../../../1__dials/1_4_4__cube-weights/). No
> new claims: the physics is known.

## The result first

**It's a real link, not a coincidence, but part of it is the general fact that solitons are basic.**

- **The same rope makes both.** Let the coils of [4.4.29.8](../4_4_29_8__stretchy-rope/README.md) move, and they
  carry **dark solitons**: dips in the width that travel without changing shape. Their width is set by the same
  stretchiness that sizes the tangles.
- **The deepest one is the tangle's own cross-section.** A soliton standing still is a half turn through zero width.
  So is every straight line through a tangle's centre. A soliton is "half a tangle" laid out on a line, with no whole
  turn and nothing to protect it.
- **In a flat crowd, a soliton breaks into tangles.** A straight black stripe ripples and breaks into tangles in ± pairs
  (the snake instability). So the untangled object decays into the tangled ones.
- **The shallow end is the old page's solitons.** Shallow dark solitons obey the KdV laws of 5.4.1. Two of them
  passing through each other have an exact formula that is **the operation's cube from 5.4.1**, and its pair weight becomes
  KdV's pair weight in the shallow limit.

**What is generic.** KdV appears as the shallow limit of almost every wave medium (water, plasma, sound in crystals),
and the cube formula is the shape of every exactly solvable two-soliton collision. So meeting KdV again is partly
"solitons are a basic idea". What isn't generic is that **one rope** gives the tangles, their size, and the old
solitons, linked by depth: shallow dips are KdV solitons, the deepest dip is a tangle's cross-section, and in 2D
those deep dips break into tangles.

![Solitons and tangles](figures/st1_solitons_and_tangles.png)

## The steps (checks.py, 5 of 5, about 6 s)

**The setup.** The rope is the crowd of law coils from 4.4.29.4 and 4.4.29.8, with stiffness μ (stretchy = small μ).
To let it move we use the Gross–Pitaevskii equation, iψ_t = −½ψ_xx + μ(|ψ|² − 1)ψ, put in by hand: the operation gives the
rope's cost, not its motion.

**D1. The rope carries dark solitons, sized by its stretchiness.** ψ = iv/c + s·tanh(√μ·s(x − vt)), with sound speed
c = √μ and s = √(1 − v²/c²), solves the equation exactly for every speed and every stiffness tried (residual 3e-6,
the finite-difference floor). Its phase turns by 2·arccos(v/c) across the dip. The still (black) soliton's half-width
is 1.76, 0.88, 0.44 for μ = ¼, 1, 4: it falls as 1/√μ, like the tangle's core on 4.4.29.8. A split-step run kept a
speed-0.6 soliton intact for t = 10: it moved 5.98 (expected 6) with its depth unchanged (0.360).

**D2. A line through a tangle is a black soliton's profile, but it heals differently.** We relaxed one tangle of the
same rope. Along a line through its centre the width falls to 0 and the arrow flips by exactly half a turn (π to 6
digits), which is the black soliton's shape. Near the core the two match (panel b). Far out they differ: the
soliton heals exponentially, but the tangle only as ξ²/r² (1.04 of that at r = 24), over 300 times slower there. That
slow tail is the tangle's whole turn reaching out, which is also why lone tangles cost π ln R (4.4.29.4).

**D3. Two dark solitons are the operation's cube.** Hirota's exact two-soliton is ψ = G/F with

- F = 1 + w₁ + w₂ + A·w₁w₂, the cube of 5.4.1 with w = e^η;
- G = 1 + Z₁w₁ + Z₂w₂ + A·Z₁Z₂·w₁w₂, the same cube with each corner turned by Z = e^(−2iφ);
- A = sin²((φ₁ − φ₂)/2) / sin²((φ₁ + φ₂)/2).

It solves the equation through the collision (residual 2e-7; with A = 1 instead, 0.18). As the solitons get shallow
(φ → 0) the weight A tends to KdV's ((p₁ − p₂)/(p₁ + p₂))², the Cauchy pair weight of 1.4.3: ratio 1.062, 1.0067,
1.00007 at depths shrinking by 10.

**D4. Shallow dark solitons follow KdV's laws.** Depth × width² × μ = 1 exactly, at every depth and stiffness (KdV:
height ∝ 1/width²). The speed falls short of sound by half the depth: the ratio was 1.056, 1.013, 1.0025, 1.0005 as
depth went 0.2 to 0.002 (KdV: speed ∝ height).

**D5. In a flat crowd a black soliton breaks into tangles.** Two straight black stripes in a periodic 48 × 48 box,
with 2% noise. They held until about t = 15, then rippled and broke into tangles: 5 and 8 at t = 20, 10 and 11 at
t = 30, then 9 and 9, settling at 8 turning one way and 8 the other by t = 80 (panel c). The total density stayed
0.917642. **Miss, kept:** our tangle counter isn't exact while the stripes are breaking (5 against 8 at t = 20), because
a loop that crosses a dark line can't tell a sign flip from a turn; once the tangles are clear, the counts balance.

## Why there is a link (known)

Two known facts explain it.

- **Shallow waves of almost any medium obey KdV** (Zakharov and Kuznetsov 1986 for this one). That's why the old
  solitons reappear.
- **The balanced point of 4.4.29.8 and KdV share a root.** At λ = 1 the tangles with link turns satisfy first-order
  (Bogomolny) equations, and both those and KdV are reductions of the self-dual Yang–Mills equations (Ward 1985;
  Mason and Woodhouse 1996). We note this; we did not check it.

## Negative results, kept

- **Solitons are not protected.** A dark soliton carries no whole turn, so in 2D it decays into tangles (D5). Only the
  tangles last.
- **The tails differ.** A tangle's cross-section matches a soliton only near the core (D2).
- **The motion is put in by hand.** The operation fixes the rope's cost; Gross–Pitaevskii is the standard choice of motion,
  not derived here.
- **Part of the link is generic.** KdV and the cube formula show up in many media, so seeing them again is weak
  evidence for anything special about the operation.
- **The counter's early miscount** in D5.

## Forced fit

- **Tuned:** The motion, the Gross–Pitaevskii equation with μ, put in by hand; the operation fixes the rope's cost, not how it moves.
- **Against:** Tangles that move and break up like known solitons.
- **Where it broke:** The tangle counter isn't exact while the stripes break (5 against 8 at t = 20), kept as a miss.

## Assumptions

- The rope is the operation's coils with the width cost (μ/4)(|ψ|² − 1)², as on 4.4.29.8; the motion is the
  Gross–Pitaevskii equation.
- D1, D3, D4 use exact formulas checked by finite differences (step 1e-3); D1's run and D5 use split-step Fourier in a
  periodic box (D1 smooths the box's phase seam far from the soliton).
- D2's tangle is relaxed on a 101 × 101 grid with the edge held, healing length 3 grid steps.
- D5's counter finds dark spots and reads the turn on a small circle round each, skipping loops with a sudden half
  turn.
- Checked numerically. No Lean.

## Known vs new

| Piece | Status |
|---|---|
| Dark solitons of the defocusing NLS; gray soliton formula | known: Zakharov and Shabat 1973; Tsuzuki 1971 |
| Hirota's dark two-soliton and its weight | known: Hirota 1973 |
| Shallow dark solitons obey KdV | known: Zakharov and Kuznetsov 1986 |
| Snake instability of a black soliton into vortex pairs | known: Kuznetsov and Turitsyn 1988; seen in condensates (Anderson et al. 2001) |
| Vortex tail ξ²/r², soliton tail exponential | known (Ginzburg–Landau; Pitaevskii and Stringari) |
| KdV and Bogomolny vortices both from self-dual Yang–Mills | known: Ward 1985; Mason and Woodhouse 1996 (not checked here) |
| One rope of law coils linking the old KdV page to the tangles by depth; the dark two-soliton as 5.4.1's cube with turned corners | reframing (ours) |

## Files

- `checks.py` (D1–D5, about 6 s), `checks_output.txt`, `results.json`
- `figures.py` → `figures/st1_solitons_and_tangles.png`
- `SHA256SUMS`
