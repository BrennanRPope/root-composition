# Gain and lose: one knob that builds and breaks number shapes (Dec 8, 2026)

**Tree [0.4.4.5-S](../../../../docs/TREE.md)** · solid · 0 Trunk: the operation › 0.4 The landscape of fused laws › 0.4.4 The operation at more levels · round 5 of [0.4.4](../README.md) · result and bound (C135, C136, C137) · names: [collisions](../../../../docs/NAMING-COLLISIONS.md)

Brennan, Dec 8, 2026 (math channel): "If we can show that an underlying mechanism has whatever set of numbers it
needs, maybe some way it loses a dimension or gains one, and then the numbering system is a derived property that then
is reality"; "I'm curious if certain topologies yield a numbering system"; "So then you could have different
topologies living side by side"; "I think they might even degrade through a something like radioactivity"; "I'm
hoping we can show through some common process how any force emerges and dissipates. These could exist all at once for
us because we see the averages"; "I'd also like to chase my own idea that number systems emerge from shapes and the
shapes can emerge and degrade through a common process". On the monopole round's "lowering k drops no dimension": "I
think we were a little to quick to dismiss it".

Lean: [`Lean_0_4_4_5__GainLose.lean`](../../../../lean-library/FusedAlgebra/Topics/Lean_0_4_4_5__GainLose.lean)
(33 theorems, no `sorry`, over any commutative ring unless a theorem names fractions or whole numbers). Checks:
[`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **37 of 37 pass** (exact fractions). Pictures:
[`figures.py`](figures.py) → [`figures/`](figures/).

## The result first

**One knob does it: the square of the newest unit.** A level adds a unit u with u² = p·u + q (at a doubling step,
ℓ² = s). A dimension can be lost, read away while products and the operation still work, exactly when that equation
has a root among the old values. That root is the decay channel. Every route we tried that loses a dimension is this
knob going to a root, and every route that doesn't is the knob staying away from one.

- **No channel, stable:** complex numbers (u² = −1) and the root-2 field (u² = 2) have none. Past the first doubling
  step none exist at any s ≠ 0, the split side included (`forget_mul_iff`, `reading_forces_zero`).
- **One channel, a ghost:** at u² = 0 (dual) or s = 0 the new part squares to nothing and swallows every product (an
  ideal, `ghost_ideal`). Sizes can't see it (`shell_forgets`): the sphere stretches into a cylinder (`shell_line`).
- **Two channels:** split (u² = 1) can be read either way, u ↦ 1 or u ↦ −1.
- **How the knob moves (the "too quick to dismiss" part):** lowering k on everything changes nothing, as the monopole
  round found. Lowering the strength along the new direction only is the knob itself: multiplying the new part by e
  carries u² = e·p·u + e²·q into u² = p·u + q (`scale_unit`), and a dial e²·s into s (`scale_half`). At e = 0 every new
  unit, complex or split, becomes the ghost. So the shape is kept while that direction has strength and is lost, exactly,
  when its strength goes to zero (İnönü and Wigner's contraction, 1953).

![The knob](figures/the_knob.png)

**What sets the knob in a frame: the pull.** Axiom 6's tick has λ² = t·λ − 1 with t = 2 − w, w the pull from the
neighbours (C121). It can lose its turning dimension only at t = 2 (no pull: (λ − 1)² = 0, `tick_ghost`) or t = −2 (the
wall mode). For whole-number t these are the only fraction channels (`tick_channel_int`, `tick_channel_rat`). Inside
the band where the tick turns (pull between 0 and 4) there are none; outside it a channel exists exactly at t = r + 1/r,
where the turn splits into growth rⁿ and decay r⁻ⁿ (checked). Strength 2 at the wall (t = −6) is the root-2 field: it
blows up without decaying.

![The tick's channels](figures/tick_channels.png)

So the common process, in form: **a pull keeps a turning dimension; when the pull fades to zero the dimension becomes a
ghost that a reading removes exactly; turned past the band it splits into two real rates.** That bears on "how any force
emerges and dissipates": the pull is what a force is here, and it is the same knob that keeps or drops the dimension.

## Each decay route, holding or failing

| route | verdict | what decides it |
|---|---|---|
| lowering k on everything | fails (monopole round) | shell stays a sphere of radius 1/\|k\| |
| lowering strength along one direction | **holds** | the knob e²·s → 0: the direction becomes a ghost, read away exactly |
| a reading that forgets part of a value | **holds only at a channel** | must send the new unit to a root of its own square (`down_mul_iff`) |
| a grain or record losing a cell (axiom 7) | **holds for complex pairs** | exactly two readings onto one cell, j ↦ i (sync) and j ↦ −i (anti-sync): axiom 3's two senses (`pair_readings`); a quaternion pair has none (`quaternion_pair_no_reading`) |
| picking a direction | **holds in form** | what commutes with a direction n is the plane span(1, n) (`commutes_with_i_iff`; random n checked): quaternions shed two dimensions to a complex plane, but nothing here picks n |
| averaging over many grains | **holds for independent grains** | the average of x ∘ y is (plain x) ∘ (plain y) (`independent_circ`); correlated grains keep −2k·y·y′ (`correlated_circ`) |
| the split / zero-divisor side | fails past step one | zero divisors appear (size 0), yet no reading drops the half at s > 0 |

**Averages fade like a half-life.** Unit grains, each a pure turn of size 1, averaged over independent mirror choices
give cⁿ, c the plain part: (3/5)ⁿ for the grain 3/5 + 4/5·i (checked). No grain loses anything; the aggregate still
decays. The same grains turning together keep their size and only oscillate (cos nθ). Quaternions averaged over turns by
1, i, j, k keep only their plain part (`quat_average`). This is the sense in which "we see the averages": an observer
summing independent grains sees the base level, and the turning levels as a fading signal.

![Averages fade](figures/averages_fade.png)

## Misses and what is not derived

- Nothing here says **why** a pull fades or switches on. The tick's pull is a meeting with the neighbours (axiom 6 rests
  on it), and the sync's form is still open. Until that is derived, "the force dissipates and the dimension drops" is a
  form that holds, not a derivation.
- **Topologies side by side:** the shells (sphere for s < 0, cylinder at 0, hyperboloid for s > 0) are the shapes each
  knob setting carries, and sizes multiply at every s (`norm_mul`). That a shape *yields* the number system runs the
  other way here: the knob picks the shape. Whether grains must close into a sphere (the monopole round's question) is
  still open.
- **Radioactivity:** the half-life appears only for independent averages, and the split rates rⁿ, r⁻ⁿ only past the
  band. Neither gives a rate from the axioms; the c here is chosen, not derived.
- Lowering k uniformly still drops nothing. The rescue is the one-direction version, which is the known contraction.
- Picking a direction is shown for n = i in Lean and for random n by exact checks, not in general in Lean.

## Open

- Derive what fades the pull: a sync that weakens with distance, or a meeting that stops, would turn this form into a
  mechanism.
- ~~A pull that varies across space would give regions with different knob settings side by side.~~ Built in
  [0.4.4.5.1](0_4_4_5_1__pull-by-position/README.md): regions keep their own systems, the boundary is a one-way
  valve, and under meeting pulls every connected cluster keeps one dual direction.
- Whether the operation's own steps can set e (strength along a direction) from the axioms.

## Assumptions

- Lean theorems hold over any commutative ring (so over fractions, the axioms' numbers); the channel counts, the tick's
  channels and the quaternion results are proved over fractions or whole numbers where named. `reading_forces_zero`
  assumes 2 has no zero divisor (true over fractions).
- A "reading" is a map that keeps products (and so, through the lift, the operation). Readings that forget a dimension
  without keeping products (the plain part, the Hopf map) are not decay channels here.
- The tick's band, the t = r + 1/r channels, the half-life (3/5)ⁿ and directions other than i are checked with exact
  fractions, not proved in Lean.
- The tick model t = 2 − w is C121's (axiom 6, unflagged Dec 18, 2026; derived on 4.4.29.32.1.4, not here).
- Borrowed and unproven here: İnönü–Wigner contraction (we prove only the scaling identity), Albert's doubling with a
  parameter, ℂ ⊗ ℂ ≅ ℂ × ℂ and ℍ ⊗ ℍ ≅ M₄(ℝ) in general, the Reynolds operator in general.
- No forced fit: no value was tuned to a target. The grain 3/5 + 4/5·i was picked only to be an exact unit fraction.

## Known vs new

| claim | status | source |
|---|---|---|
| a map ℚ[u]/(u² − pu − q) → ℚ is a root of the equation | known | standard algebra |
| doubling with a parameter s; split at s > 0, degenerate at s = 0 | known | Albert 1942; Cayley–Dickson |
| scaling a direction to zero contracts the structure | known | İnönü and Wigner 1953 |
| ℂ ⊗ ℂ has exactly two maps onto ℂ (ℂ ⊗ ℂ ≅ ℂ × ℂ); ℍ ⊗ ℍ ≅ M₄(ℝ) has none onto a division algebra | known | standard |
| averaging over a finite group keeps the fixed part | known | Reynolds operator |
| (λ − 1)² = (t − 2)λ, and whole t with a rational root only at ±2 | known as algebra | elementary |
| reading all of these as one knob for gaining and losing dimensions under the operation | reframing | ours |
| the tick keeps its turning dimension while pulled and can drop it only at no pull or the wall mode | unsure (new as stated) | ours, on C121 |
| the two readings of a complex pair as axiom 3's sync and anti-sync | reframing | ours |
| a half-life from averaging independent unit grains | known (independence) | ours as a reading of "we see the averages" |

## Files

- [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt): the 37 checks.
- [`figures.py`](figures.py) → [`figures/`](figures/): the three pictures (our own drawings, matplotlib only).
- [`Lean_0_4_4_5__GainLose.lean`](../../../../lean-library/FusedAlgebra/Topics/Lean_0_4_4_5__GainLose.lean): the 33 theorems.
