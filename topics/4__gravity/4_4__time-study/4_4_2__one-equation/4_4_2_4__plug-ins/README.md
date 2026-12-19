# Which plug-in values could be derived? (Nov 28, 2026)

**Tree [4.4.2.4-O](../../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study

**Not versioned, not proved in Lean.** Question (Nov 28): can the values that have to be plugged into the model be derived
somehow? The list is the "still from outside" box of `../4_4_2_9__summary/`. Builds on
`../../4_4_1__g-weakness/` (the G task: G's value is a unit choice; gravity's weakness comes down to the strong coupling at the Planck
scale, about 0.019), and does not redo it.

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **5 of 5 pass** (seconds; numpy, scipy). Numbers in
[`results.json`](results.json). Picture: [`figures.py`](figures.py) → [`figures/pl1_plug_ins.png`](figures/pl1_plug_ins.png).
Hashes: [`SHA256SUMS`](SHA256SUMS).

## The result first

**Some can, some can't, and the line between them is sharp. The sizes of ħ, c, G and one mass only set the units, so no theory can
derive them. Stable matter (for atoms) and how strongly records form already follow once ħ and a few pure numbers are in. What's
really left to derive is three kinds of pure number: the strong coupling at the Planck scale (about 0.019, gravity's weakness),
the fine-structure constant α ≈ 1/137, and the mass ratios. Plus one starting condition, a blank past, which is cosmology.**

1. **Sizes are unit choices (U1).** Change the units of length, time and mass 20 random ways: ħ, c, G and the masses change every
   time, while α = 1/137.036, α_G = 5.9 × 10⁻³⁹ and m_e/m_p = 5.45 × 10⁻⁴ never move. Only numbers like these can be derived.
2. **The one equation really takes in pure numbers (U2).** With ħ = c = G = 1, a resting proton's helix turns 7.7 × 10⁻²⁰ rad per
   Planck tick; squared, that is α_G, which the G task traced to the strong coupling at Planck.
3. **Stable matter follows for atoms (U3).** Hydrogen's energy has a floor, −13.6 eV at the Bohr radius, because squeezing an
   electron costs energy through ħ. Without ħ it falls without limit. For bulk matter it also takes electrons avoiding each other
   (the Pauli principle; Dyson and Lenard 1967). So "energy stops on one side", the input the sign round needed, is not a new number.
4. **Record strength is a pure number from α (U4).** Hydrogen's 2p record forms at (2/3)⁸ α⁵ m_e c²/ħ = 6.27 × 10⁸ per second
   (measured 6.2649 × 10⁸, 0.05% off without small corrections), which is 8 × 10⁻¹³ per turn of the electron's helix. Once α is
   known, no new input.
5. **The sort (U5).** The seven outside inputs become ten entries: 4 unit choices, 3 pure numbers, 2 that already follow, 1
   starting condition.

![pl1](figures/pl1_plug_ins.png)

*pl1. A: the outside inputs sorted into unit choices (grey), pure numbers that could be derived (blue), things that already follow
(green) and the starting condition (orange). B: the same seven quantities in three unit systems; the sizes jump, the pure numbers
don't move. C: hydrogen's energy against its size; with ħ there is a floor at −13.6 eV, without ħ there is none.*

## Already known vs new here

| Item | Status | Who |
|---|---|---|
| Only dimensionless numbers are physical; dimensionful constants set units | known | Buckingham 1914; Duff, Okun and Veneziano 2002 |
| Atoms are stable because of ħ; bulk matter also needs Pauli | known | Bohr 1913; Dyson and Lenard 1967; Lieb and Thirring 1975 |
| Spontaneous emission rate of hydrogen 2p | known | standard |
| Sorting the one equation's outside inputs this way | a bookkeeping step here, not a new result | this page |

## Does it open a lead?

**Yes, by narrowing the target.** "Derive the plug-in values" becomes "derive three pure numbers". That is the same kind of problem
the G task already reached for gravity (0.019), and it's the kind of thing a law's dials could in principle fix, where a size with
units never could. Nothing here fixes any of them yet. Deriving α or a mass ratio from first principles is one of physics' oldest
open problems, so any test should be lean and should guard against numerology (matching digits by choosing formulas).

Not unification. Nothing here derives a number yet.
