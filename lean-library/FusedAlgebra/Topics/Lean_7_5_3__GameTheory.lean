/-
  Game theory through the circle operation (called mult-add before 1.0)
  ============================

  Part of Fused Hyperoperation Algebra. Page and checks: ../ (game-theory).
  Core Lean 4 only (no mathlib), no `sorry`. Checked with Lean 4.37.0-rc1.

  The aggregate x₁ ◯ₖ x₂ ◯ₖ … ◯ₖ xₙ lifts to the product of the (1 + k·xᵢ). Proved:
  * Kelly: bets at fraction f compose by the dial with k = f; ruin is the dial's wall; Kelly's
    fraction makes the lifted wealth p/π on a win and q/(1 − π) on a loss.
  * Multiplicative weights (two experts): the total weight is 2·∏(1 + ε rₜ), each expert's weight
    is ∏(1 + ε gₜ), so the best expert's lifted gain is at most twice the algorithm's (the lifted
    regret bound, before logs).
  * Elo / Bradley–Terry: odds − 1 combines by the circle operation; the edge (O − 1)/(O + 1) composes like relativistic
    velocities; the odds are the edge's Doppler lift; win chances compose by p₁p₂/(p₁p₂ + q₁q₂).
  * The dial game v(S) = the aggregate of the members' values on dial k: Sugeno's rule, marginal values,
    Shapley values for 2 and 3 players in closed form (Harsanyi dividends = cube corners, split
    equally), efficiency, Owen's multilinear extension = the aggregate of t·x, Banzhaf = half
    participation, and who gets the larger bonus ratio.
  LIBRARY NOTE: in the shared library at FusedAlgebra/Topics/Lean_7_5_3__GameTheory.lean; hedge_expert removed as an exact twin of kelly_many in this same file.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5_1__GroupByCross

namespace GameTheory

open CircleOp
open scoped CircleOp

set_option linter.unusedSectionVars false

/-! ## 1. The aggregate on dial k -/

section Ring
variable {R : Type} [Lean.Grind.CommRing R]

/-! The composite x₁ ◯ₖ x₂ ◯ₖ … ◯ₖ xₙ is the aggregate of the chain on dial k (`CircleOp.Chain.aggregate`, the base file).
Its lift is the product of the lifts (`CircleOp.slope_of_circK_aggregate_equal_product_of_slopes`), and two lists run together compose
(`Moves.Borrowed.aggregate_append`). -/

/-! ## 2. Kelly betting -/

/-- Two bets at fraction f: the returns combine by the dial with k = f. -/
theorem kelly_compose (f r₁ r₂ : R) :
    (1 + f * r₁) * (1 + f * r₂) = 1 + f * circK f r₁ r₂ := (slope_of_circK_equal_product_of_slopes f r₁ r₂).symm

/-- Many bets: wealth is 1 + f·(r₁ ◯_f r₂ ◯_f … ◯_f rₙ). -/
theorem kelly_many (f : R) (rs : List R) :
    prodL (rs.map (fun r => 1 + f * r)) = 1 + f * (chain f rs).aggregate := (slope_of_circK_aggregate_equal_product_of_slopes f rs).symm

-- `kelly_stake` (in money terms the stakes' returns f·r combine by the circle operation plainly): same statement as
-- `CircleOp.circK_scale` at k = f, kept there (one proof per fact, Dec 26, 2026).

/-- Ruin is the wall: one outcome with f·r = −1 leaves nothing, whatever follows. -/
theorem kelly_ruin (f r : R) (h : f * r = -1) (rs : List R) : 1 + f * (chain f (r :: rs)).aggregate = 0 := by
  rw [slope_of_circK_aggregate_equal_product_of_slopes]; simp only [List.map, prodL]; rw [h]; constructive_arith

/-! ## 3. Multiplicative weights: one round -/

/-- One round on two experts: the new total is the old total plus ε times the algorithm's gain. -/
theorem hedge_step (ε u v g h : R) :
    u * (1 + ε * g) + v * (1 + ε * h) = (u + v) + ε * (u * g + v * h) := by constructive_arith

-- LIBRARY: hedge_expert (an expert's weight after many rounds is its aggregate) was an exact twin of GameTheory.kelly_many, earlier in this file and is removed.

/-! ## 4. The dial game: v(S) = the aggregate of the members' values -/

/-- Sugeno's rule: disjoint coalitions combine by the dial. The excess over adding is the corner. -/
theorem dial_game_union (k : R) (S T : List R) :
    (chain k (S ++ T)).aggregate - (chain k S).aggregate - (chain k T).aggregate = k * (chain k S).aggregate * (chain k T).aggregate := by
  rw [Moves.Borrowed.aggregate_append]; unfold circK; constructive_arith

/-- Joining coalition S is worth x·(1 + k·v(S)). -/
theorem marginal (k x : R) (S : List R) : (chain k (x :: S)).aggregate - (chain k S).aggregate = x * (1 + k * (chain k S).aggregate) := by
  simp only [aggregate_cons, aggregate_nil]; unfold circK; constructive_arith

/-- The three-player worth expanded over the cube: corners weighted by k^(size − 1). -/
theorem corners3 (k x y z : R) :
    (chain k [x, y, z]).aggregate = (x + y + z) + k * (x * y + x * z + y * z) + k * k * (x * y * z) := by
  rw [Moves.Borrowed.groupBy_three]; constructive_ring

/-- Owen's multilinear extension, two players: everyone present with chance t gives the
    aggregate of t·x. -/
theorem multilinear2 (k t x y : R) :
    (1 - t) * t * x + t * (1 - t) * y + t * t * circK k x y = circK k (t * x) (t * y) := by
  unfold circK; constructive_arith

/-- Three players. -/
theorem multilinear3 (k t x y z : R) :
    (1 - t) * (1 - t) * t * (x + y + z)
      + (1 - t) * t * t * ((chain k [x, y]).aggregate + (chain k [x, z]).aggregate + (chain k [y, z]).aggregate)
      + t * t * t * (chain k [x, y, z]).aggregate = (chain k [t * x, t * y, t * z]).aggregate := by
  simp only [aggregate_cons, aggregate_nil]; unfold circK; constructive_arith

end Ring

/-! ## 5. Fields: Kelly's fraction, Elo, Shapley and Banzhaf -/

section Field
/-- Numbers for this section: rationals (the 1/2, 1/3, 1/6 weights need characteristic 0). -/
abbrev K := Moves.Fraction

/-- Kelly's fraction f = p − q/b makes the win lift p(1 + b) (= p/π, π = 1/(1 + b)). -/
theorem kelly_win_lift (p b : K) (hb : b ≠ 0) : 1 + b * (p - (1 - p) / b) = p * (1 + b) := by
  constructive_arith

/-- … and the loss lift q(1 + b)/b (= q/(1 − π)). -/
theorem kelly_loss_lift (p b : K) (hb : b ≠ 0) :
    1 - (p - (1 - p) / b) = (1 - p) * (1 + b) / b := by constructive_arith

/-- The bookmaker's chance π = 1/(1 + b): the win lift is your chance over theirs. -/
theorem kelly_ratio (p b : K) (hb : b ≠ 0) :
    1 + b * (p - (1 - p) / b) = p / (1 / (1 + b)) := by
  rw [kelly_win_lift p b hb]; constructive_arith

/-- First-order condition: d/df [p log(1 + bf) + q log(1 − f)] = pb/(1 + bf) − q/(1 − f) vanishes. -/
theorem kelly_foc (p b : K) (hb : b ≠ 0) (h1 : 1 + b ≠ 0) (hp : p ≠ 0) (hq : 1 - p ≠ 0) :
    p * b / (1 + b * (p - (1 - p) / b)) - (1 - p) / (1 - (p - (1 - p) / b)) = 0 := by
  rw [kelly_win_lift p b hb, kelly_loss_lift p b hb]
  have e1 : p * b / (p * (1 + b)) = b / (1 + b) := by constructive_arith
  have e2 : (1 - p) / ((1 - p) * (1 + b) / b) = b / (1 + b) := by constructive_arith
  rw [e1, e2]; constructive_arith

/-- Odds multiply along a chain, so odds − 1 combines by the circle operation. -/
theorem odds_circ (O₁ O₂ : K) : (O₁ - 1) ◯ (O₂ - 1) = O₁ * O₂ - 1 := circ_sub_one O₁ O₂

/-- The edge 2P − 1 written in odds. -/
def edge (O : K) : K := (O - 1) / (O + 1)

/-- The win chance written in odds. -/
def prob (O : K) : K := O / (1 + O)

theorem edge_prob (O : K) (h : O + 1 ≠ 0) : edge O = 2 * prob O - 1 := by
  unfold edge prob
  have : 1 + O = O + 1 := by constructive_arith
  rw [this]; constructive_arith

/-- Edges compose like relativistic velocities: landscape point (k, q) = (0, −1). -/
theorem edge_compose (O₁ O₂ : K) (h1 : O₁ + 1 ≠ 0) (h2 : O₂ + 1 ≠ 0) (h12 : O₁ * O₂ + 1 ≠ 0) :
    edge (O₁ * O₂) = (edge O₁ + edge O₂) / (1 + edge O₁ * edge O₂) := by
  unfold edge
  have hd : 1 + (O₁ - 1) / (O₁ + 1) * ((O₂ - 1) / (O₂ + 1))
      = 2 * (O₁ * O₂ + 1) / ((O₁ + 1) * (O₂ + 1)) := by constructive_arith
  have hn : (O₁ - 1) / (O₁ + 1) + (O₂ - 1) / (O₂ + 1)
      = 2 * (O₁ * O₂ - 1) / ((O₁ + 1) * (O₂ + 1)) := by constructive_arith
  rw [hd, hn]
  have h3 : (O₁ + 1) * (O₂ + 1) ≠ 0 := by constructive_arith
  constructive_arith

/-- The odds are the edge's lift (1 + s)/(1 − s): relativity's Doppler factor squared. -/
theorem odds_is_lift (O : K) (h : O + 1 ≠ 0) : (1 + edge O) / (1 - edge O) = O := by
  unfold edge
  have e1 : 1 + (O - 1) / (O + 1) = 2 * O / (O + 1) := by constructive_arith
  have e2 : 1 - (O - 1) / (O + 1) = 2 / (O + 1) := by constructive_arith
  rw [e1, e2]; constructive_arith

/-- Win chances compose by p₁p₂/(p₁p₂ + q₁q₂). -/
theorem prob_compose (O₁ O₂ : K) (h1 : 1 + O₁ ≠ 0) (h2 : 1 + O₂ ≠ 0) (h12 : 1 + O₁ * O₂ ≠ 0) :
    prob (O₁ * O₂) = prob O₁ * prob O₂ /
      (prob O₁ * prob O₂ + (1 - prob O₁) * (1 - prob O₂)) := by
  unfold prob
  have e : O₁ / (1 + O₁) * (O₂ / (1 + O₂)) + (1 - O₁ / (1 + O₁)) * (1 - O₂ / (1 + O₂))
      = (1 + O₁ * O₂) / ((1 + O₁) * (1 + O₂)) := by constructive_arith
  rw [e]
  have h3 : (1 + O₁) * (1 + O₂) ≠ 0 := by constructive_arith
  constructive_arith

/-! ### Shapley values of the dial game -/

/-- Two players: each gets their own value plus half the corner. -/
def shapley2 (k x y : K) : K := (((chain k [x]).aggregate - 0) + ((chain k [x, y]).aggregate - (chain k [y]).aggregate)) / 2

/-- **What a player adds to a group already worth Y is their own value times the group's slope**:
    (x ◯ₖ Y) − Y = (1 + k·Y)·x. Each index below averages these. -/
theorem marginal_eq_slope_mul (k x Y : K) : circK k x Y - Y = (1 + k * Y) * x := by
  rw [circK_comm, show circK k Y x = (1 + k * Y) * x + Y from Moves.compose_apply k Y x]; constructive_ring

theorem shapley2_eq (k x y : K) : shapley2 k x y = x + k * x * y / 2 := by
  unfold shapley2; simp only [aggregate_cons, aggregate_nil, circK_zero, marginal_eq_slope_mul]; constructive_arith

theorem shapley2_efficient (k x y : K) : shapley2 k x y + shapley2 k y x = (chain k [x, y]).aggregate := by
  rw [shapley2_eq, shapley2_eq]; simp only [aggregate_cons, aggregate_nil]; unfold circK; constructive_arith

/-- k = −1, "some cause strikes": each cause keeps its own chance minus half the overlap
    (the actuarial UDD split). -/
theorem shapley2_union (x y : K) : shapley2 (-1) x y = x - x * y / 2 := by
  rw [shapley2_eq]; constructive_arith

/-- Three players, by the permutation average (orders weighted 2, 1, 1, 2 out of 6). -/
def shapley3 (k x y z : K) : K :=
  (2 * (chain k [x]).aggregate + ((chain k [x, y]).aggregate - (chain k [y]).aggregate) + ((chain k [x, z]).aggregate - (chain k [z]).aggregate)
    + 2 * ((chain k [x, y, z]).aggregate - (chain k [y, z]).aggregate)) / 6

/-- Closed form: x·(1 + k·e₁/2 + k²·e₂/3) over the other two: each corner shared equally. -/
theorem fair_share_of_three_players_equal_shared_corner_sum (k x y z : K) :
    shapley3 k x y z = x * (1 + k * (y + z) / 2 + k * k * (y * z) / 3) := by
  unfold shapley3; simp only [aggregate_cons, aggregate_nil, circK_zero, marginal_eq_slope_mul, slope_of_circK_equal_product_of_slopes]; constructive_arith

theorem shapley3_efficient (k x y z : K) :
    shapley3 k x y z + shapley3 k y x z + shapley3 k z x y = (chain k [x, y, z]).aggregate := by
  rw [fair_share_of_three_players_equal_shared_corner_sum, fair_share_of_three_players_equal_shared_corner_sum, fair_share_of_three_players_equal_shared_corner_sum]; simp only [aggregate_cons, aggregate_nil]; unfold circK; constructive_arith

/-- Corner by corner: singletons whole, each pair corner k·xy halved, the triple k²xyz in thirds. -/
theorem shapley3_corners (k x y z : K) :
    shapley3 k x y z = x + (k * x * y) / 2 + (k * x * z) / 2 + (k * k * x * y * z) / 3 := by
  rw [fair_share_of_three_players_equal_shared_corner_sum]; constructive_arith

/-- Bonus ratios φᵢ/xᵢ differ by (x₂ − x₁)(k/2 + k²x₃/3): it is your partners' size that counts. -/
theorem bonus_gap (k x y z : K) :
    (1 + k * (y + z) / 2 + k * k * (y * z) / 3) - (1 + k * (x + z) / 2 + k * k * (x * z) / 3)
      = (y - x) * (k / 2 + k * k * z / 3) := by constructive_arith

/-- Banzhaf value, three players: the dial at half participation. -/
def banzhaf3 (k x y z : K) : K :=
  ((chain k [x]).aggregate + ((chain k [x, y]).aggregate - (chain k [y]).aggregate) + ((chain k [x, z]).aggregate - (chain k [z]).aggregate)
    + ((chain k [x, y, z]).aggregate - (chain k [y, z]).aggregate)) / 4

theorem banzhaf3_eq (k x y z : K) : banzhaf3 k x y z = x * (1 + k * y / 2) * (1 + k * z / 2) := by
  unfold banzhaf3; simp only [aggregate_cons, aggregate_nil, circK_zero, marginal_eq_slope_mul, slope_of_circK_equal_product_of_slopes]; constructive_arith

end Field

/-- With synergy (k ≥ 0) the bigger player gets the smaller bonus ratio. -/
theorem bigger_smaller_bonus {k x y z : Moves.Fraction} (hk : 0 ≤ k) (hz : 0 ≤ z) (hxy : y ≤ x) :
    (1 + k * (y + z) / 2 + k * k * (y * z) / 3) ≤ (1 + k * (x + z) / 2 + k * k * (x * z) / 3) := by
  have h := bonus_gap k x y z
  have hc : 0 ≤ k / 2 + k * k * z / 3 := by
    have := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg hk hk) hz; constructive_arith
  have := OrderedFieldFacts.mul_nonneg (by constructive_arith : (0:Moves.Fraction) ≤ x - y) hc
  constructive_arith

/-! ## 6. Multiplicative weights over many rounds (two experts, Moves.Fraction) -/

/-- Run the weights through a list of rounds (gain of expert 1, gain of expert 2). -/
def run (ε : Moves.Fraction) : List (Moves.Fraction × Moves.Fraction) → Moves.Fraction × Moves.Fraction → Moves.Fraction × Moves.Fraction
  | [], w => w
  | (g, h) :: rest, (u, v) => run ε rest (u * (1 + ε * g), v * (1 + ε * h))

/-- The algorithm's growth: the product of (1 + ε·rₜ), rₜ its expected gain in round t. -/
def algFactor (ε : Moves.Fraction) : List (Moves.Fraction × Moves.Fraction) → Moves.Fraction × Moves.Fraction → Moves.Fraction
  | [], _ => 1
  | (g, h) :: rest, (u, v) =>
      (1 + ε * ((u * g + v * h) / (u + v))) * algFactor ε rest (u * (1 + ε * g), v * (1 + ε * h))

/-- Expert 1's own growth: the product of (1 + ε·gₜ). -/
def expertFactor (ε : Moves.Fraction) : List (Moves.Fraction × Moves.Fraction) → Moves.Fraction
  | [] => 1
  | (g, _) :: rest => (1 + ε * g) * expertFactor ε rest

/-- Every round keeps both lifts positive (|ε·g| < 1). -/
def Good (ε : Moves.Fraction) (rounds : List (Moves.Fraction × Moves.Fraction)) : Prop :=
  ∀ p ∈ rounds, 0 < 1 + ε * p.1 ∧ 0 < 1 + ε * p.2

theorem run_total (ε : Moves.Fraction) : ∀ (rounds : List (Moves.Fraction × Moves.Fraction)) (u v : Moves.Fraction), 0 < u → 0 < v →
    Good ε rounds → (run ε rounds (u, v)).1 + (run ε rounds (u, v)).2 = (u + v) * algFactor ε rounds (u, v)
  | [], u, v, _, _, _ => by simp only [run, algFactor]; constructive_arith
  | (g, h) :: rest, u, v, hu, hv, hg => by
    have hgh := hg (g, h) (by simp)
    have hrest : Good ε rest := fun p hp => hg p (by simp [hp])
    have hu' : 0 < u * (1 + ε * g) := OrderedFieldFacts.mul_pos hu hgh.1
    have hv' : 0 < v * (1 + ε * h) := OrderedFieldFacts.mul_pos hv hgh.2
    simp only [run, algFactor]
    rw [run_total ε rest _ _ hu' hv' hrest]
    have hne : u + v ≠ 0 := by constructive_arith
    have : u * (1 + ε * g) + v * (1 + ε * h) = (u + v) * (1 + ε * ((u * g + v * h) / (u + v))) := by
      constructive_arith
    rw [this]; constructive_arith

theorem run_expert (ε : Moves.Fraction) : ∀ (rounds : List (Moves.Fraction × Moves.Fraction)) (u v : Moves.Fraction),
    (run ε rounds (u, v)).1 = u * expertFactor ε rounds
  | [], u, v => by simp only [run, expertFactor]; constructive_arith
  | (g, h) :: rest, u, v => by
    simp only [run, expertFactor]; rw [run_expert ε rest]; constructive_arith

theorem run_pos (ε : Moves.Fraction) : ∀ (rounds : List (Moves.Fraction × Moves.Fraction)) (u v : Moves.Fraction), 0 < u → 0 < v →
    Good ε rounds → 0 < (run ε rounds (u, v)).2
  | [], u, v, _, hv, _ => by simp only [run]; exact hv
  | (g, h) :: rest, u, v, hu, hv, hg => by
    have hgh := hg (g, h) (by simp)
    simp only [run]
    exact run_pos ε rest _ _ (OrderedFieldFacts.mul_pos hu hgh.1) (OrderedFieldFacts.mul_pos hv hgh.2)
      (fun p hp => hg p (by simp [hp]))

/-- The lifted regret bound: starting from equal weights, the best expert's growth is at most
    2 = n times the algorithm's. Taking logs gives Σ log(1 + ε g) ≤ Σ log(1 + ε r) + log 2. -/
theorem lifted_regret (ε : Moves.Fraction) (rounds : List (Moves.Fraction × Moves.Fraction)) (hg : Good ε rounds) :
    expertFactor ε rounds ≤ 2 * algFactor ε rounds (1, 1) := by
  have t := run_total ε rounds 1 1 (by decide) (by decide) hg
  have e := run_expert ε rounds 1 1
  have p := run_pos ε rounds 1 1 (by decide) (by decide) hg
  constructive_arith

end GameTheory
