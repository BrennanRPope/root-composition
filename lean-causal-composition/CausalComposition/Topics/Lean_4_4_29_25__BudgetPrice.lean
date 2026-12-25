/-
  4.4.29.25 The price of the cell budget. The exact pieces
  =========================================================

  Companion: topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_25__budget-price/README.md and its checks.py.
  Core Lean only (no mathlib), no `sorry`. Over any commutative ring. Proved:
    1. the supply budget's shadow price is the potential difference: on one link with conductance K carrying supply ρ,
       the best cost E satisfies 2K·E = ρ²; one more unit ε raises it by exactly Δ·ε plus ε²/(2K), where K·Δ = ρ is the
       price (clock-offset) difference across the link (`shadow_price_is_potential`);
    2. the frame budget's price: with frame sync's fair cost (cross term c = −2b) and the budget imposed, the stationary
       equation for the rulers leaves price = push on the rulers (`frame_budget_price`); with no push, the price is 0
       (`frame_budget_free`);
    3. only relative prices are real: shifting every clock (price) by the same amount changes no cost when supply and
       demand balance (`numeraire`);
    4. mutual sync is a potential game: a player's change of cost is exactly the change of one shared potential
       (`potential_game`), and its best response is the cheapest place for it, by exactly 4K·t² (`best_response_cheapest`);
    5. what prices can't settle: repricing never changes the product of exchange rates around a loop
       (`loop_unchanged_by_prices`), and rates that come from prices multiply to one around any loop (`gradient_loop_one`).
-/
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace BudgetPrice
open Lean.Grind

variable {R : Type} [CommRing R]

/-- One link, conductance K, supply ρ: best cost E₁ with 2K·E₁ = ρ², and E₂ with 2K·E₂ = (ρ + ε)². With the price
    difference Δ across the link (K·Δ = ρ), the extra cost of ε more supply is Δ·ε plus ε²/(2K), exactly. -/
theorem shadow_price_is_potential (K ρ ε Δ E₁ E₂ : R) (h1 : (K + K) * E₁ = ρ * ρ)
    (h2 : (K + K) * E₂ = (ρ + ε) * (ρ + ε)) (hΔ : K * Δ = ρ) :
    (K + K) * (E₂ - E₁) = (K + K) * Δ * ε + ε * ε := by
  calc (K + K) * (E₂ - E₁) = (K + K) * E₂ - (K + K) * E₁ := by constructive_arith
    _ = (ρ + ε) * (ρ + ε) - ρ * ρ := by rw [h2, h1]
    _ = (ρ + ρ) * ε + ε * ε := by constructive_arith
    _ = (K * Δ + K * Δ) * ε + ε * ε := by rw [← hΔ]
    _ = (K + K) * Δ * ε + ε * ε := by constructive_arith

/-- Frame sync's stationary ruler equation with the budget imposed (the rulers' and the clock's slopes then agree, ℓ):
    c·ℓ + 2b·ℓ + price = push. With the fair cross term c = −2b, price = push. -/
theorem frame_budget_price (b c ℓ price push : R) (hc : c = -(b + b))
    (h : c * ℓ + (b + b) * ℓ + price = push) : price = push := by
  rw [hc] at h; constructive_arith

/-- Nothing pushing on the rulers: the budget's price is zero (it is kept for free). -/
theorem frame_budget_free (b c ℓ price : R) (hc : c = -(b + b))
    (h : c * ℓ + (b + b) * ℓ + price = 0) : price = 0 :=
  frame_budget_price b c ℓ price 0 hc h

/-- Two cells, sync cost K·(x − y)², supplies ρ and σ that balance (ρ + σ = 0): shifting both clocks (prices) by s
    changes nothing. Only relative prices are real. -/
theorem numeraire (K ρ σ x y s : R) (h : ρ + σ = 0) :
    K * ((x + s) - (y + s)) * ((x + s) - (y + s)) - ρ * (x + s) - σ * (y + s)
      = K * (x - y) * (x - y) - ρ * x - σ * y := by
  calc K * ((x + s) - (y + s)) * ((x + s) - (y + s)) - ρ * (x + s) - σ * (y + s)
        = K * (x - y) * (x - y) - ρ * x - σ * y - (ρ + σ) * s := by constructive_arith
    _ = K * (x - y) * (x - y) - ρ * x - σ * y := by rw [h]; constructive_arith

/-- A cell with four neighbours (a, b, d, e) and supply ρ, its cost K·Σ(x − n)² − ρ·x; Q is everything in the shared
    potential that doesn't involve this cell. Moving from x to y changes its own cost exactly as much as the potential. -/
theorem potential_game (K ρ a b d e Q x y : R) :
    (K * ((y - a) * (y - a) + (y - b) * (y - b) + (y - d) * (y - d) + (y - e) * (y - e)) - ρ * y)
      - (K * ((x - a) * (x - a) + (x - b) * (x - b) + (x - d) * (x - d) + (x - e) * (x - e)) - ρ * x)
    = (K * ((y - a) * (y - a) + (y - b) * (y - b) + (y - d) * (y - d) + (y - e) * (y - e)) - ρ * y + Q)
      - (K * ((x - a) * (x - a) + (x - b) * (x - b) + (x - d) * (x - d) + (x - e) * (x - e)) - ρ * x + Q) := by
  constructive_arith

/-- The best response (2K·Σ(x − n) = ρ): any other choice x + t costs exactly 4K·t² more. -/
theorem best_response_cheapest (K ρ a b d e x t : R)
    (h : (K + K) * ((x - a) + (x - b) + (x - d) + (x - e)) = ρ) :
    K * (((x + t) - a) * ((x + t) - a) + ((x + t) - b) * ((x + t) - b) + ((x + t) - d) * ((x + t) - d)
        + ((x + t) - e) * ((x + t) - e)) - ρ * (x + t)
      = K * ((x - a) * (x - a) + (x - b) * (x - b) + (x - d) * (x - d) + (x - e) * (x - e)) - ρ * x
        + (K + K + K + K) * t * t := by
  calc K * (((x + t) - a) * ((x + t) - a) + ((x + t) - b) * ((x + t) - b) + ((x + t) - d) * ((x + t) - d)
        + ((x + t) - e) * ((x + t) - e)) - ρ * (x + t)
        = K * ((x - a) * (x - a) + (x - b) * (x - b) + (x - d) * (x - d) + (x - e) * (x - e)) - ρ * x
          + t * ((K + K) * ((x - a) + (x - b) + (x - d) + (x - e))) - t * ρ + (K + K + K + K) * t * t := by constructive_arith
    _ = K * ((x - a) * (x - a) + (x - b) * (x - b) + (x - d) * (x - d) + (x - e) * (x - e)) - ρ * x
          + t * ρ - t * ρ + (K + K + K + K) * t * t := by rw [h]
    _ = K * ((x - a) * (x - a) + (x - b) * (x - b) + (x - d) * (x - d) + (x - e) * (x - e)) - ρ * x
          + (K + K + K + K) * t * t := by constructive_arith

/-- Exchange rates r around a three-cell loop, repriced by local prices q (new rate s with s_ij·q_i = r_ij·q_j): the
    loop's product is unchanged. No repricing removes a turn held around a loop. -/
theorem loop_unchanged_by_prices (r₁₂ r₂₃ r₃₁ s₁₂ s₂₃ s₃₁ q₁ q₂ q₃ : R)
    (h1 : s₁₂ * q₁ = r₁₂ * q₂) (h2 : s₂₃ * q₂ = r₂₃ * q₃) (h3 : s₃₁ * q₃ = r₃₁ * q₁) :
    s₁₂ * s₂₃ * s₃₁ * (q₁ * q₂ * q₃) = r₁₂ * r₂₃ * r₃₁ * (q₁ * q₂ * q₃) := by
  calc s₁₂ * s₂₃ * s₃₁ * (q₁ * q₂ * q₃) = (s₁₂ * q₁) * (s₂₃ * q₂) * (s₃₁ * q₃) := by constructive_arith
    _ = (r₁₂ * q₂) * (r₂₃ * q₃) * (r₃₁ * q₁) := by rw [h1, h2, h3]
    _ = r₁₂ * r₂₃ * r₃₁ * (q₁ * q₂ * q₃) := by constructive_arith

/-- Rates that come from prices (s_ij·q_i = q_j), with the prices' product invertible: around a loop they multiply to
    one. No arbitrage is left. -/
theorem gradient_loop_one (s₁₂ s₂₃ s₃₁ q₁ q₂ q₃ w : R)
    (h1 : s₁₂ * q₁ = q₂) (h2 : s₂₃ * q₂ = q₃) (h3 : s₃₁ * q₃ = q₁) (hw : w * (q₁ * q₂ * q₃) = 1) :
    s₁₂ * s₂₃ * s₃₁ = 1 := by
  have hp : s₁₂ * s₂₃ * s₃₁ * (q₁ * q₂ * q₃) = q₁ * q₂ * q₃ := by
    calc s₁₂ * s₂₃ * s₃₁ * (q₁ * q₂ * q₃) = (s₁₂ * q₁) * (s₂₃ * q₂) * (s₃₁ * q₃) := by constructive_arith
      _ = q₂ * q₃ * q₁ := by rw [h1, h2, h3]
      _ = q₁ * q₂ * q₃ := by constructive_arith
  calc s₁₂ * s₂₃ * s₃₁ = s₁₂ * s₂₃ * s₃₁ * (w * (q₁ * q₂ * q₃)) := by rw [hw]; constructive_arith
    _ = w * (s₁₂ * s₂₃ * s₃₁ * (q₁ * q₂ * q₃)) := by constructive_arith
    _ = w * (q₁ * q₂ * q₃) := by rw [hp]
    _ = 1 := hw

end BudgetPrice
