/-
  Tests of Lean_3_3_3_4_5__HiddenOrderForcesAdding: a far mix of branches, a rule applied here, and the two in either order.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalCompositionTest.SmallTables

open HiddenOrderForcesAdding SmallTables

/-! ## A far mix -/

/-- Two branches, each an arrow of two numbers. -/
private def twoArrows : Fin 2 → Fin 2 → Int := ofRows [[1, 10], [5, 7]]

-- (1 + 2·5, 10 + 2·7), then (3·1 − 5, 3·10 − 7), then (4·5, 4·7). With only the second branch listed, its share alone.
#guard rowsOf (n := 2) (mix [0, 1] (ofRows [[1, 2], [3, -1], [0, 4]] : Fin 3 → Fin 2 → Int) twoArrows) = [[11, 24], [-2, 23], [20, 28]]
#guard rowsOf (n := 2) (mix [1] (ofRows [[1, 2], [3, -1], [0, 4]] : Fin 3 → Fin 2 → Int) twoArrows) = [[10, 14], [-5, -7], [20, 28]]

-- The weights of u + v and u − v.
#guard [(false, false), (false, true), (true, false), (true, true)].map (fun at_ => sumAndDifference at_.1 at_.2) = [1, 1, 1, -1]

/-! ## What is written, in either order -/

/-- The rule here: one number, the product of an arrow's two. -/
private def product (arrow : Fin 2 → Int) : Fin 1 → Int := fun _ => arrow 0 * arrow 1

/-- The far mix of the two branches. -/
private def farMix : Fin 2 → Fin 2 → Int := ofRows [[1, 2], [3, -1]]

/-- Has the rule been applied, and the rows as they stand. -/
private def rowsNow (table : Table (Fin 2) (Fin 2) (Fin 1)) : Bool × List (List Int) :=
  table.elim (fun before => (false, rowsOf before)) fun after => (true, rowsOf after)

-- 1·10 and 5·7. Applied once: a second time nothing changes.
#guard rowsNow (write product [0, 1] farMix (.inl twoArrows) .here) = (true, [[10], [35]])
#guard rowsNow (write product [0, 1] farMix (.inr (ofRows [[10], [35]])) .here) = (true, [[10], [35]])
-- The mix before the rule, and after it: 10 + 2·35 and 3·10 − 35.
#guard rowsNow (write product [0, 1] farMix (.inl twoArrows) .there) = (false, [[11, 24], [-2, 23]])
#guard rowsNow (write product [0, 1] farMix (.inr (ofRows [[10], [35]])) .there) = (true, [[80], [-5]])

-- Nothing written; the rule first and then the mix; the mix first, and then 11·24 and −2·23.
#guard rowsNow (run product [0, 1] farMix twoArrows []) = (false, [[1, 10], [5, 7]])
#guard rowsNow (run product [0, 1] farMix twoArrows [.here, .there]) = (true, [[80], [-5]])
#guard rowsNow (run product [0, 1] farMix twoArrows [.there, .here]) = (true, [[264], [-46]])

/-- What is seen when an inspector reads sizes only: has the rule been applied, and the sizes. -/
private def sizesNow (table : Table (Fin 2) (Fin 2) (Fin 1)) : Bool × List (List Nat) :=
  (seen Int.natAbs table).elim (fun before => (false, [0, 1].map fun b => [0, 1].map (before b)))
    fun after => (true, [0, 1].map fun b => [0].map (after b))

#guard sizesNow (.inl (ofRows [[1, -2], [-3, 4]])) = (false, [[1, 2], [3, 4]])
#guard sizesNow (.inr (ofRows [[-6], [5]])) = (true, [[6], [5]])

/-! ## Is the order hidden? -/

/-- A rest and nothing else: seven, whatever is read. -/
private def seven (_ : Fin 2 → Int) : Fin 1 → Int := fun _ => 7

/-- One of the second branch less two of the first, on both branches. -/
private def oneLessTwo : Fin 2 → Fin 2 → Int := ofRows [[-2, 1], [-2, 1]]

-- A rest of 7 against weights −2 and 1: rule first, −14 + 7 = −7; mix first, 7. The sizes are alike, so only the sign gives the order away.
#guard rowsNow (run seven [0, 1] oneLessTwo twoArrows [.here, .there]) = (true, [[-7], [-7]])
#guard rowsNow (run seven [0, 1] oneLessTwo twoArrows [.there, .here]) = (true, [[7], [7]])
#guard sizesNow (run seven [0, 1] oneLessTwo twoArrows [.here, .there]) = sizesNow (run seven [0, 1] oneLessTwo twoArrows [.there, .here])
example : ¬ OrderHiddenFrom (fun _ page => if page then 1 else -2) (fun _ _ => False) id seven := fun hidden =>
  absurd (congrArg (fun table => table.elim (fun _ => 0) fun after => after false 0)
    (hidden (fun _ _ => 1) [.here, .there] [.there, .here] (.refl _) (.swap ..)
      (by unfold WriteOrder.Legal; simp) (by unfold WriteOrder.Legal; simp))) (by decide)

/-- Twice the first number less the second. -/
private def twiceLess (arrow : Fin 2 → Int) : Fin 1 → Int := fun _ => 2 * arrow 0 - arrow 1

-- A sum: 2·(u₀ + v₀) − (u₁ + v₁). A product isn't one: (1, 1) and (1, 1) give 1 and 1, and (2, 2) gives 4.
example : Adds twiceLess := fun u v => funext fun _ => by
  change 2 * (u 0 + v 0) - (u 1 + v 1) = (2 * u 0 - u 1) + (2 * v 0 - v 1); constructive_ring
example : ¬ Adds product := fun adds => absurd (congrFun (adds (fun _ => 1) fun _ => 1) 0) (by decide)
example : ¬ TradesPlaces product := fun trades =>
  absurd (congrFun (congrFun (trades (Fin 2) (Fin 2) [0, 1] (fun _ _ => 1) fun _ _ => 1) 0) 0) (by decide)
-- Traded by hand for one mix: 2·(1 + 2·5) − (10 + 2·7) = −2, and −8 + 2·3 = −2; 2·(−2) − 23 = −27, and 3·(−8) − 3 = −27.
#guard rowsOf (m := 2) (n := 1) (fun c => twiceLess (mix [0, 1] farMix twoArrows c)) = [[-2], [-27]]
#guard rowsOf (n := 1) (mix [0, 1] farMix fun b => twiceLess (twoArrows b)) = [[-2], [-27]]
example : TradesPlaces twiceLess := adding_trades_places fun u v => funext fun _ => by
  change 2 * (u 0 + v 0) - (u 1 + v 1) = (2 * u 0 - u 1) + (2 * v 0 - v 1); constructive_ring

-- With neither event first, the product shows the order: (1, 1) on both branches gives 2 and 0 one way, and 4 and 0 the other.
example : ¬ OrderHidden (fun _ _ => False) Int.natAbs product := fun hidden =>
  absurd (congrArg (fun table => table.elim (fun _ => 0) fun after => after false 0)
    (hidden (fun _ _ => 1) [.here, .there] [.there, .here] (.refl _) (.swap ..)
      (by unfold WriteOrder.Legal; simp) (by unfold WriteOrder.Legal; simp))) (by decide)
-- A sum hides it: the sum and the difference of the two branches, before the rule or after it.
private theorem twiceLess_run_eq (table : Bool → Fin 2 → Int) :
    run twiceLess [false, true] sumAndDifference table [.there, .here] =
      run twiceLess [false, true] sumAndDifference table [.here, .there] :=
  congrArg Sum.inr (funext fun branch => funext fun _ => by
    cases branch
    · change 2 * (1 * table false 0 + (1 * table true 0 + 0)) - (1 * table false 1 + (1 * table true 1 + 0)) =
        1 * (2 * table false 0 - table false 1) + (1 * (2 * table true 0 - table true 1) + 0)
      constructive_ring
    · change 2 * (1 * table false 0 + (-1 * table true 0 + 0)) - (1 * table false 1 + (-1 * table true 1 + 0)) =
        1 * (2 * table false 0 - table false 1) + (-1 * (2 * table true 0 - table true 1) + 0)
      constructive_ring)
example : OrderHidden (fun _ _ => False) Int.natAbs twiceLess := fun table _ _ both both' _ _ => by
  rcases eq_or_eq_of_perm both with e | e <;> rcases eq_or_eq_of_perm both' with e' | e' <;> rw [e, e'] <;> simp only [twiceLess_run_eq]
-- With the event here before the far one, only one order is legal, so there is nothing to tell apart.
example : OrderHidden (fun x y => x = .here ∧ y = .there) Int.natAbs product := fun _ l l' both both' legal legal' => by
  have only : ∀ {l : List Step}, l.Perm [.here, .there] →
      WriteOrder.Legal (fun x y => x = .here ∧ y = .there) l → l = [.here, .there] :=
    fun both legal => (eq_or_eq_of_perm both).elim id fun turned => by
      rw [turned] at legal; exact absurd ⟨rfl, rfl⟩ (List.rel_of_pairwise_cons legal (.head _))
  rw [only both legal, only both' legal']
