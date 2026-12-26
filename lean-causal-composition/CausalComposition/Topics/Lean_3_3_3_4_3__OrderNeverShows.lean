/-
  3.3.3.4.3 The order of far-apart events never shows, with quantum odds
  ======================================================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_3__order-never-shows/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  Main theorem, `far_apart_order_never_shows`: for any "happened before", any finite number of pairs and any table of agreement shares given as fractions, there is a
  log of pairs with one fixed start in each run whose whole table is exactly those shares, and every legal write order gives that same table, wired settings included.

  How. The log is built outright (`shareLog`): each pair has a coin and a number below n, and its ends agree when the number is below k.
  1. Fix the answers first. They settle every setting, and then each pair asks about its own coin and number only (`answers_pair_by_pair`, `fits_both_ends`).
  2. Count one pair: K or n − K of the 2n choices (`one_pair_count`), the same argument for every share.
  3. Pairs multiply (`count_is_a_product`), so `table_is_the_shares`.
  4. The write order: `PairsInASquare.every_legal_order_same_table`, whose even coin is now proved (`starts_even`).

  Corollaries. `each_pair_table`, `each_end_even`: one pair at a time. `quantum_odds_and_no_order`: at whole-number arrows as settings the counts are the squares of the tied pair's
  amplitudes. `score_past_two`: 478/169. `score_near_the_limit`: 8 − s² = 4/h² for h as large as you like. `crossed_is_not_flat_in_one_direction`,
  `two_legal_orders`, `on_the_crossed_order`: the statement isn't only about flat light cones in one direction of space.

  Put in by hand: the shares, the even coin, a start nobody reads. Known: the odds, and one bit sent along a pair giving them. See the page's Known vs new.
-/
import CausalComposition.Topics.Lean_3_3_3_4_2__PairsInASquare
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_9_2_5_3_6__Necklaces

namespace OrderNeverShows

open WriteOrder PairsInASquare

variable {P S : Type} [DecidableEq P]

/-! ## The log, built outright -/

/-- The two ends of pair p: (p, false) and (p, true). -/
abbrev End (P : Type) := P × Bool

/-- A start: for each pair, a coin and a number. -/
abbrev Start (P : Type) := P → Bool × Nat

/-- Turn over pair p's coin. -/
def turnCoin (p : P) (s : Start P) : Start P := fun q => if q = p then (!(s q).1, (s q).2) else s q

/-- **The log.** Pair p's two ends agree when its number is below k p a b, with a and b the settings at its two ends. -/
def shareLog (k : P → S → S → Nat) (setting : Rec (End P) S → End P → S) : Pairs (End P) P S (Start P) where
  pair := Prod.fst
  side := Prod.snd
  partner e := (e.1, !e.2)
  partner_partner e := by simp only [Bool.not_not]
  pair_partner _ := rfl
  side_partner _ := rfl
  only_two e e' h := by
    obtain ⟨p, a⟩ := e; obtain ⟨q, b⟩ := e'
    cases (h : p = q)
    cases a <;> cases b <;> first | exact .inl rfl | exact .inr rfl
  coin s p := (s p).1
  agree s p a b := decide ((s p).2 < k p a b)
  flip := turnCoin
  coin_flip p s q := by unfold turnCoin; by_cases h : q = p <;> simp only [h, ite_true, ite_false]
  agree_flip p s := by
    funext q a b; unfold turnCoin; by_cases h : q = p <;> simp only [h, ite_true, ite_false]
  setting := setting

/-- Give pair p the coin and number c. -/
def put (p : P) (c : Bool × Nat) (s : Start P) : Start P := fun q => if q = p then c else s q

/-- Every start that takes its coin and number for each pair from the list cs. -/
def startsFrom (cs : List (Bool × Nat)) : List P → List (Start P)
  | [] => [fun _ => (false, 0)]
  | p :: ps => cs.flatMap fun c => (startsFrom cs ps).map (put p c)

/-- Each side of a coin with each number below n: 2n in all, each once. -/
def coinAndNumber (n : Nat) : List (Bool × Nat) := (List.range n).map (Prod.mk false) ++ (List.range n).map (Prod.mk true)

omit [DecidableEq P] in
theorem same_factor_each_pair (m : Nat) : ∀ ps : List P, (ps.map fun _ => m).prod = m ^ ps.length
  | [] => rfl
  | _ :: ps => by rw [List.map_cons, List.prod_cons, same_factor_each_pair m ps, List.length_cons, Nat.pow_succ, Nat.mul_comm]

-- `none_counted` (a question that nobody answers yes to counts nobody): same statement as
-- `Moves.ProofGolf.Necklaces.countP_eq_zero_of_forall_false`, kept there (one proof per fact, Dec 26, 2026).

/-- One side of the box: the first pair's choices, times everything else. -/
theorem count_one_side (Q A : Start P → Bool) (C : Bool × Nat → Bool) (p : P) (all : List (Start P))
    (h : ∀ c, Q ∘ put p c = fun s => C c && A s) : ∀ cs : List (Bool × Nat),
    (cs.flatMap fun c => all.map (put p c)).countP Q = cs.countP C * all.countP A
  | [] => by show 0 = 0 * _; rw [Nat.zero_mul]
  | c :: cs => by
    have one : all.countP (Q ∘ put p c) = (if C c = true then 1 else 0) * all.countP A := by
      rw [h c]
      cases C c with
      | true => show all.countP (fun s => true && A s) = 1 * _; simp only [Bool.true_and, Nat.one_mul]
      | false => show all.countP (fun s => false && A s) = 0 * _; simp only [Bool.false_and, Nat.zero_mul]; exact Moves.ProofGolf.Necklaces.countP_eq_zero_of_forall_false fun _ _ => rfl
    rw [List.flatMap_cons, List.countP_append, List.countP_map, one, count_one_side Q A C p all h cs, List.countP_cons, Nat.add_mul, Nat.add_comm]

/-- **Pairs are counted one at a time.** If a question asks each pair about its own coin and number only, the number of starts that
answer yes is the product of the pairs' own counts. Shape: a box, one side for each pair. -/
theorem count_is_a_product (C : P → Bool × Nat → Bool) (cs : List (Bool × Nat)) : ∀ ps : List P, ps.Nodup →
    (startsFrom cs ps).countP (fun s => ps.all fun p => C p (s p)) = (ps.map fun p => cs.countP (C p)).prod
  | [], _ => rfl
  | p :: ps, nd => by
    obtain ⟨hp, nd'⟩ := List.nodup_cons.1 nd
    rw [List.map_cons, List.prod_cons, ← count_is_a_product C cs ps nd']
    refine count_one_side _ _ (C p) p _ (fun c => funext fun s => ?_) cs
    have rest : ∀ l : List P, (∀ q ∈ l, q ≠ p) → (l.all fun q => C q (put p c s q)) = l.all fun q => C q (s q) := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons q l il =>
        intro h
        show (C q (put p c s q) && _) = (C q (s q) && _)
        rw [il fun r hr => h r (List.mem_cons_of_mem _ hr)]
        unfold put; rw [ite_eq_right (h q (List.mem_cons_self ..))]
    show (C p (put p c s p) && _) = _
    rw [rest ps fun q hq e => hp (e ▸ hq)]; unfold put; rw [ite_eq_left rfl]

/-- Turning over one pair's coin sends the starts to themselves, in another order. -/
theorem starts_even {cs : List (Bool × Nat)} (even : (cs.map fun c => (!c.1, c.2)).Perm cs) (q : P) : ∀ ps : List P, q ∈ ps → ps.Nodup →
    ((startsFrom cs ps).map (turnCoin q)).Perm (startsFrom cs ps)
  | [], h, _ => absurd h (List.not_mem_nil)
  | p :: ps, h, nd => by
    obtain ⟨hp, nd'⟩ := List.nodup_cons.1 nd
    show ((cs.flatMap fun c => (startsFrom cs ps).map (put p c)).map (turnCoin q)).Perm (cs.flatMap fun c => (startsFrom cs ps).map (put p c))
    rw [List.map_flatMap]
    by_cases e : q = p
    · have step : ∀ c, ((startsFrom cs ps).map (put p c)).map (turnCoin q) = (startsFrom cs ps).map (put p (!c.1, c.2)) := by
        intro c
        rw [List.map_map]; refine congrArg (fun f => List.map f _) (funext fun s => funext fun r => ?_)
        show turnCoin q (put p c s) r = put p (!c.1, c.2) s r
        unfold turnCoin put; rw [e]; by_cases hr : r = p <;> simp only [hr, ite_true, ite_false]
      simp only [step]
      have := even.flatMap_right fun c => (startsFrom cs ps).map (put p c)
      rw [List.flatMap_map] at this
      exact this
    · have hq : q ∈ ps := (List.mem_cons.1 h).resolve_left e
      have ih := starts_even even q ps hq nd'
      have step : ∀ c, ((startsFrom cs ps).map (put p c)).map (turnCoin q) = ((startsFrom cs ps).map (turnCoin q)).map (put p c) := by
        intro c
        rw [List.map_map, List.map_map]; refine congrArg (fun f => List.map f _) (funext fun s => funext fun r => ?_)
        show turnCoin q (put p c s) r = put p c (turnCoin q s) r
        unfold turnCoin put
        by_cases hr : r = p
        · simp only [hr, ite_true, ite_eq_right (Ne.symm e)]
        · simp only [ite_eq_right hr]
      simp only [step]
      generalize startsFrom cs ps = all at ih
      generalize List.map (turnCoin q) all = all' at ih
      clear step even
      induction cs with
      | nil => exact .nil
      | cons c cs ic => rw [List.flatMap_cons, List.flatMap_cons]; exact (ih.map _).append ic

theorem coin_even (n : Nat) : ((coinAndNumber n).map fun c => (!c.1, c.2)).Perm (coinAndNumber n) := by
  unfold coinAndNumber
  rw [List.map_append, List.map_map, List.map_map]
  exact List.perm_append_comm

theorem starts_length (n : Nat) : ∀ ps : List P, (startsFrom (coinAndNumber n) ps).length = (2 * n) ^ ps.length := by
  have two : (coinAndNumber n).length = 2 * n := by
    unfold coinAndNumber; rw [List.length_append, List.length_map, List.length_map, List.length_range, Nat.two_mul]
  have sum : ∀ (m : Nat) (cs : List (Bool × Nat)), (cs.map fun _ => m).sum = cs.length * m := by
    intro m cs
    induction cs with
    | nil => rw [List.length_nil, Nat.zero_mul]; rfl
    | cons c cs ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]
  intro ps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    show ((coinAndNumber n).flatMap fun c => (startsFrom (coinAndNumber n) ps).map (put p c)).length = _
    rw [List.length_flatMap]
    simp only [List.length_map]
    rw [sum, two, ih, List.length_cons, Nat.pow_succ, Nat.mul_comm]

/-! ## One pair: the count -/

/-- How many numbers below n are below K. -/
theorem count_below {K : Nat} : ∀ n, K ≤ n → (List.range n).countP (fun u => decide (u < K)) = K
  | 0, h => by rw [Nat.le_zero.1 h]; rfl
  | n + 1, h => by
    rw [List.range_succ, List.countP_append, List.countP_singleton]
    rcases Nat.lt_or_ge n K with l | g
    · have e : K = n + 1 := Nat.le_antisymm h l
      subst e
      have all : (List.range n).countP (fun u => decide (u < n + 1)) = (List.range n).length :=
        List.countP_eq_length.2 fun u hu => decide_eq_true (Nat.lt_succ_of_lt (List.mem_range.1 hu))
      rw [all, List.length_range, ite_eq_left (decide_eq_true l)]
    · rw [count_below n g, ite_eq_right (by rw [decide_eq_false (Nat.not_lt.2 g)]; intro c; cases c), Nat.add_zero]

/-- The agreement count, or its rest. -/
def share (K n : Nat) (same : Bool) : Nat := if same then K else n - K

/-- **One counting argument for every share.** Among the 2n choices of coin and number, those with one given side of the coin and with "the number is
below K" answered a given way are K, or the n − K left over. Shape: one row of n boxes, K of them marked. -/
theorem one_pair_count {K n : Nat} (h : K ≤ n) (w same : Bool) :
    (coinAndNumber n).countP (fun c => decide (c.1 = w) && decide (decide (c.2 < K) = same)) = share K n same := by
  have row : (List.range n).countP (fun u => decide (decide (u < K) = same)) = share K n same := by
    have yes := count_below n h
    cases same with
    | true =>
      have : (fun u : Nat => decide (decide (u < K) = true)) = fun u => decide (u < K) := by
        funext u; cases decide (u < K) <;> rfl
      rw [this]; exact yes
    | false =>
      have both := List.length_eq_countP_add_countP (fun u : Nat => decide (u < K)) (l := List.range n)
      have : (fun u : Nat => decide (decide (u < K) = false)) = fun u => decide (¬ decide (u < K) = true) := by
        funext u; cases decide (u < K) <;> rfl
      rw [this]
      rw [List.length_range, yes] at both
      exact (Nat.sub_eq_of_eq_add (by rw [Nat.add_comm]; exact both)).symm
  unfold coinAndNumber
  rw [List.countP_append, List.countP_map, List.countP_map]
  have side : ∀ b, (List.range n).countP ((fun c : Bool × Nat => decide (c.1 = w) && decide (decide (c.2 < K) = same)) ∘ Prod.mk b) =
      if b = w then share K n same else 0 := by
    intro b
    by_cases e : b = w
    · rw [ite_eq_left e, ← row]
      refine congrArg (fun f => List.countP f _) (funext fun u => ?_)
      show (decide (b = w) && _) = _
      rw [decide_eq_true e, Bool.true_and]
    · rw [ite_eq_right e]
      refine Moves.ProofGolf.Necklaces.countP_eq_zero_of_forall_false fun u _ => ?_
      show (decide (b = w) && _) = false
      rw [decide_eq_false e, Bool.false_and]
  rw [side, side]
  cases w <;> simp

/-! ## The answers fixed first, then the starts that give them -/

variable (k : P → S → S → Nat) (setting : Rec (End P) S → End P → S)

/-- The answer written at e, if e is written. -/
def answer (rec : Rec (End P) S) (e : End P) : Option Bool := (rec e).map Prod.fst

/-- The question "are the answers of these pairs v?" -/
def answersAre (ps : List P) (v : End P → Bool) (rec : Rec (End P) S) : Bool :=
  ps.all fun p => decide (answer rec (p, false) = some (v (p, false))) && decide (answer rec (p, true) = some (v (p, true)))

/-- Write the answer v e at e, whatever the start says. -/
def writeGiven (v : End P → Bool) (rec : Rec (End P) S) (e : End P) : Rec (End P) S := fun x =>
  if x = e then keep (rec e) (v e, setting rec e) else rec x

/-- **The history with answers v**, written in the order l. -/
def history (v : End P → Bool) (l : List (End P)) : Rec (End P) S := l.foldl (writeGiven setting v) fun _ => none

/-- The setting at e in the history with answers v. -/
def settingIn (v : End P → Bool) (l : List (End P)) (e : End P) : S :=
  match history setting v l e with
  | some w => w.2
  | none => setting (fun _ => none) e

/-- What pair e.1's coin and number c write at e. -/
def written (rec : Rec (End P) S) (e : End P) (c : Bool × Nat) : Bool :=
  match rec (e.1, !e.2) with
  | none => c.1 ^^ e.2
  | some (w, a) => w ^^ !(if e.2 then decide (c.2 < k e.1 a (setting rec e)) else decide (c.2 < k e.1 (setting rec e) a))

/-- Do pair p's coin and number c give the answers v, along the order l? -/
def fits (v : End P → Bool) (p : P) : Rec (End P) S → List (End P) → Bool × Nat → Bool
  | _, [], _ => true
  | rec, e :: t, c => (if e.1 = p then decide (written k setting rec e c = v e) else true) && fits v p (writeGiven setting v rec e) t c

theorem value_is_written (s : Start P) (rec : Rec (End P) S) (e : End P) :
    (shareLog k setting).value s rec e = written k setting rec e (s e.1) := rfl

theorem given_at (v : End P → Bool) (rec : Rec (End P) S) (e : End P) (h : rec e = none) :
    writeGiven setting v rec e e = some (v e, setting rec e) := by
  unfold writeGiven; rw [ite_eq_left rfl, h]; rfl

theorem given_other (v : End P → Bool) (rec : Rec (End P) S) {e x : End P} (h : x ≠ e) : writeGiven setting v rec e x = rec x := by
  unfold writeGiven; rw [ite_eq_right h]

theorem given_stays (v : End P → Bool) {e : End P} {w : Bool × S} : ∀ (l : List (End P)) (rec : Rec (End P) S), rec e = some w →
    l.foldl (writeGiven setting v) rec e = some w
  | [], _, h => h
  | x :: t, rec, h => given_stays v t _ <| by
    by_cases hx : e = x
    · unfold writeGiven; rw [ite_eq_left hx, ← hx, h]; rfl
    · rw [given_other setting v rec hx, h]

/-- What is still unwritten after e is written. -/
theorem still_unwritten {v : End P → Bool} {rec : Rec (End P) S} {e : End P} {t : List (End P)} (nd : (e :: t).Nodup)
    (blank : ∀ x ∈ e :: t, rec x = none) : ∀ x ∈ t, writeGiven setting v rec e x = none := fun x hx => by
  rw [given_other setting v rec fun h : x = e => (List.nodup_cons.1 nd).1 (h ▸ hx)]
  exact blank x (List.mem_cons_of_mem _ hx)

/-- **Fix the answers first.** A run gives the answers v exactly when each pair's own coin and number fit them along the order. The other pairs come in only
through the settings, and those are settled by v. -/
theorem answers_pair_by_pair (s : Start P) (v : End P → Bool) (ps : List P) (all : ∀ p, p ∈ ps) : ∀ (l : List (End P)) (rec : Rec (End P) S),
    l.Nodup → (∀ e ∈ l, rec e = none) →
    ((∀ e ∈ l, answer (l.foldl ((shareLog k setting).write s) rec) e = some (v e)) ↔ (ps.all fun p => fits k setting v p rec l (s p)) = true)
  | [], _, _, _ => ⟨fun _ => List.all_eq_true.2 fun _ _ => rfl, fun _ _ h => absurd h (List.not_mem_nil)⟩
  | e :: t, rec, nd, blank => by
    have ne := blank e (List.mem_cons_self ..)
    have at_e : ((shareLog k setting).write s rec e) e = some (written k setting rec e (s e.1), setting rec e) := by
      rw [write_at, ne]; rfl
    have kept := written_stays (shareLog k setting) s t _ at_e
    show (∀ x ∈ e :: t, answer (t.foldl _ ((shareLog k setting).write s rec e)) x = some (v x)) ↔ _
    by_cases ok : written k setting rec e (s e.1) = v e
    · have same : (shareLog k setting).write s rec e = writeGiven setting v rec e := by
        funext x
        by_cases hx : x = e
        · rw [hx, at_e, given_at setting v rec e ne, ok]
        · rw [write_other _ s rec hx, given_other setting v rec hx]
      have ih := answers_pair_by_pair s v ps all t (writeGiven setting v rec e) (List.nodup_cons.1 nd).2 (still_unwritten setting nd blank)
      have head : ∀ p, (if e.1 = p then decide (written k setting rec e (s p) = v e) else true) = true := by
        intro p
        by_cases h : e.1 = p
        · rw [ite_eq_left h, ← h]; exact decide_eq_true ok
        · rw [ite_eq_right h]
      have drop : (ps.all fun p => fits k setting v p rec (e :: t) (s p)) = ps.all fun p => fits k setting v p (writeGiven setting v rec e) t (s p) := by
        refine congrArg (fun f => List.all ps f) (funext fun p => ?_)
        show (_ && _) = _
        rw [head p, Bool.true_and]
      rw [drop, ← ih, ← same]
      constructor
      · exact fun h x hx => h x (List.mem_cons_of_mem _ hx)
      · intro h x hx
        rcases List.mem_cons.1 hx with r | r
        · rw [r]; unfold answer; rw [kept]; exact congrArg some ok
        · exact h x r
    · constructor
      · intro h
        have := h e (List.mem_cons_self ..)
        unfold answer at this; rw [kept] at this
        exact absurd (Option.some.inj this) ok
      · intro h
        have := List.all_eq_true.1 h e.1 (all _)
        have := (Bool.and_eq_true_iff.1 this).1
        rw [ite_eq_left rfl] at this
        exact absurd (of_decide_eq_true this) ok

/-- Which end of pair p comes first in l. -/
def firstEnd (p : P) : List (End P) → Bool
  | [] => false
  | e :: t => if e.1 = p then e.2 else firstEnd p t

/-- Events of other pairs, or none left: nothing more is asked of pair p. -/
theorem fits_nothing_left (v : End P → Bool) (p : P) (c : Bool × Nat) : ∀ (l : List (End P)) (rec : Rec (End P) S), (∀ d, ¬ (p, d) ∈ l) →
    fits k setting v p rec l c = true
  | [], _, _ => rfl
  | e :: t, rec, h => by
    show (_ && _) = true
    rw [fits_nothing_left v p c t _ fun d hd => h d (List.mem_cons_of_mem _ hd), Bool.and_true, ite_eq_right]
    intro q
    exact h e.2 (by rw [← q]; exact List.mem_cons_self ..)

/-- **The second end asks for the number.** -/
theorem fits_second_end (v : End P → Bool) (p : P) (c : Bool × Nat) (d : Bool) (a : S) : ∀ (l : List (End P)) (rec : Rec (End P) S), l.Nodup →
    (∀ e ∈ l, rec e = none) → (p, d) ∈ l → rec (p, !d) = some (v (p, !d), a) →
    ∃ b, l.foldl (writeGiven setting v) rec (p, d) = some (v (p, d), b) ∧
      fits k setting v p rec l c = decide (decide (c.2 < if d then k p a b else k p b a) = (v (p, false) == v (p, true)))
  | [], _, _, _, h, _ => absurd h (List.not_mem_nil)
  | e :: t, rec, nd, blank, mem, first => by
    have none_left : ∀ x, x.1 = p → x ∈ e :: t → x = (p, d) := by
      rintro ⟨q, d'⟩ (rfl : q = p) hx
      by_cases h : d' = d
      · rw [h]
      · have : d' = !d := by cases d' <;> cases d <;> first | rfl | exact absurd rfl h
        rw [this] at hx; have := (blank _ hx).symm.trans first; cases this
    show ∃ b, t.foldl _ (writeGiven setting v rec e) (p, d) = _ ∧ (_ && _) = _
    by_cases h : e.1 = p
    · have he := none_left e h (List.mem_cons_self ..)
      subst he
      refine ⟨setting rec (p, d), given_stays setting v t _ (given_at setting v rec _ (blank _ (List.mem_cons_self ..))), ?_⟩
      have rest : ∀ d', ¬ (p, d') ∈ t := fun d' hd => (List.nodup_cons.1 nd).1 (by
        have := none_left _ rfl (List.mem_cons_of_mem _ hd); rw [← this]; exact hd)
      rw [fits_nothing_left k setting v p c t _ rest, Bool.and_true, ite_eq_left rfl]
      unfold written
      show decide ((match rec (p, !d) with | none => _ | some (w, a) => _) = _) = _
      rw [first]
      show decide ((v (p, !d) ^^ !(if d then _ else _)) = v (p, d)) = _
      cases d
      · show decide ((v (p, true) ^^ !(decide (c.2 < k p (setting rec (p, false)) a))) = v (p, false)) = decide (decide (c.2 < k p _ a) = _)
        cases v (p, true) <;> cases v (p, false) <;> cases decide (c.2 < k p (setting rec (p, false)) a) <;> rfl
      · show decide ((v (p, false) ^^ !(decide (c.2 < k p a (setting rec (p, true))))) = v (p, true)) = decide (decide (c.2 < k p a _) = _)
        cases v (p, true) <;> cases v (p, false) <;> cases decide (c.2 < k p a (setting rec (p, true))) <;> rfl
    · have mem' : (p, d) ∈ t := (List.mem_cons.1 mem).resolve_left fun q => h (by rw [← q])
      rw [ite_eq_right h, Bool.true_and]
      exact fits_second_end v p c d a t _ (List.nodup_cons.1 nd).2 (still_unwritten setting nd blank) mem'
        (by rw [given_other setting v rec fun q => h (by rw [← q])]; exact first)

/-- **A pair asks two things of its start:** the coin must give the first answer written, and the number must say whether the answers agree. -/
theorem fits_both_ends (v : End P → Bool) (p : P) (c : Bool × Nat) : ∀ (l : List (End P)) (rec : Rec (End P) S), l.Nodup →
    (∀ e ∈ l, rec e = none) → (∀ d, (p, d) ∈ l) → (∀ d, rec (p, d) = none) →
    ∃ a b, l.foldl (writeGiven setting v) rec (p, false) = some (v (p, false), a) ∧
      l.foldl (writeGiven setting v) rec (p, true) = some (v (p, true), b) ∧
      fits k setting v p rec l c =
        (decide (c.1 = (v (p, firstEnd p l) ^^ firstEnd p l)) && decide (decide (c.2 < k p a b) = (v (p, false) == v (p, true))))
  | [], _, _, _, h, _ => absurd (h true) (List.not_mem_nil)
  | e :: t, rec, nd, blank, mem, empty => by
    show ∃ a b, t.foldl _ (writeGiven setting v rec e) _ = _ ∧ t.foldl _ (writeGiven setting v rec e) _ = _ ∧ (_ && _) = _
    by_cases h : e.1 = p
    · obtain ⟨q, d⟩ := e
      cases (show p = q from h.symm)
      have now := given_at setting v rec (p, d) (empty d)
      have mem' : (p, !d) ∈ t := (List.mem_cons.1 (mem (!d))).resolve_left fun r => by
        have := congrArg Prod.snd r; cases d <;> cases this
      obtain ⟨b, hb, fb⟩ := fits_second_end k setting v p c (!d) (setting rec (p, d)) t _ (List.nodup_cons.1 nd).2
        (still_unwritten setting nd blank) mem' (by rw [Bool.not_not]; exact now)
      have ha := given_stays setting v t _ now
      have coin : decide (written k setting rec (p, d) c = v (p, d)) = decide (c.1 = (v (p, d) ^^ d)) := by
        unfold written
        show decide ((match rec (p, !d) with | none => _ | some (w, a) => _) = _) = _
        rw [empty]
        show decide ((c.1 ^^ d) = v (p, d)) = _
        cases c.1 <;> cases d <;> cases v (p, _) <;> rfl
      have lead : firstEnd p ((p, d) :: t) = d := by unfold firstEnd; rw [ite_eq_left rfl]
      rw [lead, ite_eq_left rfl, fb, coin]
      cases d
      · exact ⟨_, b, ha, hb, rfl⟩
      · exact ⟨b, _, hb, ha, rfl⟩
    · have mem' : ∀ d, (p, d) ∈ t := fun d => (List.mem_cons.1 (mem d)).resolve_left fun r => h (by rw [← r])
      have lead : firstEnd p (e :: t) = firstEnd p t := by
        show (if e.1 = p then e.2 else _) = _; rw [ite_eq_right h]
      rw [lead, ite_eq_right h, Bool.true_and]
      exact fits_both_ends v p c t _ (List.nodup_cons.1 nd).2 (still_unwritten setting nd blank) mem' fun d => by
        rw [given_other setting v rec fun r => h (by rw [← r])]; exact empty d

/-! ## The table -/

/-- **The whole table, for every list of answers at once.**
Plain words: the number of starts that give the answers v is, for each pair, its agreement count if v's two ends agree and what is left over if they
don't, all multiplied together. The settings are the ones those answers lead to, so wires are allowed.
Formal: count = ∏ₚ (k p a b if v (p, 0) = v (p, 1), else n − k p a b), a and b being p's settings in the history with answers v. -/
theorem table_is_the_shares {n : Nat} (hk : ∀ p a b, k p a b ≤ n) {ps : List P} (nd : ps.Nodup) (all : ∀ p, p ∈ ps)
    {l : List (End P)} (ndl : l.Nodup) (full : ∀ e, e ∈ l) (v : End P → Bool) :
    (shareLog k setting).table (startsFrom (coinAndNumber n) ps) l (answersAre ps v) =
      (ps.map fun p => share (k p (settingIn setting v l (p, false)) (settingIn setting v l (p, true))) n (v (p, false) == v (p, true))).prod := by
  have one : ∀ s, answersAre ps v ((shareLog k setting).run s l) = ps.all fun p => fits k setting v p (fun _ => none) l (s p) := by
    intro s
    refine Bool.eq_iff_iff.2 (Iff.trans ?_ (answers_pair_by_pair k setting s v ps all l _ ndl fun _ _ => rfl))
    unfold answersAre
    constructor
    · intro h e _
      obtain ⟨p, d⟩ := e
      have := Bool.and_eq_true_iff.1 (List.all_eq_true.1 h p (all p))
      cases d
      · exact of_decide_eq_true this.1
      · exact of_decide_eq_true this.2
    · intro h
      exact List.all_eq_true.2 fun p _ =>
        Bool.and_eq_true_iff.2 ⟨decide_eq_true (h _ (full _)), decide_eq_true (h _ (full _))⟩
  show (startsFrom (coinAndNumber n) ps).countP (fun s => answersAre ps v ((shareLog k setting).run s l)) = _
  simp only [one]
  rw [count_is_a_product _ _ ps nd]
  refine congrArg List.prod (List.map_congr_left fun p _ => ?_)
  rw [← one_pair_count (hk p _ _) (v (p, firstEnd p l) ^^ firstEnd p l)]
  refine congrArg (fun f => List.countP f _) (funext fun c => ?_)
  obtain ⟨a, b, ha, hb, hc⟩ := fits_both_ends k setting v p c l (fun _ => none) ndl (fun _ _ => rfl) (fun d => full _) fun _ => rfl
  have sa : settingIn setting v l (p, false) = a := by unfold settingIn history; rw [ha]
  have sb : settingIn setting v l (p, true) = b := by unfold settingIn history; rw [hb]
  rw [hc, sa, sb]

/-- A setting that never moves is the one written. -/
theorem fixed_setting {v : End P → Bool} {e : End P} {a : S} (h : ∀ rec, setting rec e = a) : ∀ (l : List (End P)) (rec : Rec (End P) S),
    (∀ w, rec e = some w → w.2 = a) → ∀ w, l.foldl (writeGiven setting v) rec e = some w → w.2 = a
  | [], _, start, w, hw => start w hw
  | x :: t, rec, start, w, hw => fixed_setting h t _ (fun w' hw' => by
      by_cases hx : e = x
      · subst hx
        cases q : rec e with
        | none => rw [given_at setting v rec e q] at hw'; cases hw'; exact h rec
        | some w'' =>
          unfold writeGiven at hw'; rw [ite_eq_left rfl, q] at hw'; cases hw'; exact start _ q
      · rw [given_other setting v rec hx] at hw'; exact start w' hw') w hw

/-- One factor A among factors M. -/
theorem one_other_factor (A M : Nat) (p : P) : ∀ ps : List P, ps.Nodup → p ∈ ps →
    (ps.map fun q => if q = p then A else M).prod * M = A * M ^ ps.length
  | [], _, h => absurd h (List.not_mem_nil)
  | q :: ps, nd, h => by
    obtain ⟨hq, nd'⟩ := List.nodup_cons.1 nd
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.pow_succ]
    by_cases e : q = p
    · have rest : (ps.map fun r => if r = p then A else M) = ps.map fun _ => M :=
        List.map_congr_left fun r hr => ite_eq_right fun x => hq (by rw [e, ← x]; exact hr)
      rw [ite_eq_left e, rest, same_factor_each_pair, Nat.mul_assoc]
    · rw [ite_eq_right e, Nat.mul_assoc, one_other_factor A M p ps nd' ((List.mem_cons.1 h).resolve_left (Ne.symm e)), ← Nat.mul_assoc,
        Nat.mul_comm M A, Nat.mul_assoc, Nat.mul_comm M]

/-- **A question about one pair** is counted on that pair's own coin and number; the other pairs only multiply. Shape: a box cut across one side. -/
theorem one_pair_asked (n : Nat) {ps : List P} (nd : ps.Nodup) {p : P} (hp : p ∈ ps) (ask : Bool × Nat → Bool) :
    (startsFrom (coinAndNumber n) ps).countP (fun s => ask (s p)) * (2 * n) = (coinAndNumber n).countP ask * (2 * n) ^ ps.length := by
  have only : (fun s : Start P => ask (s p)) = fun s => ps.all fun q => if q = p then ask (s q) else true := by
    refine funext fun s => Bool.eq_iff_iff.2 ⟨fun h => List.all_eq_true.2 fun q _ => ?_, fun h => ?_⟩
    · by_cases e : q = p
      · rw [ite_eq_left e, e]; exact h
      · exact ite_eq_right e
    · have := List.all_eq_true.1 h p hp; rw [ite_eq_left rfl] at this; exact this
  rw [only, count_is_a_product (fun q c => if q = p then ask c else true) _ ps nd, ← one_other_factor _ (2 * n) p ps nd hp]
  refine congrArg (fun f => List.prod (List.map f ps) * (2 * n)) (funext fun q => ?_)
  by_cases e : q = p
  · simp only [ite_eq_left e]
  · simp only [ite_eq_right e]
    rw [List.countP_true]
    unfold coinAndNumber
    rw [List.length_append, List.length_map, List.length_map, List.length_range, Nat.two_mul]

/-- **What a pair's start writes:** the first end's value is its coin, read from its side, and the second end's is the same, turned over when the number isn't below the count for the two settings a and b. -/
theorem pair_values {ps : List P} (all : ∀ p, p ∈ ps) {l : List (End P)} (ndl : l.Nodup) {p : P} (both : ∀ d, (p, d) ∈ l) {a b : S}
    (fa : ∀ rec, setting rec (p, false) = a) (fb : ∀ rec, setting rec (p, true) = b) (s : Start P) :
    answer ((shareLog k setting).run s l) (p, firstEnd p l) = some ((s p).1 ^^ firstEnd p l) ∧
      answer ((shareLog k setting).run s l) (p, !firstEnd p l) = some (((s p).1 ^^ firstEnd p l) ^^ !decide ((s p).2 < k p a b)) := by
  let v : End P → Bool := fun e => (answer ((shareLog k setting).run s l) e).getD false
  have hv : ∀ e ∈ l, answer ((shareLog k setting).run s l) e = some (v e) := fun e he => by
    obtain ⟨w, hw⟩ := written_of_mem (shareLog k setting) s l (fun _ => none) he
    have : answer ((shareLog k setting).run s l) e = some w.1 := congrArg (Option.map Prod.fst) hw
    show _ = some (Option.getD _ _); rw [this]; rfl
  have ok := List.all_eq_true.1 ((answers_pair_by_pair k setting s v ps all l _ ndl fun _ _ => rfl).1 hv) p (all p)
  obtain ⟨a', b', ha, hb, hc⟩ := fits_both_ends k setting v p (s p) l (fun _ => none) ndl (fun _ _ => rfl) both fun _ => rfl
  have ea : a' = a := fixed_setting setting fa l (fun _ => none) (fun _ h => by cases h) _ ha
  have eb : b' = b := fixed_setting setting fb l (fun _ => none) (fun _ h => by cases h) _ hb
  rw [hc, ea, eb] at ok
  obtain ⟨o1, o2⟩ := Bool.and_eq_true_iff.1 ok
  rw [hv _ (both _), hv _ (both _), of_decide_eq_true o1, of_decide_eq_true o2]
  cases firstEnd p l
  · show _ ∧ some (v (p, true)) = _; cases v (p, true) <;> cases v (p, false) <;> exact ⟨rfl, rfl⟩
  · show _ ∧ some (v (p, false)) = _; cases v (p, true) <;> cases v (p, false) <;> exact ⟨rfl, rfl⟩

/-- **Each pair has its own shares,** whatever the other pairs are wired to, when its two settings a and b are fixed.
Formal: (starts with answers x and y at p's ends) · 2n = share · (all starts): each equal pair of answers has the part k/2n, each unequal pair (n − k)/2n. -/
theorem each_pair_table {n : Nat} (hk : ∀ p a b, k p a b ≤ n) {ps : List P} (nd : ps.Nodup) (all : ∀ p, p ∈ ps)
    {l : List (End P)} (ndl : l.Nodup) (full : ∀ e, e ∈ l) (p : P) {a b : S} (fa : ∀ rec, setting rec (p, false) = a)
    (fb : ∀ rec, setting rec (p, true) = b) (x y : Bool) :
    (shareLog k setting).table (startsFrom (coinAndNumber n) ps) l
        (fun rec => decide (answer rec (p, false) = some x) && decide (answer rec (p, true) = some y)) * (2 * n) =
      share (k p a b) n (x == y) * (startsFrom (coinAndNumber n) ps).length := by
  have asks : (fun s : Start P => decide (answer ((shareLog k setting).run s l) (p, false) = some x) && decide (answer ((shareLog k setting).run s l) (p, true) = some y)) =
      fun s => decide ((s p).1 = ((if firstEnd p l then y else x) ^^ firstEnd p l)) && decide (decide ((s p).2 < k p a b) = (x == y)) := by
    refine funext fun s => ?_
    obtain ⟨h1, h2⟩ := pair_values k setting all ndl (fun d => full (p, d)) fa fb s
    generalize firstEnd p l = d at *
    generalize (s p).1 = c at *; generalize decide ((s p).2 < k p a b) = u at *
    cases d
    · rw [h1, show answer _ (p, true) = _ from h2]; clear h1 h2; revert c u x y; decide
    · rw [h1, show answer _ (p, false) = _ from h2]; clear h1 h2; revert c u x y; decide
  show (startsFrom (coinAndNumber n) ps).countP (fun s => decide (answer ((shareLog k setting).run s l) (p, false) = some x) &&
      decide (answer ((shareLog k setting).run s l) (p, true) = some y)) * (2 * n) = _
  rw [asks, one_pair_asked n nd (all p) (fun c => decide (c.1 = ((if firstEnd p l then y else x) ^^ firstEnd p l)) && decide (decide (c.2 < k p a b) = (x == y))),
    one_pair_count (hk p a b), starts_length]

/-! ## The theorem -/

/-- **The order of far-apart events never shows, with any shares you like.**
Plain words: take any "happened before", any finite number of pairs and any table of agreement shares k/n, one for each pair and each two settings. There is a log of pairs
with one fixed start in each run such that
(a) for every list of answers at once, the part of the starts that gives them is exactly the product of the pairs' shares, k/2n for a pair that agrees and (n − k)/2n for one that
doesn't, with the settings those answers lead to; and
(b) every legal write order gives the same whole table. Settings may be chosen by any values that happened before.
Shape: (a) is a box with a side for each pair; (b) says that the box looks the same from every legal order. -/
theorem far_apart_order_never_shows (before : End P → End P → Prop) {ps : List P} (nd : ps.Nodup) (all : ∀ p, p ∈ ps)
    (n : Nat) (k : P → S → S → Nat) (hk : ∀ p a b, k p a b ≤ n) (setting : Rec (End P) S → End P → S)
    (loc : ∀ rec rec' e, (∀ x, before x e → rec x = rec' x) → setting rec e = setting rec' e) :
    ∃ (L : Pairs (End P) P S (Start P)) (starts : List (Start P)),
      L.setting = setting ∧ (∀ e, L.partner e = (e.1, !e.2)) ∧ starts.length = (2 * n) ^ ps.length ∧
      (∀ l : List (End P), l.Nodup → (∀ e, e ∈ l) → ∀ v : End P → Bool, L.table starts l (answersAre ps v) =
        (ps.map fun p => share (k p (settingIn setting v l (p, false)) (settingIn setting v l (p, true))) n (v (p, false) == v (p, true))).prod) ∧
      (∀ l l' : List (End P), Legal before l → Legal before l' → l.Perm l' → L.table starts l = L.table starts l') :=
  ⟨shareLog k setting, startsFrom (coinAndNumber n) ps, rfl, fun _ => rfl, starts_length n ps,
    fun _ ndl full v => table_is_the_shares k setting hk nd all ndl full v,
    fun _ _ h h' perm => every_legal_order_same_table (shareLog k setting) (before := before) loc _ (fun p => starts_even (coin_even n) p ps (all p) nd) h h' perm⟩

/-- **Each end is even:** half the starts give any answer at an end of a pair whose settings are fixed. -/
theorem each_end_even {n : Nat} (pos : 0 < n) (hk : ∀ p a b, k p a b ≤ n) {ps : List P} (nd : ps.Nodup) (all : ∀ p, p ∈ ps)
    {l : List (End P)} (ndl : l.Nodup) (full : ∀ e, e ∈ l) (p : P) {a b : S} (fa : ∀ rec, setting rec (p, false) = a)
    (fb : ∀ rec, setting rec (p, true) = b) (d x : Bool) :
    (shareLog k setting).table (startsFrom (coinAndNumber n) ps) l (fun rec => decide (answer rec (p, d) = some x)) * 2 =
      (startsFrom (coinAndNumber n) ps).length := by
  have split : ∀ (Q R : Start P → Bool) (B : Start P → Option Bool), (∀ s, B s = some true ∨ B s = some false) →
      ∀ starts : List (Start P), (∀ s, Q s = R s) → starts.countP Q =
        starts.countP (fun s => R s && decide (B s = some true)) + starts.countP (fun s => R s && decide (B s = some false)) := by
    intro Q R B hB starts e
    induction starts with
    | nil => rfl
    | cons s t ih =>
      rw [List.countP_cons, List.countP_cons, List.countP_cons, ih, e s, Nat.add_add_add_comm]
      congr 1
      rcases hB s with h | h <;> rw [h] <;> cases R s <;> rfl
  have made : ∀ s e, answer ((shareLog k setting).run s l) e = some true ∨ answer ((shareLog k setting).run s l) e = some false := by
    intro s e
    obtain ⟨⟨w, t⟩, hw⟩ := written_of_mem (shareLog k setting) s l (fun _ => none) (full e)
    have : answer ((shareLog k setting).run s l) e = some w := congrArg (Option.map Prod.fst) hw
    rw [this]; cases w
    · exact .inr rfl
    · exact .inl rfl
  have T := each_pair_table k setting hk nd all ndl full p fa fb
  have rest : share (k p a b) n true + share (k p a b) n false = n := Nat.add_sub_cancel' (hk p a b)
  have goal : (shareLog k setting).table (startsFrom (coinAndNumber n) ps) l (fun rec => decide (answer rec (p, d) = some x)) * (2 * n) =
      n * (startsFrom (coinAndNumber n) ps).length := by
    cases d with
    | false =>
      have h := split _ _ (fun s => answer ((shareLog k setting).run s l) (p, true)) (fun s => made s _) (startsFrom (coinAndNumber n) ps)
        (fun s => rfl : ∀ s, decide (answer ((shareLog k setting).run s l) (p, false) = some x) = _)
      show (startsFrom (coinAndNumber n) ps).countP (fun s => decide (answer ((shareLog k setting).run s l) (p, false) = some x)) * _ = _
      rw [h, Nat.add_mul]
      refine (congr (congrArg _ (T x true)) (T x false)).trans ?_
      rw [← Nat.add_mul]
      cases x
      · show (share _ n false + share _ n true) * _ = _; rw [Nat.add_comm (share _ n false), rest]
      · show (share _ n true + share _ n false) * _ = _; rw [rest]
    | true =>
      have h := split _ _ (fun s => answer ((shareLog k setting).run s l) (p, false)) (fun s => made s _) (startsFrom (coinAndNumber n) ps)
        (fun s => rfl : ∀ s, decide (answer ((shareLog k setting).run s l) (p, true) = some x) = _)
      show (startsFrom (coinAndNumber n) ps).countP (fun s => decide (answer ((shareLog k setting).run s l) (p, true) = some x)) * _ = _
      rw [h, Nat.add_mul]
      have flip : ∀ y, (startsFrom (coinAndNumber n) ps).countP (fun s => decide (answer ((shareLog k setting).run s l) (p, true) = some x) &&
          decide (answer ((shareLog k setting).run s l) (p, false) = some y)) * (2 * n) = share (k p a b) n (y == x) * (startsFrom (coinAndNumber n) ps).length := by
        intro y
        rw [← T y x]
        exact congrArg (fun f => List.countP f _ * _) (funext fun s => Bool.and_comm _ _)
      rw [flip, flip, ← Nat.add_mul]
      cases x
      · show (share _ n false + share _ n true) * _ = _; rw [Nat.add_comm (share _ n false), rest]
      · show (share _ n true + share _ n false) * _ = _; rw [rest]
  refine Nat.eq_of_mul_eq_mul_right pos ?_
  rw [Nat.mul_assoc, goal, Nat.mul_comm]

/-! ## Quantum theory's share: the square of an amplitude, in whole numbers -/

/-- A reading's setting: a whole-number arrow. Its answer "yes" is the arrow itself, "no" the arrow turned a quarter turn. -/
def pick : Bool → Int × Int → Int × Int
  | true, u => u
  | false, u => (-u.2, u.1)

/-- The tied pair: both ends 0 or both ends 1, equally. -/
def tied (i j : Bool) : Int := if i = j then 1 else 0

/-- The amplitude of the answers x and y at settings u and v in the tied pair: ∑ᵢⱼ tied i j · uᵢ · vⱼ. -/
def amplitude (x y : Bool) (u v : Int × Int) : Int :=
  tied false false * ((pick x u).1 * (pick y v).1) + tied false true * ((pick x u).1 * (pick y v).2) +
    tied true false * ((pick x u).2 * (pick y v).1) + tied true true * ((pick x u).2 * (pick y v).2)

/-- An arrow's squared length. -/
def size (u : Int × Int) : Nat := u.1.natAbs * u.1.natAbs + u.2.natAbs * u.2.natAbs

/-- The amplitude's square, as a count. -/
def squared (x y : Bool) (u v : Int × Int) : Nat := (amplitude x y u v).natAbs * (amplitude x y u v).natAbs

theorem squared_cast (x y : Bool) (u v : Int × Int) : (squared x y u v : Int) = amplitude x y u v * amplitude x y u v := by
  unfold squared; exact Int.natAbs_mul_self

theorem size_cast (u : Int × Int) : (size u : Int) = u.1 * u.1 + u.2 * u.2 := by
  unfold size; rw [Int.natCast_add, Int.natAbs_mul_self, Int.natAbs_mul_self]

/-- Only "do they agree?" matters. -/
theorem squared_by_agreement (x y : Bool) (u v : Int × Int) : squared x y u v = squared true (x == y) u v := by
  apply Int.ofNat.inj
  show (squared x y u v : Int) = (squared true (x == y) u v : Int)
  rw [squared_cast, squared_cast]
  cases x <;> cases y
  · show (1 * (-u.2 * -v.2) + 0 * (-u.2 * v.1) + 0 * (u.1 * -v.2) + 1 * (u.1 * v.1)) * (1 * (-u.2 * -v.2) + 0 * (-u.2 * v.1) + 0 * (u.1 * -v.2) + 1 * (u.1 * v.1)) =
      (1 * (u.1 * v.1) + 0 * (u.1 * v.2) + 0 * (u.2 * v.1) + 1 * (u.2 * v.2)) * (1 * (u.1 * v.1) + 0 * (u.1 * v.2) + 0 * (u.2 * v.1) + 1 * (u.2 * v.2))
    constructive_ring
  · show (1 * (-u.2 * v.1) + 0 * (-u.2 * v.2) + 0 * (u.1 * v.1) + 1 * (u.1 * v.2)) * (1 * (-u.2 * v.1) + 0 * (-u.2 * v.2) + 0 * (u.1 * v.1) + 1 * (u.1 * v.2)) =
      (1 * (u.1 * -v.2) + 0 * (u.1 * v.1) + 0 * (u.2 * -v.2) + 1 * (u.2 * v.1)) * (1 * (u.1 * -v.2) + 0 * (u.1 * v.1) + 0 * (u.2 * -v.2) + 1 * (u.2 * v.1))
    constructive_ring
  · rfl
  · rfl

/-- **The two squares fill the box:** (u · v)² + (u × v)² = |u|²|v|². -/
theorem squares_fill (u v : Int × Int) : squared true true u v + squared true false u v = size u * size v := by
  apply Int.ofNat.inj
  show ((squared true true u v + squared true false u v : Nat) : Int) = ((size u * size v : Nat) : Int)
  rw [Int.natCast_add, Int.natCast_mul, squared_cast, squared_cast, size_cast, size_cast]
  show (1 * (u.1 * v.1) + 0 * (u.1 * v.2) + 0 * (u.2 * v.1) + 1 * (u.2 * v.2)) * (1 * (u.1 * v.1) + 0 * (u.1 * v.2) + 0 * (u.2 * v.1) + 1 * (u.2 * v.2)) +
      (1 * (u.1 * -v.2) + 0 * (u.1 * v.1) + 0 * (u.2 * -v.2) + 1 * (u.2 * v.1)) * (1 * (u.1 * -v.2) + 0 * (u.1 * v.1) + 0 * (u.2 * -v.2) + 1 * (u.2 * v.1)) = _
  constructive_ring

/-- Every arrow of a menu has a filling-up number: its squared length times that number is one shared N. -/
theorem menu_shares_a_box : ∀ menu : List (Int × Int), (∀ u ∈ menu, 0 < size u) → ∃ N, 0 < N ∧ ∀ u ∈ menu, size u * (N / size u) = N
  | [], _ => ⟨1, by decide, fun _ h => absurd h (List.not_mem_nil)⟩
  | u :: t, pos => by
    obtain ⟨N, hN, each⟩ := menu_shares_a_box t fun v hv => pos v (List.mem_cons_of_mem _ hv)
    have pu := pos u (List.mem_cons_self ..)
    refine ⟨size u * N, Nat.mul_pos pu hN, fun v hv => ?_⟩
    rcases List.mem_cons.1 hv with r | r
    · rw [r, Nat.mul_div_cancel_left N pu]
    · exact Nat.mul_div_cancel' ⟨size u * (N / size v), by rw [Nat.mul_left_comm, each v r]⟩

/-- Quantum theory's agreement count at settings u and v, in a box of N · N numbers. -/
def quantumCount (N : Nat) (u v : Int × Int) : Nat := squared true true u v * ((N / size u) * (N / size v))

/-- **The count is the square of the amplitude,** for every pair of answers, scaled to fill the box. So the part of the 2N² starts is amplitude² / (2|u|²|v|²),
which is quantum theory's chance: the state's own squared length is 2. -/
theorem quantum_share {N : Nat} {u v : Int × Int} (hu : size u * (N / size u) = N) (hv : size v * (N / size v) = N) :
    quantumCount N u v ≤ N * N ∧
    ∀ x y, share (quantumCount N u v) (N * N) (x == y) = squared x y u v * ((N / size u) * (N / size v)) := by
  have box : quantumCount N u v + squared true false u v * ((N / size u) * (N / size v)) = N * N := by
    unfold quantumCount
    rw [← Nat.add_mul, squares_fill, Nat.mul_mul_mul_comm, hu, hv]
  refine ⟨box ▸ Nat.le_add_right _ _, fun x y => ?_⟩
  rw [squared_by_agreement x y]
  cases x == y
  · show N * N - quantumCount N u v = _
    exact Nat.sub_eq_of_eq_add (by rw [Nat.add_comm]; exact box.symm)
  · rfl

/-- **Relativity's order with quantum theory's odds.**
Plain words: take any "happened before", any finite number of tied pairs, and any finite menu of whole-number arrows as settings. There is one log with one fixed start in each
run whose whole table is quantum theory's, answer by answer: each pair's part is the square of its amplitude, over twice the squared lengths. And every legal write order gives that same table.
Formal: `far_apart_order_never_shows` at k = quantumCount, the box being N · N with N a common multiple of the menu's squared lengths. -/
theorem quantum_odds_and_no_order (before : End P → End P → Prop) {ps : List P} (nd : ps.Nodup) (all : ∀ p, p ∈ ps)
    (menu : List (Int × Int)) (pos : ∀ u ∈ menu, 0 < size u) (setting : Rec (End P) {u // u ∈ menu} → End P → {u // u ∈ menu})
    (loc : ∀ rec rec' e, (∀ x, before x e → rec x = rec' x) → setting rec e = setting rec' e) :
    ∃ (N : Nat) (L : Pairs (End P) P {u // u ∈ menu} (Start P)) (starts : List (Start P)),
      0 < N ∧ (∀ u ∈ menu, size u * (N / size u) = N) ∧
      L.setting = setting ∧ (∀ e, L.partner e = (e.1, !e.2)) ∧ starts.length = (2 * (N * N)) ^ ps.length ∧
      (∀ l : List (End P), l.Nodup → (∀ e, e ∈ l) → ∀ v : End P → Bool, L.table starts l (answersAre ps v) =
        (ps.map fun p => squared (v (p, false)) (v (p, true)) (settingIn setting v l (p, false)).1 (settingIn setting v l (p, true)).1 *
          ((N / size (settingIn setting v l (p, false)).1) * (N / size (settingIn setting v l (p, true)).1))).prod) ∧
      (∀ l l' : List (End P), Legal before l → Legal before l' → l.Perm l' → L.table starts l = L.table starts l') := by
  obtain ⟨N, hN, each⟩ := menu_shares_a_box menu pos
  obtain ⟨L, starts, h1, h2, h3, h4, h5⟩ := far_apart_order_never_shows before nd all (N * N)
    (fun _ u v => quantumCount N u.1 v.1) (fun _ u v => (quantum_share (each _ u.2) (each _ v.2)).1) setting loc
  refine ⟨N, L, starts, hN, each, h1, h2, h3, fun l ndl full v => (h4 l ndl full v).trans ?_, h5⟩
  exact congrArg List.prod (List.map_congr_left fun p _ => (quantum_share (each _ (Subtype.property _)) (each _ (Subtype.property _))).2 _ _)

/-! ## The score -/

/-- Agreements less disagreements at settings u and v. -/
def balance (N : Nat) (u v : Int × Int) : Int := (share (quantumCount N u v) (N * N) true : Int) - (share (quantumCount N u v) (N * N) false : Int)

/-- The four-setting score, times the N · N starts of each side of the coin. -/
def scoreCount (N : Nat) (a a' b b' : Int × Int) : Int := balance N a b + balance N a b' + balance N a' b - balance N a' b'

theorem balance_is {N : Nat} {u v : Int × Int} (hu : size u * (N / size u) = N) (hv : size v * (N / size v) = N) :
    balance N u v * ((size u : Int) * size v) = ((u.1 * v.1 + u.2 * v.2) * (u.1 * v.1 + u.2 * v.2) - (u.1 * v.2 - u.2 * v.1) * (u.1 * v.2 - u.2 * v.1)) * (N * N) := by
  have h := (quantum_share hu hv).2
  have e1 : share (quantumCount N u v) (N * N) true = _ := h true true
  have e2 : share (quantumCount N u v) (N * N) false = _ := h true false
  unfold balance
  rw [e1, e2]
  simp only [Int.natCast_mul, squared_cast]
  have hu' : (size u : Int) * ((N / size u : Nat) : Int) = N := by rw [← Int.natCast_mul, hu]
  have hv' : (size v : Int) * ((N / size v : Nat) : Int) = N := by rw [← Int.natCast_mul, hv]
  generalize ((N / size u : Nat) : Int) = f at hu' ⊢
  generalize ((N / size v : Nat) : Int) = g at hv' ⊢
  generalize (size u : Int) = i at hu' ⊢
  generalize (size v : Int) = j at hv' ⊢
  rw [← hu']
  have : i * f * (i * f) = (i * f) * (j * g) := by rw [hu', hv']
  rw [this]
  show ((1 * (u.1 * v.1) + 0 * (u.1 * v.2) + 0 * (u.2 * v.1) + 1 * (u.2 * v.2)) * (1 * (u.1 * v.1) + 0 * (u.1 * v.2) + 0 * (u.2 * v.1) + 1 * (u.2 * v.2)) * (f * g) -
      (1 * (u.1 * -v.2) + 0 * (u.1 * v.1) + 0 * (u.2 * -v.2) + 1 * (u.2 * v.1)) * (1 * (u.1 * -v.2) + 0 * (u.1 * v.1) + 0 * (u.2 * -v.2) + 1 * (u.2 * v.1)) * (f * g)) * (i * j) = _
  constructive_ring

/-- **The score of a one-arrow family.** One side reads along (1, 0) or (1, 1), the other along (m, j) or (m, −j). With p = m² − j² and q = 2mj, the legs of the right triangle on
h = m² + j², the score is 2(p + q)/h. Shape: the two legs laid end to end, against half the hypotenuse. -/
theorem score_from_legs {N : Nat} {m j : Int} (h0 : size (1, 0) * (N / size (1, 0)) = N) (h1 : size (1, 1) * (N / size (1, 1)) = N)
    (h2 : size (m, j) * (N / size (m, j)) = N) (h3 : size (m, -j) * (N / size (m, -j)) = N) :
    scoreCount N (1, 0) (1, 1) (m, j) (m, -j) * (m * m + j * j) = 2 * ((m * m - j * j) + 2 * (m * j)) * (N * N) := by
  have s0 : (size (1, 0) : Int) = 1 := rfl
  have s1 : (size (1, 1) : Int) = 2 := rfl
  have s2 : (size (m, j) : Int) = m * m + j * j := size_cast _
  have s3 : (size (m, -j) : Int) = m * m + j * j := by rw [size_cast]; show m * m + -j * -j = _; constructive_ring
  have b1 := balance_is h0 h2
  have b2 := balance_is h0 h3
  have b3 := balance_is h1 h2
  have b4 := balance_is h1 h3
  rw [s0, s2] at b1
  rw [s0, s3] at b2
  rw [s1, s2] at b3
  rw [s1, s3] at b4
  unfold scoreCount
  generalize balance N (1, 0) (m, j) = B1 at b1 ⊢
  generalize balance N (1, 0) (m, -j) = B2 at b2 ⊢
  generalize balance N (1, 1) (m, j) = B3 at b3 ⊢
  generalize balance N (1, 1) (m, -j) = B4 at b4 ⊢
  have e : 2 * ((B1 + B2 + B3 - B4) * (m * m + j * j)) =
      2 * (B1 * (1 * (m * m + j * j)) + B2 * (1 * (m * m + j * j))) + (B3 * (2 * (m * m + j * j)) - B4 * (2 * (m * m + j * j))) := by constructive_ring
  refine Int.eq_of_mul_eq_mul_left (by decide : (2 : Int) ≠ 0) ?_
  rw [e, b1, b2, b3, b4]
  show 2 * (((1 * m + 0 * j) * (1 * m + 0 * j) - (1 * j - 0 * m) * (1 * j - 0 * m)) * ((N : Int) * N) +
      ((1 * m + 0 * -j) * (1 * m + 0 * -j) - (1 * -j - 0 * m) * (1 * -j - 0 * m)) * (N * N)) +
      (((1 * m + 1 * j) * (1 * m + 1 * j) - (1 * j - 1 * m) * (1 * j - 1 * m)) * (N * N) -
      ((1 * m + 1 * -j) * (1 * m + 1 * -j) - (1 * -j - 1 * m) * (1 * -j - 1 * m)) * (N * N)) = _
  constructive_ring

/-- **What is missing to the quantum limit** √8 is the square of the legs' difference: 8h² − (2(p + q))² = 4(p − q)². -/
theorem gap_to_the_limit (m j : Int) :
    8 * ((m * m + j * j) * (m * m + j * j)) - 2 * ((m * m - j * j) + 2 * (m * j)) * (2 * ((m * m - j * j) + 2 * (m * j))) =
      4 * (((m * m - j * j) - 2 * (m * j)) * ((m * m - j * j) - 2 * (m * j))) := by constructive_ring

/-- **Past 2, at 478/169:** the arrows (1, 0), (1, 1), (12, 5), (12, −5). -/
theorem score_past_two : ∃ N : Nat, 0 < N ∧ (∀ u ∈ [((1, 0) : Int × Int), (1, 1), (12, 5), (12, -5)], size u * (N / size u) = N) ∧
    scoreCount N (1, 0) (1, 1) (12, 5) (12, -5) * 169 = 478 * (N * N) := by
  refine ⟨338, by decide, by decide, ?_⟩
  exact score_from_legs (N := 338) (m := 12) (j := 5) (by decide) (by decide) (by decide) (by decide)

/-- Right triangles whose legs differ by one, as large as you like: from (m, j) to (2m + j, m). -/
theorem legs_one_apart : ∀ M : Nat, ∃ m j : Nat, M < m * m + j * j ∧ 0 < m ∧
    (((m : Int) * m - j * j) - 2 * (m * j)) * (((m : Int) * m - j * j) - 2 * (m * j)) = 1
  | 0 => ⟨1, 0, by decide, by decide, by decide⟩
  | M + 1 => by
    obtain ⟨m, j, big, pos, one⟩ := legs_one_apart M
    refine ⟨2 * m + j, m, ?_, Nat.add_pos_left (Nat.mul_pos (by decide) pos) _, ?_⟩
    · have a : m * m + j * j ≤ (m + j) * (m + j) := by
        rw [Nat.add_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
      have b : m + j ≤ 2 * m + j := Nat.add_le_add_right (by rw [Nat.two_mul]; exact Nat.le_add_left _ _) _
      exact Nat.lt_of_le_of_lt (Nat.le_trans big (Nat.le_trans a (Nat.mul_le_mul b b))) (Nat.lt_add_of_pos_right (Nat.mul_pos pos pos))
    · rw [← one]
      rw [Int.natCast_add, Int.natCast_mul]
      show ((2 * (m : Int) + j) * (2 * m + j) - m * m - 2 * ((2 * m + j) * m)) * ((2 * (m : Int) + j) * (2 * m + j) - m * m - 2 * ((2 * m + j) * m)) = _
      constructive_ring

/-- **As close below the quantum limit as you like.** For every M there is a menu whose score s = r/h has 8 − s² = 4/h² with h above M. -/
theorem score_near_the_limit (M : Nat) : ∃ (m j : Int) (N : Nat), (M : Int) < m * m + j * j ∧ 0 < N ∧
    (∀ u ∈ [((1, 0) : Int × Int), (1, 1), (m, j), (m, -j)], size u * (N / size u) = N) ∧
    ∃ r : Int, scoreCount N (1, 0) (1, 1) (m, j) (m, -j) * (m * m + j * j) = r * (N * N) ∧ 8 * ((m * m + j * j) * (m * m + j * j)) - r * r = 4 := by
  obtain ⟨m, j, big, pos, one⟩ := legs_one_apart M
  have p2 : 0 < size ((m : Int), (j : Int)) := Nat.add_pos_left (Nat.mul_pos pos pos) _
  have p3 : 0 < size ((m : Int), -(j : Int)) := Nat.add_pos_left (Nat.mul_pos pos pos) _
  obtain ⟨N, hN, each⟩ := menu_shares_a_box [((1, 0) : Int × Int), (1, 1), ((m : Int), (j : Int)), ((m : Int), -(j : Int))] (by
    intro u hu
    rcases List.mem_cons.1 hu with r | hu
    · rw [r]; decide
    rcases List.mem_cons.1 hu with r | hu
    · rw [r]; decide
    rcases List.mem_cons.1 hu with r | hu
    · rw [r]; exact p2
    rw [List.mem_singleton.1 hu]; exact p3)
  refine ⟨m, j, N, by exact_mod_cast big, hN, each, _,
    score_from_legs (each _ (List.mem_cons_self ..)) (each _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (each _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      (each _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))), ?_⟩
  rw [gap_to_the_limit, one]; rfl

/-! ## Not only flat light cones in one direction of space -/

/-- Three pairs. The first end of each pair is behind the second ends of the two *other* pairs, and nothing else is related. -/
def crossed (x y : End (Fin 3)) : Prop := x.2 = false ∧ y.2 = true ∧ x.1 ≠ y.1

instance : DecidableRel crossed := fun _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- **No flat light cones in one direction of space give this order.** There, an event is behind another when neither of its two light-ray coordinates is larger. Each of the three
pairs must have its ends out of step in one of the two coordinates; two pairs share that coordinate; and going round them it would have to keep growing. -/
theorem crossed_is_not_flat_in_one_direction :
    ¬ ∃ u w : End (Fin 3) → Int, ∀ x y, x ≠ y → (crossed x y ↔ u x ≤ u y ∧ w x ≤ w y) := by
  rintro ⟨u, w, h⟩
  have round : ∀ (c : End (Fin 3) → Int), (∀ {x y}, crossed x y → c x ≤ c y) → ∀ i j : Fin 3, i ≠ j →
      ¬ (c (i, true) < c (i, false) ∧ c (j, true) < c (j, false)) := fun c mono i j ne ⟨hi, hj⟩ =>
    Int.lt_irrefl _ (Int.lt_of_lt_of_le hi (Int.le_trans (@mono (i, false) (j, true) ⟨rfl, rfl, ne⟩)
      (Int.le_trans (Int.le_of_lt hj) (@mono (j, false) (i, true) ⟨rfl, rfl, Ne.symm ne⟩))))
  have ru := round u fun c => ((h _ _ fun e => by rw [e] at c; exact c.2.2 rfl).1 c).1
  have rw' := round w fun c => ((h _ _ fun e => by rw [e] at c; exact c.2.2 rfl).1 c).2
  have out : ∀ i : Fin 3, u (i, true) < u (i, false) ∨ w (i, true) < w (i, false) := fun i => by
    have no : ¬ (u (i, false) ≤ u (i, true) ∧ w (i, false) ≤ w (i, true)) := fun c =>
      ((h (i, false) (i, true) (by intro e; cases congrArg Prod.snd e)).2 c).2.2 rfl
    by_cases a : u (i, false) ≤ u (i, true)
    · exact .inr (Int.not_le.1 fun b => no ⟨a, b⟩)
    · exact .inl (Int.not_le.1 a)
  rcases out 0 with a | a <;> rcases out 1 with b | b <;> rcases out 2 with c | c
  · exact ru 0 1 (by decide) ⟨a, b⟩
  · exact ru 0 1 (by decide) ⟨a, b⟩
  · exact ru 0 2 (by decide) ⟨a, c⟩
  · exact rw' 1 2 (by decide) ⟨b, c⟩
  · exact ru 1 2 (by decide) ⟨b, c⟩
  · exact rw' 0 2 (by decide) ⟨a, c⟩
  · exact rw' 0 1 (by decide) ⟨a, b⟩
  · exact rw' 0 1 (by decide) ⟨a, b⟩

/-- First ends first. -/
def straightOrder : List (End (Fin 3)) := [(0, false), (1, false), (2, false), (0, true), (1, true), (2, true)]

/-- Pair 2 written the other way round. -/
def turnedOrder : List (End (Fin 3)) := [(0, false), (1, false), (2, true), (2, false), (0, true), (1, true)]

theorem three_pairs (p : Fin 3) : p ∈ [(0 : Fin 3), 1, 2] := by
  have : ∀ p : Fin 3, p = 0 ∨ p = 1 ∨ p = 2 := by decide
  rcases this p with r | r | r <;> rw [r]
  · exact .head _
  · exact .tail _ (.head _)
  · exact .tail _ (.tail _ (.head _))

/-- Both orders are legal for `crossed`, hold every end once, and send pair 2's tie opposite ways. -/
theorem two_legal_orders : Legal crossed straightOrder ∧ Legal crossed turnedOrder ∧ straightOrder.Perm turnedOrder ∧ straightOrder.Nodup ∧
    (∀ e, e ∈ straightOrder) ∧ firstEnd 2 straightOrder = false ∧ firstEnd 2 turnedOrder = true := by
  refine ⟨by unfold Legal; decide, by unfold Legal; decide,
    ((List.perm_append_comm (l₁ := [((2 : Fin 3), false), (0, true), (1, true)]) (l₂ := [(2, true)])).cons _).cons _, by decide, ?_, by decide, by decide⟩
  rintro ⟨p, d⟩
  have put : (p, d) ∈ ([0, 1, 2].map fun q : Fin 3 => (q, false)) ++ [0, 1, 2].map fun q : Fin 3 => (q, true) := by
    cases d
    · exact List.mem_append_left _ (List.mem_map_of_mem (three_pairs p))
    · exact List.mem_append_right _ (List.mem_map_of_mem (three_pairs p))
  exact put

/-- Settings on `crossed`: a first end reads along (1, 0) or (1, 1), whichever its pair says; a second end is wired to an answer behind it. -/
def crossedMenu : List (Int × Int) := [(1, 0), (1, 1), (12, 5), (12, -5)]

/-- The wires: the second end of pair j reads along (12, 5) if the first end of the next pair answered yes, else along (12, −5). -/
def wired (rec : Rec (End (Fin 3)) {u // u ∈ crossedMenu}) (e : End (Fin 3)) : {u // u ∈ crossedMenu} :=
  if e.2 then
    if answer rec (e.1 + 1, false) = some true then ⟨(12, 5), .tail _ (.tail _ (.head _))⟩ else ⟨(12, -5), .tail _ (.tail _ (.tail _ (.head _)))⟩
  else if e.1 = 0 then ⟨(1, 0), .head _⟩ else ⟨(1, 1), .tail _ (.head _)⟩

/-- The wires read only answers written behind them. -/
theorem wired_reads_behind : ∀ rec rec' e, (∀ x, crossed x e → rec x = rec' x) → wired rec e = wired rec' e := by
  intro rec rec' e h
  unfold wired
  by_cases b : e.2 = true
  · have behind : crossed (e.1 + 1, false) e := ⟨rfl, b, by
      show e.1 + 1 ≠ e.1
      generalize e.1 = i; revert i; decide⟩
    unfold answer; rw [h _ behind]
  · rw [ite_eq_right b, ite_eq_right b]

/-- **The theorem on an order that isn't flat in one direction of space, with wires:** one log with quantum theory's table for all three pairs, and the same table in two orders that
send a tie opposite ways. -/
theorem on_the_crossed_order : ∃ (N : Nat) (L : Pairs (End (Fin 3)) (Fin 3) {u // u ∈ crossedMenu} (Start (Fin 3))) (starts : List (Start (Fin 3))),
    0 < N ∧ L.setting = wired ∧ starts.length = (2 * (N * N)) ^ 3 ∧
    (∀ v : End (Fin 3) → Bool, L.table starts straightOrder (answersAre [0, 1, 2] v) =
      (([0, 1, 2] : List (Fin 3)).map fun p => squared (v (p, false)) (v (p, true)) (settingIn wired v straightOrder (p, false)).1 (settingIn wired v straightOrder (p, true)).1 *
        ((N / size (settingIn wired v straightOrder (p, false)).1) * (N / size (settingIn wired v straightOrder (p, true)).1))).prod) ∧
    L.table starts straightOrder = L.table starts turnedOrder := by
  obtain ⟨legal, legal', perm, nd, full, _, _⟩ := two_legal_orders
  obtain ⟨N, L, starts, hN, _, h1, _, h3, h4, h5⟩ := quantum_odds_and_no_order crossed (ps := [0, 1, 2]) (by decide) three_pairs crossedMenu (by decide) wired wired_reads_behind
  exact ⟨N, L, starts, hN, h1, h3, h4 _ nd full, h5 _ _ legal legal' perm⟩

end OrderNeverShows
