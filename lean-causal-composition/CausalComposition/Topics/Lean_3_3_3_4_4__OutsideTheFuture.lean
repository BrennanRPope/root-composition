/-
  3.3.3.4.4 Nothing shows outside the future
  ==========================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_4__outside-the-future/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  The log is 3.3.3.4.3's (`shareLog`). A future F is a set of events that holds everything after any of its members.
  1. `nothing_shows_outside_the_future`: two histories that differ only inside F give the same table for the record outside F. One argument for all of F: write everything outside F first, then F.
     That is a legal order, because F is a future, so 3.3.3.4.2's `every_legal_order_same_table` gives it the same table, and writing F's events leaves the rest alone.
  2. `far_value_moves`: the exact number of starts in which one end's setting changes the other end's value.
  3. `moves_but_never_shows`: past a score of 2, both about the same far end x: its value must move in some runs, and its odds, with everything else outside F, never do.
  4. `on_the_crossed_order_a_choice_never_shows`: 3.3.3.4.3's order and its settings at 478/169.

  Known physics: no signalling, and that a far value must move past 2. See the page's Known vs new.
-/
import CausalComposition.Topics.Lean_3_3_3_4_3__OrderNeverShows

namespace OutsideTheFuture

open WriteOrder PairsInASquare OrderNeverShows

variable {P S : Type} [DecidableEq P] (k : P → S → S → Nat)

/-! ## 1. A whole future at once -/

/-- F is a future: whatever comes after an event of F is in F. -/
def IsFuture (before : End P → End P → Prop) (F : End P → Bool) : Prop := ∀ x y, F x = true → before x y → F y = true

/-- The record with everything inside F left blank. -/
def outside (F : End P → Bool) (rec : Rec (End P) S) : Rec (End P) S := fun e => if F e then none else rec e

/-- Two lists without repeats and with the same members are one list in two orders. -/
theorem same_members_perm {ι : Type} : ∀ {a b : List ι}, a.Nodup → b.Nodup → (∀ i, i ∈ a ↔ i ∈ b) → a.Perm b
  | [], [], _, _, _ => .nil
  | [], i :: _, _, _, h => absurd ((h i).2 (List.mem_cons_self ..)) (List.not_mem_nil)
  | i :: a, b, ha, hb, h => by
    obtain ⟨u, v, rfl⟩ := List.append_of_mem ((h i).1 (List.mem_cons_self ..))
    have p : (u ++ i :: v).Perm (i :: (u ++ v)) := List.perm_middle
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 ha
    obtain ⟨m1, m2⟩ := List.nodup_cons.1 (p.nodup_iff.1 hb)
    refine .trans (.cons i (same_members_perm n2 m2 fun j => ⟨fun hj => ?_, fun hj => ?_⟩)) p.symm
    · exact (List.mem_cons.1 (p.mem_iff.1 ((h j).1 (List.mem_cons_of_mem _ hj)))).resolve_left fun e => n1 (e ▸ hj)
    · exact (List.mem_cons.1 ((h j).2 (p.mem_iff.2 (List.mem_cons_of_mem _ hj)))).resolve_left fun e => m1 (e ▸ hj)

omit [DecidableEq P] in
/-- Outside first, then the future: the same events, in an order that is legal too. -/
theorem future_last_is_legal {before : End P → End P → Prop} {F : End P → Bool} (future : IsFuture before F) {l : List (End P)} (legal : Legal before l) :
    Legal before (l.filter (fun e => !F e) ++ l.filter F) ∧ l.Perm (l.filter (fun e => !F e) ++ l.filter F) := by
  refine ⟨List.pairwise_append.2 ⟨legal.filter _, legal.filter _, fun x hx y hy b => ?_⟩, ((List.filter_append_perm F l).symm.trans List.perm_append_comm)⟩
  have out := (List.mem_filter.1 hx).2
  rw [future y x (List.mem_filter.1 hy).2 b] at out; cases out

/-- Two rules that agree at the events of l write the same record along l. -/
theorem same_rule_same_record {setting setting' : Rec (End P) S → End P → S} (s : Start P) : ∀ (l : List (End P)) (rec : Rec (End P) S),
    (∀ e ∈ l, ∀ rec, setting rec e = setting' rec e) → l.foldl ((shareLog k setting).write s) rec = l.foldl ((shareLog k setting').write s) rec
  | [], _, _ => rfl
  | e :: l, rec, h => by
    have one : (shareLog k setting).write s rec e = (shareLog k setting').write s rec e := by
      have r : setting rec e = setting' rec e := h e (List.mem_cons_self ..) rec
      funext x
      show (if x = e then keep (rec e) (written k setting rec e (s e.1), setting rec e) else rec x) =
        if x = e then keep (rec e) (written k setting' rec e (s e.1), setting' rec e) else rec x
      unfold written; rw [r]
    show l.foldl _ _ = l.foldl _ _
    rw [one]; exact same_rule_same_record s l _ fun d hd => h d (List.mem_cons_of_mem _ hd)

/-- **Nothing shows outside the future.**
Plain words: let two histories of the log differ in any way inside a future F: other settings there, other wires, other events. Then every yes-or-no question about the record outside F gets the same number of yeses over the starts.
Shape: a cone hanging from the choice. Whatever is changed inside it, the picture outside stays as it was.
Formal: if two local setting rules agree outside F, and the legal orders l and l' hold each event at most once and the same events outside F, then the tables of `ask ∘ outside F` are equal. -/
theorem nothing_shows_outside_the_future {before : End P → End P → Prop} {F : End P → Bool} (future : IsFuture before F) {n : Nat} {ps : List P} (nd : ps.Nodup)
    (all : ∀ p, p ∈ ps) {setting setting' : Rec (End P) S → End P → S} (loc : (shareLog k setting).Local before) (loc' : (shareLog k setting').Local before)
    (same : ∀ rec e, F e = false → setting rec e = setting' rec e) {l l' : List (End P)} (legal : Legal before l) (legal' : Legal before l') (once : l.Nodup) (once' : l'.Nodup)
    (events : ∀ e, F e = false → (e ∈ l ↔ e ∈ l')) (ask : Rec (End P) S → Bool) :
    (shareLog k setting).table (startsFrom (coinAndNumber n) ps) l (fun rec => ask (outside F rec)) =
      (shareLog k setting').table (startsFrom (coinAndNumber n) ps) l' (fun rec => ask (outside F rec)) := by
  have even : ∀ p, ((startsFrom (coinAndNumber n) ps).map (turnCoin p)).Perm (startsFrom (coinAndNumber n) ps) := fun p => starts_even (coin_even n) p ps (all p) nd
  -- the future written last adds nothing to the record outside it
  have drop : ∀ (r : Rec (End P) S → End P → S) (o m : List (End P)), (∀ e ∈ m, F e = true) →
      (shareLog k r).table (startsFrom (coinAndNumber n) ps) (o ++ m) (fun rec => ask (outside F rec)) = (shareLog k r).table (startsFrom (coinAndNumber n) ps) o (fun rec => ask (outside F rec)) := by
    intro r o m inside
    refine congrArg (fun f => List.countP f _) (funext fun s => congrArg ask (funext fun e => ?_))
    show (if F e then none else (shareLog k r).run s (o ++ m) e) = if F e then none else (shareLog k r).run s o e
    cases h : F e with
    | true => rfl
    | false => unfold Pairs.run; rw [List.foldl_append]; exact unwritten_of_not_mem _ s m _ fun hm => by rw [inside e hm] at h; cases h
  -- so each history has the table of its own outside part
  have cut : ∀ {r : Rec (End P) S → End P → S} {l : List (End P)}, (shareLog k r).Local before → Legal before l →
      (shareLog k r).table (startsFrom (coinAndNumber n) ps) l (fun rec => ask (outside F rec)) =
        (shareLog k r).table (startsFrom (coinAndNumber n) ps) (l.filter fun e => !F e) (fun rec => ask (outside F rec)) := by
    intro r l lr legal
    obtain ⟨last, p⟩ := future_last_is_legal future legal
    rw [every_legal_order_same_table (shareLog k r) lr _ even legal last p]
    exact drop r _ _ fun e he => (List.mem_filter.1 he).2
  have out : ∀ {l : List (End P)} {e}, e ∈ l.filter (fun e => !F e) ↔ e ∈ l ∧ F e = false := fun {l e} => by
    rw [List.mem_filter]; cases F e <;> simp
  rw [cut loc legal, cut loc' legal', ← every_legal_order_same_table (shareLog k setting') loc' _ even (legal.filter _) (legal'.filter _)
    (same_members_perm (once.filter _) (once'.filter _) fun e => by
      rw [out, out]; exact ⟨fun h => ⟨(events e h.2).1 h.1, h.2⟩, fun h => ⟨(events e h.2).2 h.1, h.2⟩⟩)]
  exact congrArg (fun f => List.countP f _) (funext fun s => congrArg (fun rec => ask (outside F rec))
    (same_rule_same_record k s _ _ fun e he rec => same rec e (out.1 he).2))

/-! ## 2. How often the far value moves -/

/-- Pair p's agreement count, with a the setting at end (p, d) and b the setting at the other end. -/
def countFrom (p : P) (d : Bool) (a b : S) : Nat := if d then k p b a else k p a b

/-- The value at the end written second: the first end's, turned over when the number is not below the count. -/
theorem value_at_second_end {setting : Rec (End P) S → End P → S} {ps : List P} (all : ∀ p, p ∈ ps) {l : List (End P)} (once : l.Nodup) {p : P} {d : Bool}
    (both : ∀ c, (p, c) ∈ l) (first : firstEnd p l = d) {a b : S} (fa : ∀ rec, setting rec (p, d) = a) (fb : ∀ rec, setting rec (p, !d) = b) (s : Start P) :
    answer ((shareLog k setting).run s l) (p, !d) = some (((s p).1 ^^ d) ^^ !decide ((s p).2 < countFrom k p d a b)) := by
  cases d
  · have := (pair_values k setting all once both fa fb s).2
    rw [first] at this; exact this
  · have := (pair_values k setting all once both fb fa s).2
    rw [first] at this; exact this

/-- Two values got from one coin differ exactly when one was turned over and the other wasn't. -/
theorem turned_apart (c d i j : Bool) : decide (some ((c ^^ d) ^^ !i) ≠ some ((c ^^ d) ^^ !j)) = (i != j) := by
  revert c d i j; decide

/-- The gap between two whole numbers, whichever is larger. -/
def gap (a b : Nat) : Nat := (a - b) + (b - a)

/-- Numbers below n that are below one count and not below the other: exactly the gap. Shape: two marks on one row of boxes, and the boxes between them. -/
theorem numbers_between {n K K' : Nat} (h : K ≤ n) (h' : K' ≤ n) : (List.range n).countP (fun u => decide (u < K) != decide (u < K')) = gap K K' := by
  have low : ∀ {K K'}, K ≤ K' → K ≤ n → K' ≤ n → (List.range n).countP (fun u => decide (u < K) != decide (u < K')) = K' - K := by
    intro K K' le h h'
    have add : ∀ r : List Nat, r.countP (fun u => decide (u < K')) = r.countP (fun u => decide (u < K)) + r.countP (fun u => decide (u < K) != decide (u < K')) := by
      intro r
      induction r with
      | nil => rfl
      | cons u r ih =>
        rw [List.countP_cons, List.countP_cons, List.countP_cons, ih, Nat.add_add_add_comm]
        congr 1
        by_cases a : u < K
        · rw [decide_eq_true a, decide_eq_true (Nat.lt_of_lt_of_le a le)]; rfl
        · rw [decide_eq_false a]; cases decide (u < K') <;> rfl
    have e := add (List.range n)
    rw [count_below n h', count_below n h] at e
    exact (Nat.sub_eq_of_eq_add (e.trans (Nat.add_comm _ _))).symm
  unfold gap
  rcases Nat.le_total K K' with le | le
  · rw [low le h h', Nat.sub_eq_zero_of_le le, Nat.zero_add]
  · rw [Nat.sub_eq_zero_of_le le, Nat.add_zero, ← low le h' h]
    exact congrArg (fun f => List.countP f _) (funext fun u => by cases decide (u < K) <;> cases decide (u < K') <;> rfl)

/-- **How often the far value moves.** With (p, d) written first in both histories and its setting going from a to a', the value at (p, !d) differs in exactly
2 · |k(a, b) − k(a', b)| · (2n)^(pairs − 1) starts. Shape: the boxes between two marks, on both sides of the coin, times every choice for the other pairs. -/
theorem far_value_moves {n : Nat} (pos : 0 < n) (hk : ∀ p a b, k p a b ≤ n) {ps : List P} (nd : ps.Nodup) (all : ∀ p, p ∈ ps) {setting setting' : Rec (End P) S → End P → S} {l l' : List (End P)}
    (once : l.Nodup) (once' : l'.Nodup) {p : P} {d : Bool} (both : ∀ c, (p, c) ∈ l) (both' : ∀ c, (p, c) ∈ l') (first : firstEnd p l = d) (first' : firstEnd p l' = d) {a a' b : S}
    (fa : ∀ rec, setting rec (p, d) = a) (fa' : ∀ rec, setting' rec (p, d) = a') (fb : ∀ rec, setting rec (p, !d) = b) (fb' : ∀ rec, setting' rec (p, !d) = b) :
    (startsFrom (coinAndNumber n) ps).countP (fun s => decide (answer ((shareLog k setting).run s l) (p, !d) ≠ answer ((shareLog k setting').run s l') (p, !d))) =
      2 * gap (countFrom k p d a b) (countFrom k p d a' b) * (2 * n) ^ (ps.length - 1) := by
  have bound : ∀ a, countFrom k p d a b ≤ n := fun a => by unfold countFrom; cases d <;> exact hk ..
  have asks : (fun s : Start P => decide (answer ((shareLog k setting).run s l) (p, !d) ≠ answer ((shareLog k setting').run s l') (p, !d))) =
      fun s => decide ((s p).2 < countFrom k p d a b) != decide ((s p).2 < countFrom k p d a' b) := funext fun s => by
    rw [value_at_second_end k all once both first fa fb s, value_at_second_end k all once' both' first' fa' fb' s]
    exact turned_apart _ _ _ _
  have row : (coinAndNumber n).countP (fun c => decide (c.2 < countFrom k p d a b) != decide (c.2 < countFrom k p d a' b)) = 2 * gap (countFrom k p d a b) (countFrom k p d a' b) := by
    unfold coinAndNumber
    rw [List.countP_append, List.countP_map, List.countP_map, Nat.two_mul]
    exact congr (congrArg _ (numbers_between (bound a) (bound a'))) (numbers_between (bound a) (bound a'))
  have len : ps.length = ps.length - 1 + 1 := (Nat.sub_add_cancel (List.length_pos_of_mem (all p))).symm
  refine Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (by decide : 0 < 2) pos) ?_
  rw [asks, one_pair_asked n nd (all p) fun c => decide (c.2 < countFrom k p d a b) != decide (c.2 < countFrom k p d a' b), row,
    Nat.mul_assoc _ _ (2 * n), ← Nat.pow_succ, Nat.succ_eq_add_one, ← len]

/-! ## 3. The two halves about one far end -/

/-- A rule with two settings held: a at the event y, b at the event x, and the rule everywhere else. -/
def hold (y x : End P) (a b : S) (setting : Rec (End P) S → End P → S) : Rec (End P) S → End P → S :=
  fun rec e => if e = y then a else if e = x then b else setting rec e

/-- Holding two settings reads nothing new. -/
theorem holding_reads_behind {before : End P → End P → Prop} {setting : Rec (End P) S → End P → S} (loc : (shareLog k setting).Local before) (y x : End P) (a b : S) :
    (shareLog k (hold y x a b setting)).Local before := fun rec rec' e h => by
  show (if e = y then a else if e = x then b else setting rec e) = if e = y then a else if e = x then b else setting rec' e
  rw [show setting rec e = setting rec' e from loc rec rec' e h]

/-- **A far value must move, and never shows it.**
Plain words: one pair has an end y inside a future and an end x outside it, and its shares score past 2. Hold x's setting at b and change y's from a₀ to a₁. In exactly 2 · |k(a₀, b) − k(a₁, b)| · (2n)^(pairs − 1)
starts the value written at x changes, and for one of the two settings b₀, b₁ that is more than none. Yet every yes-or-no question about the record outside the future, x included, keeps its count, whatever else inside it changes too.
Formal: conjuncts (exact count) and (equal tables) for every b, then (positive for b₀ or b₁). -/
theorem moves_but_never_shows {before : End P → End P → Prop} {F : End P → Bool} (future : IsFuture before F) {n : Nat} (hk : ∀ p a b, k p a b ≤ n) {ps : List P} (nd : ps.Nodup)
    (all : ∀ p, p ∈ ps) {setting : Rec (End P) S → End P → S} (loc : (shareLog k setting).Local before) {l : List (End P)} (legal : Legal before l) (once : l.Nodup) {p : P} {d : Bool}
    (both : ∀ c, (p, c) ∈ l) (first : firstEnd p l = d) (inside : F (p, d) = true) (far : F (p, !d) = false) {a₀ a₁ b₀ b₁ : S}
    (past_two : 2 * n + countFrom k p d a₁ b₁ < countFrom k p d a₀ b₀ + countFrom k p d a₀ b₁ + countFrom k p d a₁ b₀) :
    let run := fun a b s => (shareLog k (hold (p, d) (p, !d) a b setting)).run s l
    let starts := startsFrom (coinAndNumber n) ps
    let moved := fun b => starts.countP fun s => decide (answer (run a₀ b s) (p, !d) ≠ answer (run a₁ b s) (p, !d))
    (∀ b, moved b = 2 * gap (countFrom k p d a₀ b) (countFrom k p d a₁ b) * (2 * n) ^ (ps.length - 1) ∧
      ∀ (setting' : Rec (End P) S → End P → S) (l' : List (End P)), (shareLog k setting').Local before → Legal before l' → l'.Nodup → (∀ e, F e = false → (e ∈ l ↔ e ∈ l')) →
        (∀ rec e, F e = false → hold (p, d) (p, !d) a₁ b setting rec e = setting' rec e) → ∀ ask : Rec (End P) S → Bool,
        starts.countP (fun s => ask (outside F (run a₀ b s))) = starts.countP (fun s => ask (outside F ((shareLog k setting').run s l')))) ∧
    (0 < moved b₀ ∨ 0 < moved b₁) := by
  intro run starts moved
  have bound : ∀ a b, countFrom k p d a b ≤ n := fun a b => by unfold countFrom; cases d <;> exact hk ..
  have ne : ((p, !d) : End P) ≠ (p, d) := fun h => by have := congrArg Prod.snd h; cases d <;> cases this
  have pos : 0 < n := Nat.pos_of_ne_zero fun z => by
    have z' := fun a b => Nat.le_zero.1 (z ▸ bound a b)
    rw [z', z', z', z', z] at past_two; exact absurd past_two (Nat.lt_irrefl 0)
  have at_y : ∀ a b rec, hold (p, d) (p, !d) a b setting rec (p, d) = a := fun _ _ _ => ite_eq_left rfl
  have at_x : ∀ a b rec, hold (p, d) (p, !d) a b setting rec (p, !d) = b := fun _ _ _ => (ite_eq_right ne).trans (ite_eq_left rfl)
  have held := fun a b => holding_reads_behind k loc (p, d) (p, !d) a b
  have exact_count : ∀ b, moved b = 2 * gap (countFrom k p d a₀ b) (countFrom k p d a₁ b) * (2 * n) ^ (ps.length - 1) := fun b =>
    far_value_moves k pos hk nd all once once both both first first (at_y a₀ b) (at_y a₁ b) (at_x a₀ b) (at_x a₁ b)
  refine ⟨fun b => ⟨exact_count b, fun setting' l' loc' legal' once' events agree ask => ?_⟩, ?_⟩
  · refine nothing_shows_outside_the_future k future nd all (held a₀ b) loc' (fun rec e he => .trans ?_ (agree rec e he)) legal legal' once once' events ask
    have : e ≠ (p, d) := fun h => by rw [h, inside] at he; cases he
    exact (ite_eq_right this).trans (ite_eq_right this).symm
  · have some_gap : 0 < gap (countFrom k p d a₀ b₀) (countFrom k p d a₁ b₀) ∨ 0 < gap (countFrom k p d a₀ b₁) (countFrom k p d a₁ b₁) := by
      rcases Nat.eq_zero_or_pos (gap (countFrom k p d a₀ b₀) (countFrom k p d a₁ b₀)) with z | z
      · rcases Nat.eq_zero_or_pos (gap (countFrom k p d a₀ b₁) (countFrom k p d a₁ b₁)) with w | w
        · have same : ∀ {a b}, gap a b = 0 → a = b := fun h => by
            obtain ⟨u, v⟩ := Nat.add_eq_zero_iff.1 h
            exact Nat.le_antisymm (Nat.le_of_sub_eq_zero u) (Nat.le_of_sub_eq_zero v)
          rw [same z, same w, Nat.add_right_comm, ← Nat.two_mul] at past_two
          exact absurd (Nat.mul_le_mul_left 2 (bound _ _)) (Nat.not_le.2 (Nat.lt_of_add_lt_add_right past_two))
        · exact .inr w
      · exact .inl z
    have up : ∀ {g}, 0 < g → 0 < 2 * g * (2 * n) ^ (ps.length - 1) := fun h => Nat.mul_pos (Nat.mul_pos (by decide) h) (Nat.pow_pos (Nat.mul_pos (by decide) pos))
    rw [exact_count, exact_count]; exact some_gap.imp up up

/-! ## 4. Quantum theory's shares, on an order that isn't flat in one direction of space -/

/-- The future of pair 0's first end on 3.3.3.4.3's crossed order: itself and the second ends of pairs 1 and 2. Pair 0's own second end is outside. -/
def behindPairZero (e : End (Fin 3)) : Bool := if e.2 then decide (e.1 ≠ 0) else decide (e.1 = 0)

/-- **Numbers, at 478/169.** Three pairs on the crossed order, with settings wired to earlier answers. Hold pair 0's second end at (12, −5) and turn its first end from (1, 0) to (1, 1): the far value changes in 239
of every 338 starts, and at (12, 5) in 1 of every 338. No question about the record outside the first end's future gets a different count. -/
theorem on_the_crossed_order_a_choice_never_shows :
    let k := fun (_ : Fin 3) (u v : {u // u ∈ crossedMenu}) => quantumCount 338 u.1 v.1
    let arrow := fun i : Fin 4 => (⟨crossedMenu[i], List.getElem_mem _⟩ : {u // u ∈ crossedMenu})
    let run := fun a b s => (shareLog k (hold (0, false) (0, true) a b wired)).run s straightOrder
    let starts := startsFrom (coinAndNumber (338 * 338)) [0, 1, 2]
    let moved := fun b => starts.countP fun s => decide (answer (run (arrow 0) b s) (0, true) ≠ answer (run (arrow 1) b s) (0, true))
    IsFuture crossed behindPairZero ∧ moved (arrow 3) * 338 = 239 * starts.length ∧ moved (arrow 2) * 338 = 1 * starts.length ∧
    ∀ b (ask : Rec (End (Fin 3)) {u // u ∈ crossedMenu} → Bool),
      starts.countP (fun s => ask (outside behindPairZero (run (arrow 0) b s))) = starts.countP (fun s => ask (outside behindPairZero (run (arrow 1) b s))) := by
  intro k arrow run starts moved
  have sizes : ∀ u ∈ crossedMenu, size u * (338 / size u) = 338 := by decide
  have future : IsFuture crossed behindPairZero := by
    rintro ⟨i, c⟩ ⟨j, d⟩; unfold crossed behindPairZero; revert i c j d; decide
  obtain ⟨legal, _, _, once, full, _, _⟩ := two_legal_orders
  obtain ⟨each, _⟩ := moves_but_never_shows k future (n := 338 * 338) (ps := [0, 1, 2]) (setting := wired) (p := 0) (d := false) (a₀ := arrow 0) (a₁ := arrow 1) (b₀ := arrow 2) (b₁ := arrow 3)
    (fun _ a b => (quantum_share (sizes a.1 a.2) (sizes b.1 b.2)).1) (by decide) three_pairs wired_reads_behind legal once (fun _ => full _) (by decide) (by decide) (by decide) (by decide)
  have count : ∀ b, moved b = _ := fun b => (each b).1
  refine ⟨future, ?_, ?_, fun b ask => (each b).2 _ _ (holding_reads_behind (setting := wired) k wired_reads_behind _ _ _ _) legal once (fun _ _ => Iff.rfl) (fun _ _ _ => rfl) ask⟩
  · rw [count, starts_length]; decide
  · rw [count, starts_length]; decide

end OutsideTheFuture
