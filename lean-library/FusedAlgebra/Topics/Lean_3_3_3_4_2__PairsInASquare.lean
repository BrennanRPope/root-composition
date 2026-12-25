/-
  3.3.3.4.2 Pairs in a square: one entry for a pair, or a hidden order?
  =====================================================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_2__pairs-in-a-square/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  The square. Two pairs shared by two places. One place reads pair 1 and then pair 2, the other pair 2 and then pair 1. A wire lets the
  first value at a place choose the setting of its second reading.

  A. One entry for the pair: a rule writes both values at once from a start and both settings. Going round the square turns one
     value into one value, so there may be one answer, two or none. `loop_with_no_answer`, `loop_with_two_answers`: if one end of pair 1 ever looks at the
     far setting, and the matching end of pair 2 does, some wiring has none and some has two.
     `one_answer_if_first_end_never_looks` and its mirror: if one of them never looks, every wiring has exactly one. `alike_ends_past_two_break_a_loop`: a rule that
     treats its two ends alike and has a run past 2 has a wiring with no answer.
  B. The hidden order with one fixed start for any number of pairs. `Pairs` holds a coin for each pair and a rule for when its two values
     agree. `order_never_shows`: swapping two far-apart neighbours in the write order changes no table, wires included; so (`every_legal_order_same_table`)
     every legal write order gives the same table.

     `off_strand_swap_changes_no_value`: between events of different pairs the swap changes no value either; `same_directions_same_values`: a run
     depends on the write order only through which end of each strand goes first.

  Known: that a loop with a value that is not yet fixed can have no solution or several is the standard trouble with closed loops; that
  far-apart readings commute is standard. See the page's Known vs new.
-/
import FusedAlgebra.Topics.Lean_3_3_3_4_1__WriteOrder

namespace PairsInASquare

open SwapTheReads WriteOrder Entanglement

variable {σ : Type}

/-! ## A. One entry for the pair, on the square -/

/-- A rule for a pair written as one entry: from the start and both settings, both values (A's, B's). -/
abbrev PairRule (σ : Type) := σ → Bool → Bool → Bool × Bool

/-- End A looks at the far setting: from some start and own setting, its value changes with B's setting. -/
def ALooks (r : PairRule σ) : Prop := ∃ s a, (r s a false).1 ≠ (r s a true).1

/-- End B looks at the far setting. -/
def BLooks (r : PairRule σ) : Prop := ∃ s b, (r s false b).2 ≠ (r s true b).2

/-- **An answer on the square.** Pair 1 has settings (a, g y) and pair 2 has (f x, b): A's value x on pair 1 chooses A's setting on
pair 2, and B's value y on pair 2 chooses B's setting on pair 1. -/
def Answer (r₁ r₂ : PairRule σ) (s₁ s₂ : σ) (a b : Bool) (f g : Bool → Bool) (x y : Bool) : Prop :=
  x = (r₁ s₁ a (g y)).1 ∧ y = (r₂ s₂ (f x) b).2

/-- Among two values, the one that isn't b is the other one. -/
theorem other_value : ∀ a b c : Bool, a ≠ b → b ≠ c → a = c := by decide

/-- A yes-or-no value that moves with a yes-or-no choice can be made any function of it, by a wire. -/
theorem wire (h : Bool → Bool) (move : h false ≠ h true) (want : Bool → Bool) : ∃ g : Bool → Bool, ∀ y, h (g y) = want y :=
  ⟨fun y => if h true = want y then true else false, fun y => by
    by_cases e : h true = want y
    · simp only [if_pos e]; exact e
    · simp only [if_neg e]; exact other_value _ _ _ move e⟩

/-- **A square with no answer.**
Plain words: wire one side to copy the value and the other to flip it. Then the first value would have to be its own opposite. -/
theorem loop_with_no_answer {r₁ r₂ : PairRule σ} (h₁ : ALooks r₁) (h₂ : BLooks r₂) :
    ∃ s₁ s₂ a b f g, ∀ x y, ¬ Answer r₁ r₂ s₁ s₂ a b f g x y := by
  obtain ⟨s₁, a, m₁⟩ := h₁
  obtain ⟨s₂, b, m₂⟩ := h₂
  obtain ⟨g, hg⟩ := wire (fun q => (r₁ s₁ a q).1) m₁ (fun y => !y)
  obtain ⟨f, hf⟩ := wire (fun q => (r₂ s₂ q b).2) m₂ (fun x => x)
  refine ⟨s₁, s₂, a, b, f, g, fun x y h => ?_⟩
  have hx : x = !y := h.1.trans (hg y)
  have hy : y = x := h.2.trans (hf x)
  rw [hy] at hx
  cases x <;> exact absurd hx (by decide)

/-- **A square with two answers.**
Plain words: wire both sides to copy. Then any first value supports itself, and nothing says which it is. -/
theorem loop_with_two_answers {r₁ r₂ : PairRule σ} (h₁ : ALooks r₁) (h₂ : BLooks r₂) :
    ∃ s₁ s₂ a b f g, ∀ x, Answer r₁ r₂ s₁ s₂ a b f g x x := by
  obtain ⟨s₁, a, m₁⟩ := h₁
  obtain ⟨s₂, b, m₂⟩ := h₂
  obtain ⟨g, hg⟩ := wire (fun q => (r₁ s₁ a q).1) m₁ (fun y => y)
  obtain ⟨f, hf⟩ := wire (fun q => (r₂ s₂ q b).2) m₂ (fun x => x)
  exact ⟨s₁, s₂, a, b, f, g, fun x => ⟨(hg x).symm, (hf x).symm⟩⟩

/-- **One answer always, if A's end of pair 1 never looks at the far setting.** That end goes first in all but name.
Formal: if A's value under r₁ is the same for both of B's settings, there is exactly one answer in every wiring. -/
theorem one_answer_if_first_end_never_looks {r₁ r₂ : PairRule σ} (h : ∀ s a, (r₁ s a false).1 = (r₁ s a true).1)
    (s₁ s₂ : σ) (a b : Bool) (f g : Bool → Bool) :
    ∃ x y, Answer r₁ r₂ s₁ s₂ a b f g x y ∧ ∀ x' y', Answer r₁ r₂ s₁ s₂ a b f g x' y' → x' = x ∧ y' = y := by
  have k : ∀ q, (r₁ s₁ a q).1 = (r₁ s₁ a true).1 := fun q => by cases q; exact h s₁ a; rfl
  refine ⟨(r₁ s₁ a true).1, (r₂ s₂ (f (r₁ s₁ a true).1) b).2, ⟨(k _).symm, rfl⟩, fun x' y' h' => ?_⟩
  have hx : x' = (r₁ s₁ a true).1 := h'.1.trans (k _)
  exact ⟨hx, by rw [← hx]; exact h'.2⟩

/-- The mirror: one answer always, if B's end of pair 2 never looks at the far setting. -/
theorem one_answer_if_second_end_never_looks {r₁ r₂ : PairRule σ} (h : ∀ s b, (r₂ s false b).2 = (r₂ s true b).2)
    (s₁ s₂ : σ) (a b : Bool) (f g : Bool → Bool) :
    ∃ x y, Answer r₁ r₂ s₁ s₂ a b f g x y ∧ ∀ x' y', Answer r₁ r₂ s₁ s₂ a b f g x' y' → x' = x ∧ y' = y := by
  have k : ∀ q, (r₂ s₂ q b).2 = (r₂ s₂ true b).2 := fun q => by cases q; exact h s₂ b; rfl
  refine ⟨(r₁ s₁ a (g (r₂ s₂ true b).2)).1, (r₂ s₂ true b).2, ⟨rfl, (k _).symm⟩, fun x' y' h' => ?_⟩
  have hy : y' = (r₂ s₂ true b).2 := h'.2.trans (k _)
  exact ⟨by rw [← hy]; exact h'.1, hy⟩

/-- **Past 2, some end looks at the far setting.**
Formal: if in run s neither value moves with the far setting, the run's sum is 2 or −2. -/
theorem no_end_looks_is_two (r : PairRule σ) (s : σ) (hA : ∀ a, (r s a false).1 = (r s a true).1)
    (hB : ∀ b, (r s false b).2 = (r s true b).2) : chshOf (r s) = 2 ∨ chshOf (r s) = -2 := by
  have e : chshOf (r s) = chshFixed ((r s false true).1, (r s true true).1, (r s true false).2, (r s true true).2) := by
    simp only [chshOf, hA, hB, chshFixed]
  rw [e]
  exact chshFixed_pm _

/-- **A pair whose two ends are alike, past 2, breaks a loop.**
Plain words: if neither end is special, then whatever one end does in one start, the other does in the mirrored start. Past 2 some
end looks at the far setting, so both do, and then the square can be wired to have no answer.
Formal: let `mirror` turn a start round, so that the rule writes the two values swapped at the settings swapped. If some run's sum is neither 2 nor −2, some
wiring of two such pairs has no answer. -/
theorem alike_ends_past_two_break_a_loop (r : PairRule σ) (mirror : σ → σ)
    (alike : ∀ s a b, r (mirror s) b a = ((r s a b).2, (r s a b).1)) (s : σ)
    (past : chshOf (r s) ≠ 2 ∧ chshOf (r s) ≠ -2) :
    ∃ s₁ s₂ a b f g, ∀ x y, ¬ Answer r r s₁ s₂ a b f g x y := by
  have toB : ALooks r → BLooks r := fun ⟨t, a, m⟩ => ⟨mirror t, a, by rw [alike, alike]; exact m⟩
  have toA : BLooks r → ALooks r := fun ⟨t, b, m⟩ => ⟨mirror t, b, by rw [alike, alike]; exact m⟩
  have search : ALooks r ∨ BLooks r := by
    by_cases h0 : (r s false false).1 = (r s false true).1
    · by_cases h1 : (r s true false).1 = (r s true true).1
      · by_cases h2 : (r s false false).2 = (r s true false).2
        · by_cases h3 : (r s false true).2 = (r s true true).2
          · refine absurd (no_end_looks_is_two r s (fun a => ?_) (fun b => ?_)) (fun h => h.elim past.1 past.2)
            · cases a; exact h0; exact h1
            · cases b; exact h2; exact h3
          · exact .inr ⟨s, true, h3⟩
        · exact .inr ⟨s, false, h2⟩
      · exact .inl ⟨s, true, h1⟩
    · exact .inl ⟨s, false, h0⟩
  rcases search with h | h
  · exact loop_with_no_answer h (toB h)
  · exact loop_with_no_answer (toA h) h

/-! ## B. One fixed start for any number of pairs -/

variable {E P S : Type} [DecidableEq E] [DecidableEq P]

/-- **A log of pairs with one fixed start.**
Plain words: each event reads one end of one pair. A start holds a coin for each pair and whatever settles whether the pair's
two values will agree at given settings. `flip p` turns pair p's coin over and touches nothing else.
`setting` may use everything written before the event: that is what a wire is. -/
structure Pairs (E P S σ : Type) [DecidableEq P] where
  pair : E → P
  side : E → Bool
  partner : E → E
  partner_partner : ∀ e, partner (partner e) = e
  pair_partner : ∀ e, pair (partner e) = pair e
  side_partner : ∀ e, side (partner e) = !side e
  only_two : ∀ e e', pair e = pair e' → e' = e ∨ e' = partner e
  coin : σ → P → Bool
  agree : σ → P → S → S → Bool
  flip : P → σ → σ
  coin_flip : ∀ p s q, coin (flip p s) q = if q = p then !coin s q else coin s q
  agree_flip : ∀ p s, agree (flip p s) = agree s
  setting : (E → Option (Bool × S)) → E → S

variable (L : Pairs E P S σ)

/-- The record: for each event, its value and setting, once written. -/
abbrev Rec (E S : Type) := E → Option (Bool × S)

/-- Do the two ends of e's pair agree, when e is read with setting b and its partner was read with setting a? -/
def Pairs.agrees (s : σ) (e : E) (b a : S) : Bool :=
  if L.side e then L.agree s (L.pair e) a b else L.agree s (L.pair e) b a

/-- **The value written at e.** First of its pair: the pair's coin, turned over on one side. Second: the partner's value, turned over
unless the start says the two agree. -/
def Pairs.value (s : σ) (rec : Rec E S) (e : E) : Bool :=
  match rec (L.partner e) with
  | none => L.coin s (L.pair e) ^^ L.side e
  | some (v, a) => v ^^ !L.agrees s e (L.setting rec e) a

/-- Keep what is written; otherwise write w. -/
def keep (old : Option (Bool × S)) (w : Bool × S) : Option (Bool × S) :=
  match old with
  | none => some w
  | some v => some v

/-- Write e, unless it is already written. -/
def Pairs.write (s : σ) (rec : Rec E S) (e : E) : Rec E S := fun x =>
  if x = e then keep (rec e) (L.value s rec e, L.setting rec e) else rec x

/-- The record a write order leaves. -/
def Pairs.run (s : σ) (l : List E) : Rec E S := l.foldl (L.write s) fun _ => none

/-- **The table:** for every yes-or-no question about the record, how many of the starts answer yes. -/
def Pairs.table (starts : List σ) (l : List E) : (Rec E S → Bool) → Nat := fun ask => starts.countP fun s => ask (L.run s l)

/-- Settings look only at what happened before. -/
def Pairs.Local (before : E → E → Prop) : Prop :=
  ∀ rec rec' e, (∀ x, before x e → rec x = rec' x) → L.setting rec e = L.setting rec' e

theorem partner_ne (e : E) : L.partner e ≠ e := fun h => by
  have := L.side_partner e
  rw [h] at this
  cases hs : L.side e <;> rw [hs] at this <;> exact absurd this (by decide)

theorem write_at (s : σ) (rec : Rec E S) (e : E) :
    L.write s rec e e = keep (rec e) (L.value s rec e, L.setting rec e) := by
  unfold Pairs.write; rw [if_pos rfl]

theorem write_other (s : σ) (rec : Rec E S) {e x : E} (h : x ≠ e) : L.write s rec e x = rec x := by
  unfold Pairs.write; rw [if_neg h]

/-- Writing an event again changes nothing. -/
theorem write_written (s : σ) (rec : Rec E S) (e : E) (w : Bool × S) (h : rec e = some w) : L.write s rec e = rec := by
  funext x
  by_cases hx : x = e
  · rw [hx, write_at, h]; rfl
  · exact write_other L s rec hx

/-- The setting of y doesn't see a far-apart x being written. -/
theorem setting_far {before : E → E → Prop} (loc : L.Local before) (s : σ) (rec : Rec E S) {x y : E} (h : ¬ before x y) :
    L.setting (L.write s rec x) y = L.setting rec y :=
  loc _ _ _ fun z hz => write_other L s rec fun e => h (e ▸ hz)

/-- Two far-apart events of different pairs: the order of writing changes no value. -/
theorem swap_different_pairs {before : E → E → Prop} (loc : L.Local before) (s : σ) (rec : Rec E S) {x y : E}
    (hxy : ¬ before x y) (hyx : ¬ before y x) (hp : L.pair x ≠ L.pair y) :
    L.write s (L.write s rec x) y = L.write s (L.write s rec y) x := by
  have ne : x ≠ y := fun e => hp (by rw [e])
  have v1 : L.value s (L.write s rec x) y = L.value s rec y := by
    have q : L.write s rec x (L.partner y) = rec (L.partner y) :=
      write_other L s rec fun e => hp (by rw [← e, L.pair_partner])
    unfold Pairs.value; rw [q, setting_far L loc s rec hxy]
  have v2 : L.value s (L.write s rec y) x = L.value s rec x := by
    have q : L.write s rec y (L.partner x) = rec (L.partner x) :=
      write_other L s rec fun e => hp (by rw [← e, L.pair_partner])
    unfold Pairs.value; rw [q, setting_far L loc s rec hyx]
  have at_x : L.write s (L.write s rec y) x x = L.write s rec x x := by
    rw [write_at, write_at, write_other L s rec ne, v2, setting_far L loc s rec hyx]
  have at_y : L.write s (L.write s rec x) y y = L.write s rec y y := by
    rw [write_at, write_at, write_other L s rec (Ne.symm ne), v1, setting_far L loc s rec hxy]
  funext z
  by_cases hzx : z = x
  · rw [hzx, write_other L s _ ne, at_x]
  · by_cases hzy : z = y
    · rw [hzy, write_other L s (L.write s rec y) (Ne.symm ne), at_y]
    · rw [write_other L s _ hzy, write_other L s _ hzx, write_other L s _ hzx, write_other L s _ hzy]

/-! ### The two ends of one pair: the swap is the other coin -/

/-- Two starts that agree on when the pair's values match, one coin turned over exactly when they do match, write the same record in
opposite orders. Shape: one record, read from its left end or from its right end. -/
theorem swap_one_pair {before : E → E → Prop} (loc : L.Local before) (s t : σ) (rec : Rec E S) {x y : E}
    (hxy : ¬ before x y) (hyx : ¬ before y x) (hy : y = L.partner x) (nx : rec x = none) (ny : rec y = none)
    (same : L.agree t = L.agree s)
    (coin : L.coin t (L.pair x) = (L.coin s (L.pair x) ^^ L.agrees s y (L.setting rec y) (L.setting rec x))) :
    L.write s (L.write s rec x) y = L.write t (L.write t rec y) x := by
  have ne : x ≠ y := fun e => partner_ne L x (hy.symm.trans e.symm)
  have px : L.partner x = y := hy.symm
  have py : L.partner y = x := by rw [hy, L.partner_partner]
  have pp : L.pair y = L.pair x := by rw [hy, L.pair_partner]
  have sy : L.side y = !L.side x := by rw [hy, L.side_partner]
  have fx : L.write s rec x x = some (L.coin s (L.pair x) ^^ L.side x, L.setting rec x) := by
    rw [write_at, nx]; unfold Pairs.value; rw [px, ny]; rfl
  have fy : L.write t rec y y = some (L.coin t (L.pair x) ^^ L.side y, L.setting rec y) := by
    rw [write_at, ny]; unfold Pairs.value; rw [py, nx, pp]; rfl
  have both : L.agrees t x (L.setting rec x) (L.setting rec y) = L.agrees s y (L.setting rec y) (L.setting rec x) := by
    unfold Pairs.agrees; rw [same, pp, sy]; cases L.side x <;> rfl
  have gy : L.write s (L.write s rec x) y y =
      some ((L.coin s (L.pair x) ^^ L.side x) ^^ !L.agrees s y (L.setting rec y) (L.setting rec x), L.setting rec y) := by
    rw [write_at, write_other L s rec (Ne.symm ne), ny, setting_far L loc s rec hxy]
    unfold Pairs.value; rw [py, fx, setting_far L loc s rec hxy]; rfl
  have gx : L.write t (L.write t rec y) x x =
      some ((L.coin t (L.pair x) ^^ L.side y) ^^ !L.agrees t x (L.setting rec x) (L.setting rec y), L.setting rec x) := by
    rw [write_at, write_other L t rec ne, nx, setting_far L loc t rec hyx]
    unfold Pairs.value; rw [px, fy, setting_far L loc t rec hyx]; rfl
  funext z
  by_cases hzx : z = x
  · rw [hzx, write_other L s _ ne, fx, gx, both, coin, sy]
    generalize L.agrees s y (L.setting rec y) (L.setting rec x) = m
    cases L.coin s (L.pair x) <;> cases L.side x <;> cases m <;> rfl
  · by_cases hzy : z = y
    · rw [hzy, gy, write_other L t _ (Ne.symm ne), fy, coin, sy]
      generalize L.agrees s y (L.setting rec y) (L.setting rec x) = m
      cases L.coin s (L.pair x) <;> cases L.side x <;> cases m <;> rfl
    · rw [write_other L s _ hzy, write_other L s _ hzx, write_other L t _ hzx, write_other L t _ hzy]

/-- Turning over pair p's coin doesn't show at an event of another pair, or at one whose partner is written. -/
theorem write_flip (p : P) (s : σ) (rec : Rec E S) (e : E) (h : L.pair e ≠ p ∨ ∃ w, rec (L.partner e) = some w) :
    L.write (L.flip p s) rec e = L.write s rec e := by
  have v : L.value (L.flip p s) rec e = L.value s rec e := by
    unfold Pairs.value
    cases q : rec (L.partner e) with
    | none =>
      rcases h with h | ⟨w, h⟩
      · simp only [L.coin_flip, if_neg h]
      · rw [q] at h; exact absurd h (by intro c; cases c)
    | some w => unfold Pairs.agrees; simp only [L.agree_flip]
  unfold Pairs.write; rw [v]

/-- What is written stays written. -/
theorem written_stays (s : σ) {e : E} {w : Bool × S} : ∀ (l : List E) (rec : Rec E S), rec e = some w →
    (l.foldl (L.write s) rec) e = some w
  | [], _, h => h
  | x :: t, rec, h => written_stays s t (L.write s rec x) <| by
    by_cases hx : e = x
    · rw [← hx, write_at, h]; rfl
    · rw [write_other L s rec hx, h]

/-- Before either end of the pair is written, its coin hasn't shown. -/
theorem run_flip_before (s : σ) (x : E) : ∀ (l : List E) (rec : Rec E S),
    (l.foldl (L.write s) rec) x = none → (l.foldl (L.write s) rec) (L.partner x) = none →
    l.foldl (L.write (L.flip (L.pair x) s)) rec = l.foldl (L.write s) rec
  | [], _, _, _ => rfl
  | e :: t, rec, hx, hy => by
    have ne : L.pair e ≠ L.pair x := by
      intro h
      have made : ∃ w, L.write s rec e e = some w := by
        rw [write_at]; cases rec e <;> exact ⟨_, rfl⟩
      obtain ⟨w, hw⟩ := made
      have stay := written_stays L s t (L.write s rec e) hw
      rcases L.only_two x e h.symm with r | r
      · subst r; have c := stay.symm.trans hx; cases c
      · subst r; have c := stay.symm.trans hy; cases c
    show t.foldl _ (L.write (L.flip (L.pair x) s) rec e) = t.foldl _ (L.write s rec e)
    rw [write_flip L _ s rec e (.inl ne)]
    exact run_flip_before s x t (L.write s rec e) hx hy

/-- Once both ends are written, the coin plays no further part. -/
theorem run_flip_after (s : σ) (x : E) : ∀ (l : List E) (rec : Rec E S) (w w' : Bool × S),
    rec x = some w → rec (L.partner x) = some w' →
    l.foldl (L.write (L.flip (L.pair x) s)) rec = l.foldl (L.write s) rec
  | [], _, _, _, _, _ => rfl
  | e :: t, rec, w, w', hx, hy => by
    have h : L.pair e ≠ L.pair x ∨ ∃ v, rec (L.partner e) = some v := by
      by_cases h : L.pair e = L.pair x
      · rcases L.only_two x e h.symm with r | r
        · exact .inr ⟨w', by rw [r]; exact hy⟩
        · exact .inr ⟨w, by rw [r, L.partner_partner]; exact hx⟩
      · exact .inl h
    show t.foldl _ (L.write (L.flip (L.pair x) s) rec e) = t.foldl _ (L.write s rec e)
    rw [write_flip L _ s rec e h]
    exact run_flip_after s x t (L.write s rec e) w w' (written_stays L s [e] rec hx) (written_stays L s [e] rec hy)

/-- An event in the write order gets written. -/
theorem written_of_mem (s : σ) {e : E} : ∀ (l : List E) (rec : Rec E S), e ∈ l → ∃ w, (l.foldl (L.write s) rec) e = some w
  | [], _, h => absurd h (List.not_mem_nil)
  | x :: t, rec, h => by
    by_cases ht : e ∈ t
    · exact written_of_mem s t (L.write s rec x) ht
    · have hx : e = x := (List.mem_cons.1 h).resolve_right ht
      have made : ∃ w, L.write s rec x e = some w := by
        rw [hx, write_at]; cases rec x <;> exact ⟨_, rfl⟩
      obtain ⟨w, hw⟩ := made
      exact ⟨w, written_stays L s t _ hw⟩

/-- An event not in the write order isn't written. -/
theorem unwritten_of_not_mem (s : σ) {e : E} : ∀ (l : List E) (rec : Rec E S), ¬ e ∈ l → (l.foldl (L.write s) rec) e = rec e
  | [], _, _ => rfl
  | x :: t, rec, h => by
    have h1 := unwritten_of_not_mem s t (L.write s rec x) fun ht => h (List.mem_cons_of_mem _ ht)
    exact h1.trans (write_other L s rec fun e => h (e ▸ List.mem_cons_self ..))

/-! ### Counting over the starts -/

/-- If each start and its turned-over partner answer yes as often under A as under B, the counts over the starts are equal. -/
theorem count_by_partners (turn : σ → σ) (A B : σ → Bool) (starts : List σ) (even : (starts.map turn).Perm starts)
    (h : ∀ s, (A s = B s ∧ A (turn s) = B (turn s)) ∨ (A s = B (turn s) ∧ A (turn s) = B s)) :
    starts.countP A = starts.countP B := by
  have both : ∀ l : List σ, l.countP A + l.countP (A ∘ turn) = l.countP B + l.countP (B ∘ turn) := by
    intro l
    induction l with
    | nil => rfl
    | cons s t ih =>
      have one : (if A s = true then 1 else 0) + (if (A ∘ turn) s = true then 1 else 0) =
          (if B s = true then 1 else 0) + (if (B ∘ turn) s = true then 1 else 0) := by
        show (if A s = true then 1 else 0) + (if A (turn s) = true then 1 else 0) =
          (if B s = true then 1 else 0) + (if B (turn s) = true then 1 else 0)
        rcases h s with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, Nat.add_comm]
      rw [List.countP_cons, List.countP_cons, List.countP_cons, List.countP_cons, Nat.add_add_add_comm, ih, one, ← Nat.add_add_add_comm]
  have turned : ∀ F : σ → Bool, starts.countP (F ∘ turn) = starts.countP F := fun F => by
    rw [← List.countP_map]; exact even.countP_eq F
  have e := both starts
  rw [turned, turned, ← Nat.two_mul, ← Nat.two_mul] at e
  exact Nat.eq_of_mul_eq_mul_left (by decide) e

/-- **The write order of a log of pairs never shows.**
Plain words: swap two far-apart neighbours in the write order. If they belong to different pairs, nothing changes. If they are the two ends of one pair, the runs change
places in twos: each run becomes the one with the pair's coin turned over, or stays. So every count stays as it was. Wires are allowed: a setting may depend on anything that
happened before.
Formal: if settings are local and each `flip p` sends the starts to themselves up to order, then `SwapChangesNothing before (L.table starts)`. -/
theorem order_never_shows {before : E → E → Prop} (loc : L.Local before) (starts : List σ)
    (even : ∀ p, (starts.map (L.flip p)).Perm starts) : SwapChangesNothing before (L.table starts) := by
  intro l x y r hxy hyx
  funext ask
  unfold Pairs.table
  have split : ∀ s a b, L.run s (l ++ a :: b :: r) = r.foldl (L.write s) (L.write s (L.write s (L.run s l) a) b) := by
    intro s a b; unfold Pairs.run; rw [List.foldl_append]; rfl
  by_cases hp : L.pair x = L.pair y
  · rcases L.only_two x y hp with h | h
    · rw [h]
    · refine count_by_partners (L.flip (L.pair x)) _ _ starts (even _) fun s => ?_
      simp only [split]
      by_cases hx : x ∈ l
      · have same : ∀ t, L.write t (L.write t (L.run t l) x) y = L.write t (L.write t (L.run t l) y) x := by
          intro t
          obtain ⟨w, hw⟩ := written_of_mem L t l (fun _ => none) hx
          rw [write_written L t (L.run t l) x w hw, write_written L t (L.write t (L.run t l) y) x w (written_stays L t [y] _ hw)]
        exact .inl ⟨by rw [same], by rw [same]⟩
      · by_cases hy : y ∈ l
        · have same : ∀ t, L.write t (L.write t (L.run t l) x) y = L.write t (L.write t (L.run t l) y) x := by
            intro t
            obtain ⟨w, hw⟩ := written_of_mem L t l (fun _ => none) hy
            rw [write_written L t (L.run t l) y w hw, write_written L t (L.write t (L.run t l) x) y w (written_stays L t [x] _ hw)]
          exact .inl ⟨by rw [same], by rw [same]⟩
        · have nx : L.run s l x = none := unwritten_of_not_mem L s l _ hx
          have ny : L.run s l y = none := unwritten_of_not_mem L s l _ hy
          have before_same : L.run (L.flip (L.pair x) s) l = L.run s l :=
            run_flip_before L s x l _ nx (by rw [← h]; exact ny)
          rw [before_same]
          generalize L.run s l = rec at nx ny
          have ag : L.agree (L.flip (L.pair x) s) = L.agree s := L.agree_flip _ _
          have ags : L.agrees (L.flip (L.pair x) s) y (L.setting rec y) (L.setting rec x) =
              L.agrees s y (L.setting rec y) (L.setting rec x) := by unfold Pairs.agrees; rw [ag]
          have cf : L.coin (L.flip (L.pair x) s) (L.pair x) = !L.coin s (L.pair x) := by rw [L.coin_flip, if_pos rfl]
          cases m : L.agrees s y (L.setting rec y) (L.setting rec x) with
          | false =>
            refine .inl ⟨?_, ?_⟩
            · rw [swap_one_pair L loc s s rec hxy hyx h nx ny rfl (by rw [m, Bool.xor_false])]
            · rw [swap_one_pair L loc _ (L.flip (L.pair x) s) rec hxy hyx h nx ny rfl (by rw [ags, m, Bool.xor_false])]
          | true =>
            have after : ∀ t, r.foldl (L.write (L.flip (L.pair x) s)) (L.write t (L.write t rec y) x) =
                r.foldl (L.write s) (L.write t (L.write t rec y) x) := by
              intro t
              have wy : ∃ w, L.write t rec y y = some w := by rw [write_at, ny]; exact ⟨_, rfl⟩
              have wx : ∃ w, L.write t (L.write t rec y) x x = some w := by
                rw [write_at]; cases L.write t rec y x <;> exact ⟨_, rfl⟩
              obtain ⟨w, hw⟩ := wx
              obtain ⟨w', hw'⟩ := wy
              exact run_flip_after L s x r _ w w' hw (by rw [← h]; exact written_stays L t [x] _ hw')
            refine .inr ⟨?_, ?_⟩
            · rw [swap_one_pair L loc s (L.flip (L.pair x) s) rec hxy hyx h nx ny ag (by rw [m, cf, Bool.xor_true]), after]
            · rw [swap_one_pair L loc (L.flip (L.pair x) s) s rec hxy hyx h nx ny ag.symm
                (by rw [ags, m, cf, Bool.xor_true, Bool.not_not]), after]
  · refine congrArg (fun f => starts.countP f) (funext fun s => ?_)
    rw [split, split, swap_different_pairs L loc s _ hxy hyx hp]

/-- **Off the strands the write order changes nothing at all.**
Plain words: swap two far-apart neighbours that aren't the two ends of one pair. Every value and every setting in the run stays as it was.
Formal: if pair x ≠ pair y, the record of run s is the same for l ++ x y r and l ++ y x r. -/
theorem off_strand_swap_changes_no_value {before : E → E → Prop} (loc : L.Local before) (s : σ) (l r : List E) {x y : E}
    (hxy : ¬ before x y) (hyx : ¬ before y x) (hp : L.pair x ≠ L.pair y) :
    L.run s (l ++ x :: y :: r) = L.run s (l ++ y :: x :: r) := by
  unfold Pairs.run
  rw [List.foldl_append, List.foldl_append]
  show r.foldl _ (L.write s (L.write s _ x) y) = r.foldl _ (L.write s (L.write s _ y) x)
  rw [swap_different_pairs L loc s _ hxy hyx hp]

/-- Happened before, with one direction added on each strand: the end marked `leads` comes before its partner. -/
def WithStrands (before : E → E → Prop) (leads : E → Bool) (x y : E) : Prop :=
  before x y ∨ (y = L.partner x ∧ leads x = true)

/-- **The hidden order is one direction for each strand.**
Plain words: two write orders that respect "happened before" and send every strand the same way write the same values in the same run. So
the order of far-apart events with no strand between them is bookkeeping. Shape: a network of light-cone links and strand arrows, and any way of
laying it out in a line.
Formal: if `leads` marks exactly one end of each pair, and l and l' are legal for `WithStrands before leads` with the same events, then run s l = run s l'. -/
theorem same_directions_same_values {before : E → E → Prop} (loc : L.Local before) (leads : E → Bool)
    (one_end : ∀ e, leads (L.partner e) = !leads e) (s : σ) {l l' : List E}
    (h : Legal (WithStrands L before leads) l) (h' : Legal (WithStrands L before leads) l') (p : l.Perm l') :
    L.run s l = L.run s l' := by
  have free : SwapChangesNothing (WithStrands L before leads) (L.run s) := by
    intro a x y r hxy hyx
    by_cases hp : L.pair x = L.pair y
    · rcases L.only_two x y hp with e | e
      · rw [e]
      · cases m : leads x with
        | true => exact absurd (.inr ⟨e, m⟩) hxy
        | false =>
          have m' : leads y = true := by rw [e, one_end, m]; rfl
          exact absurd (.inr ⟨by rw [e, L.partner_partner], m'⟩) hyx
    · exact off_strand_swap_changes_no_value L loc s a r (fun b => hxy (.inl b)) (fun b => hyx (.inl b)) hp
  exact legal_orders_agree free l l' [] h h' p

/-- **Every legal write order of a log of pairs gives the same table,** for any number of pairs, wires included.
By 3.3.3.4.1's `legal_orders_agree`, with its hypothesis now proved. -/
theorem every_legal_order_same_table {before : E → E → Prop} (loc : L.Local before) (starts : List σ)
    (even : ∀ p, (starts.map (L.flip p)).Perm starts) {l l' : List E} (h : Legal before l) (h' : Legal before l') (p : l.Perm l') :
    L.table starts l = L.table starts l' :=
  legal_orders_agree (order_never_shows L loc starts even) l l' [] h h' p

end PairsInASquare
