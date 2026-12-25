/-
# What layer aggregates forget when steps can be undone (9.2.5.9.1.6)

  Page: topics/9__reviews/9_2_5__proof-moves/9_2_5_9__core/9_2_5_9_1__area/9_2_5_9_1_6__undone-steps/

  A chain may now hold undone steps next to steps taken. Three things change nothing in its layer aggregates: a step of nothing, a
  step met by its own undo, and the *trade*: when the tips of three steps a, b, c lie on one straight line, "a, undo b, c"
  is "c, undo b, a". This file proves that nothing else is forgotten
  (`yield_equal_layer_aggregates_with_undos_iff_common_unwinding`), and that a chain whose layer aggregates are rest comes undone by those three
  alone (`unwinds_to_nothing_of_reading_unit`): no new step is ever brought in, only steps of nothing.

  How the proof goes: it lowers the walk one height at a time. Walk the chain from its last step and call a point new when it
  is not a combination of the points before it. The points span a finite space closed under taking the first letter off a word,
  and the last new point gives every point a height over the rest, the *floor*. Taking a letter off multiplies heights by one
  fixed step w. So an edge between heights f and h, with step a taken and b undone, has h·(b − w) = f·(a − w). Read off:
  the walk leaves the floor by undoing w, comes back by taking w, and off the floor w lies on the line through a and b. So
  "undo w" can be traded past every edge until it meets "take w", and the two cancel. Every point is then on the floor.

  The steps are in any field where equality can be decided, with finitely many directions. No choice, no real numbers.

  Known mathematics: products of 1 + v and their inverses in the free algebra's field of fractions; finite spaces closed
  under taking letters off are the state spaces of rational series and minimal realisations. The presentation by trades was
  not found stated in print in a short search; see the page.
-/

import FusedAlgebra.Foundations.Lean_9_2_5_9_1_4__WhatTheLayersPinDown

namespace Moves.Layers

open CircleOp CircleOp.E Lean.Grind LayerAggregates

set_option linter.unusedSectionVars false

/-! ## 1. Chains with undone steps, and the three things that change nothing -/

section Chains
variable {R ι : Type} [CommRing R]

/-- **Collinear**: the tips of three steps lie on one straight line.
    Plain words: from the tip of b, the tips of a and c are seen along the same line.
    Formal: (aᵢ − bᵢ)(cⱼ − bⱼ) = (aⱼ − bⱼ)(cᵢ − bᵢ) for all directions i, j. Standard terms: collinear points. -/
def Collinear (a b c : ι → R) : Prop := ∀ i j, (a i - b i) * (c j - b j) = (a j - b j) * (c i - b i)

/-- **SignedStep**: a step with a mark: `false`, taken; `true`, undone. -/
abbrev SignedStep (R ι : Type) := Bool × (ι → R)

/-- **UnwindsTo**: one chain becomes the other by leaving out or putting in steps of nothing, cancelling a step against its own
    undo, and trading the outer two of three steps on one line.
    Plain words: the chain never gains a step that goes anywhere; it only shuffles and loses steps.
    Formal: the smallest reflexive and transitive relation with these rules, kept by adding a step in front.
    Standard terms: a rewriting system (computer science); for the group it presents, see the page. -/
inductive UnwindsTo : List (SignedStep R ι) → List (SignedStep R ι) → Prop
  | refl (l) : UnwindsTo l l
  | trans {l l' l''} : UnwindsTo l l' → UnwindsTo l' l'' → UnwindsTo l l''
  | cons (s : SignedStep R ι) {l l'} : UnwindsTo l l' → UnwindsTo (s :: l) (s :: l')
  | leave_out (s : Bool) (l) : UnwindsTo ((s, fun _ => 0) :: l) l
  | put_in (s : Bool) (l) : UnwindsTo l ((s, fun _ => 0) :: l)
  | cancel (s : Bool) (v : ι → R) (l) : UnwindsTo ((s, v) :: (!s, v) :: l) l
  | trade (s : Bool) (a b c : ι → R) (l) : Collinear a b c → UnwindsTo ((s, a) :: (!s, b) :: (s, c) :: l) ((s, c) :: (!s, b) :: (s, a) :: l)

theorem UnwindsTo.append_left (m : List (SignedStep R ι)) {l l' : List (SignedStep R ι)} (h : UnwindsTo l l') : UnwindsTo (m ++ l) (m ++ l') := by
  induction m with
  | nil => exact h
  | cons s m ih => exact .cons s ih

/-- **No new step**: every step of the shorter chain was already there, with its mark, or is a step of nothing. So a chain of whole-number
    steps only ever passes through chains of whole-number steps. -/
theorem UnwindsTo.no_new_step {l l' : List (SignedStep R ι)} (h : UnwindsTo l l') : ∀ s ∈ l', s ∈ l ∨ s.2 = fun _ => 0 := by
  induction h with
  | refl => exact fun _ h => .inl h
  | trans _ _ h1 h2 => exact fun s hs => (h2 s hs).elim (h1 s) .inr
  | cons t _ ih => exact fun s hs => (List.mem_cons.mp hs).elim (fun e => .inl (e ▸ List.mem_cons_self)) fun hs => (ih s hs).imp_left (List.mem_cons_of_mem _)
  | leave_out => exact fun _ hs => .inl (List.mem_cons_of_mem _ hs)
  | put_in => exact fun s hs => (List.mem_cons.mp hs).elim (fun e => .inr (by rw [e])) .inl
  | cancel => exact fun _ hs => .inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs))
  | trade => exact fun s hs => .inl (by simp only [List.mem_cons] at hs ⊢; rcases hs with h | h | h | h <;> simp only [h, true_or, or_true])

/-- Every step made c times as long, marks kept: unwinding goes through. -/
theorem UnwindsTo.map_scale (c : R) {l l' : List (SignedStep R ι)} (h : UnwindsTo l l') :
    UnwindsTo (l.map fun s => (s.1, fun i => c * s.2 i)) (l'.map fun s => (s.1, fun i => c * s.2 i)) := by
  have z : (fun _ : ι => c * (0 : R)) = fun _ => 0 := funext fun _ => by constructive_ring
  induction h with
  | refl => exact .refl _
  | trans _ _ h1 h2 => exact .trans h1 h2
  | cons _ _ ih => exact .cons _ ih
  | leave_out s l => rw [List.map_cons, z]; exact .leave_out s _
  | put_in s l => rw [List.map_cons, z]; exact .put_in s _
  | cancel s v l => exact .cancel s _ _
  | trade s a b d l h =>
    refine .trade s _ _ _ _ fun i j => ?_
    show (c * a i - c * b i) * (c * d j - c * b j) = (c * a j - c * b j) * (c * d i - c * b i)
    calc _ = c * c * ((a i - b i) * (d j - b j)) := by constructive_ring
      _ = _ := by rw [h]; constructive_ring

/-- Turn every mark and run the chain backwards: the undo of a chain. -/
def undoneChain (l : List (SignedStep R ι)) : List (SignedStep R ι) := (l.map fun s => (!s.1, s.2)).reverse

theorem undoneChain_cons (s : SignedStep R ι) (l : List (SignedStep R ι)) : undoneChain (s :: l) = undoneChain l ++ [(!s.1, s.2)] := by
  unfold undoneChain; rw [List.map_cons, List.reverse_cons]

/-- A chain after its own undo unwinds to nothing. -/
theorem undoneChain_append_unwinds : ∀ (l m : List (SignedStep R ι)), UnwindsTo (undoneChain l ++ (l ++ m)) m
  | [], m => .refl m
  | (s, v) :: l, m => by
    rw [undoneChain_cons, List.append_assoc]
    refine .trans (.append_left _ ?_) (undoneChain_append_unwinds l m)
    have c := UnwindsTo.cancel (!s) v (l ++ m)
    rw [Bool.not_not] at c; exact c

/-! ## 2. Reading a chain, one step in front at a time -/

/-- Take a step in front: (1 + v)·p, letters kept in order. -/
def takeInFront (v : ι → R) (p : List ι → R) : List ι → R
  | [] => p []
  | i :: w => p (i :: w) + v i * p w

/-- Undo a step in front: (1 + v)⁻¹·p. -/
def undoInFront (v : ι → R) (p : List ι → R) : List ι → R
  | [] => p []
  | i :: w => p (i :: w) - v i * undoInFront v p w

/-- The reading of the empty chain: 1 at the empty word and 0 elsewhere. -/
def unitReading : List ι → R
  | [] => 1
  | _ :: _ => 0

/-- **reading**: the layer aggregates of a chain with undone steps on dial 1, with its leading 1.
    Formal: the product of the 1 + v and (1 + v)⁻¹ in series of words. For steps taken only, the iterated sums. -/
def reading : List (SignedStep R ι) → List ι → R
  | [] => unitReading
  | (false, v) :: l => takeInFront v (reading l)
  | (true, v) :: l => undoInFront v (reading l)

theorem take_undo (v : ι → R) (p : List ι → R) : takeInFront v (undoInFront v p) = p := by
  funext w
  match w with
  | [] => rfl
  | i :: w => show p (i :: w) - v i * undoInFront v p w + v i * undoInFront v p w = _; constructive_ring

/-- Taking one step in front loses nothing. -/
theorem takeInFront_injective {v : ι → R} {p q : List ι → R} (h : takeInFront v p = takeInFront v q) : p = q := by
  funext w
  induction w with
  | nil => exact congrFun h []
  | cons i w ih =>
    have e : p (i :: w) + v i * p w = q (i :: w) + v i * q w := congrFun h (i :: w)
    calc p (i :: w) = p (i :: w) + v i * p w - v i * p w := by constructive_ring
      _ = q (i :: w) := by rw [e, ih]; constructive_ring

theorem undo_take (v : ι → R) (p : List ι → R) : undoInFront v (takeInFront v p) = p :=
  takeInFront_injective (take_undo v _)

/-- A step of nothing changes nothing, taken or undone. -/
theorem takeInFront_zero (p : List ι → R) : takeInFront (fun _ => 0) p = p := by
  funext w
  match w with
  | [] => rfl
  | i :: w => show p (i :: w) + 0 * p w = _; constructive_ring

theorem undoInFront_zero (p : List ι → R) : undoInFront (fun _ => 0) p = p :=
  takeInFront_injective (v := fun _ => 0) (by rw [take_undo, takeInFront_zero])

/-- What "a − b taken after undoing b" leaves is the same either way round, along one line. -/
theorem trade_corner {a b c : ι → R} (h : Collinear a b c) (p : List ι → R) : ∀ (w : List ι) (i : ι),
    (a i - b i) * (undoInFront b (takeInFront c p) w - p w) = (c i - b i) * (undoInFront b (takeInFront a p) w - p w)
  | [], i => by show (a i - b i) * (p [] - p []) = (c i - b i) * (p [] - p []); constructive_ring
  | j :: w, i => by
    have ih := trade_corner h p w i
    show (a i - b i) * (p (j :: w) + c j * p w - b j * undoInFront b (takeInFront c p) w - p (j :: w))
      = (c i - b i) * (p (j :: w) + a j * p w - b j * undoInFront b (takeInFront a p) w - p (j :: w))
    calc _ = (a i - b i) * (c j - b j) * p w - b j * ((a i - b i) * (undoInFront b (takeInFront c p) w - p w)) := by constructive_ring
      _ = (a j - b j) * (c i - b i) * p w - b j * ((c i - b i) * (undoInFront b (takeInFront a p) w - p w)) := by rw [h i j, ih]
      _ = _ := by constructive_ring

/-- **The trade changes nothing**: a, undo b, c reads as c, undo b, a, when their tips lie on one line.
    Formal: X·Y⁻¹·Z = Y + (s + t)·d + s·t·d·Y⁻¹·d for X = Y + s·d and Z = Y + t·d, the same either way round. -/
theorem take_undo_take_comm {a b c : ι → R} (h : Collinear a b c) (p : List ι → R) :
    takeInFront a (undoInFront b (takeInFront c p)) = takeInFront c (undoInFront b (takeInFront a p)) := by
  funext w
  match w with
  | [] => rfl
  | i :: w =>
    have t := trade_corner h p w i
    show p (i :: w) + c i * p w - b i * undoInFront b (takeInFront c p) w + a i * undoInFront b (takeInFront c p) w
      = p (i :: w) + a i * p w - b i * undoInFront b (takeInFront a p) w + c i * undoInFront b (takeInFront a p) w
    calc _ = p (i :: w) + (a i + c i - b i) * p w + (a i - b i) * (undoInFront b (takeInFront c p) w - p w) := by constructive_ring
      _ = p (i :: w) + (a i + c i - b i) * p w + (c i - b i) * (undoInFront b (takeInFront a p) w - p w) := by rw [t]
      _ = _ := by constructive_ring

/-- The same with the marks turned. -/
theorem undo_take_undo_comm {a b c : ι → R} (h : Collinear a b c) (p : List ι → R) :
    undoInFront a (takeInFront b (undoInFront c p)) = undoInFront c (takeInFront b (undoInFront a p)) := by
  have e := take_undo_take_comm h (undoInFront c (takeInFront b (undoInFront a p)))
  rw [take_undo, undo_take, take_undo] at e
  have e' := congrArg (undoInFront c) e
  rw [undo_take] at e'
  have e'' := congrArg (fun q => undoInFront a (takeInFront b q)) e'
  rw [take_undo, undo_take] at e''; exact e''

/-- **Unwinding changes no reading.** -/
theorem UnwindsTo.reading_eq {l l' : List (SignedStep R ι)} (h : UnwindsTo l l') : reading l = reading l' := by
  induction h with
  | refl => rfl
  | trans _ _ h1 h2 => exact h1.trans h2
  | cons s _ ih => obtain ⟨s, v⟩ := s; cases s <;> (simp only [reading]; rw [ih])
  | leave_out s l => cases s <;> simp only [reading, takeInFront_zero, undoInFront_zero]
  | put_in s l => cases s <;> simp only [reading, takeInFront_zero, undoInFront_zero]
  | cancel s v l => cases s <;> simp only [reading, Bool.not_true, Bool.not_false, take_undo, undo_take]
  | trade s a b c l h =>
    cases s
    · exact take_undo_take_comm h _
    · exact undo_take_undo_comm h _

/-- **Edge a b p q**: from the reading p, take a and undo b to reach q: (1 + b)·q = (1 + a)·p. -/
def Edge (a b : ι → R) (p q : List ι → R) : Prop := takeInFront b q = takeInFront a p

theorem Edge.of_cons {a b : ι → R} {p q : List ι → R} (h0 : q [] = p []) (h : ∀ i w, q (i :: w) + b i * q w = p (i :: w) + a i * p w) : Edge a b p q :=
  funext fun w => match w with | [] => h0 | i :: w => h i w

theorem Edge.at_cons {a b : ι → R} {p q : List ι → R} (h : Edge a b p q) (i : ι) (w : List ι) : q (i :: w) + b i * q w = p (i :: w) + a i * p w :=
  congrFun h (i :: w)

/-- Undo b, take a, edge after edge: the chain that a list of edges stands for. -/
def chainOfEdges : List ((ι → R) × (ι → R)) → List (SignedStep R ι)
  | [] => []
  | (a, b) :: es => (true, b) :: (false, a) :: chainOfEdges es

theorem Edge.reading_eq {a b : ι → R} {es : List ((ι → R) × (ι → R))} {q : List ι → R} (h : Edge a b (reading (chainOfEdges es)) q) :
    q = reading (chainOfEdges ((a, b) :: es)) := by
  show q = undoInFront b (takeInFront a (reading (chainOfEdges es)))
  rw [← h, undo_take]

/-- A chain as edges: a step taken undoes nothing, a step undone takes nothing. -/
def edgesOfChain : List (SignedStep R ι) → List ((ι → R) × (ι → R))
  | [] => []
  | (false, v) :: l => (v, fun _ => 0) :: edgesOfChain l
  | (true, v) :: l => (fun _ => 0, v) :: edgesOfChain l

theorem unwinds_to_edges : ∀ l : List (SignedStep R ι), UnwindsTo l (chainOfEdges (edgesOfChain l))
  | [] => .refl _
  | (false, _) :: l => .trans (.cons _ (unwinds_to_edges l)) (.put_in true _)
  | (true, _) :: l => .cons _ (.trans (unwinds_to_edges l) (.put_in false _))

end Chains

/-! ## 3. Heights: a finite space of readings, built one height at a time -/

section Heights
variable {R ι : Type} [CommRing R]

/-- **Coords n**: n + 1 numbers, the topmost last. -/
def Coords (R : Type) : Nat → Type
  | 0 => R
  | n + 1 => Coords R n × R

/-- The j-th number from the top. -/
def coord : (n : Nat) → Coords R n → Nat → R
  | 0, c, _ => c
  | _ + 1, c, 0 => c.2
  | n + 1, c, j + 1 => coord n c.1 j

/-- r·x + y. -/
def scaleAdd (r : R) : (n : Nat) → Coords R n → Coords R n → Coords R n
  | 0, (x : R), (y : R) => (r * x + y : R)
  | n + 1, x, y => (scaleAdd r n x.1 y.1, r * x.2 + y.2)

/-- All zeros. -/
def zeros : (n : Nat) → Coords R n
  | 0 => (0 : R)
  | n + 1 => (zeros n, 0)

theorem coord_scaleAdd (r : R) : ∀ (n : Nat) (x y : Coords R n) (j : Nat), coord n (scaleAdd r n x y) j = r * coord n x j + coord n y j
  | 0, _, _, _ => rfl
  | _ + 1, _, _, 0 => rfl
  | n + 1, x, y, j + 1 => coord_scaleAdd r n x.1 y.1 j

theorem coord_zeros : ∀ (n j : Nat), coord n (zeros n : Coords R n) j = 0
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, j + 1 => coord_zeros n j

theorem coords_ext : ∀ (n : Nat) {x y : Coords R n}, (∀ j, j ≤ n → coord n x j = coord n y j) → x = y
  | 0, _, _, h => h 0 (Nat.le_refl _)
  | n + 1, _, _, h => Prod.ext (coords_ext n fun j hj => h (j + 1) (Nat.succ_le_succ hj)) (h 0 (Nat.zero_le _))

/-- **Heights**: how a space of readings was built up. The floor holds the empty chain; each height adds one new point e, whose first
    letter comes off as (g i) − (w i)·e, with g i among the points below. -/
inductive Heights (R ι : Type) : Nat → Type
  | floor : Heights R ι 0
  | up {n : Nat} (F : Heights R ι n) (g : ι → Coords R n) (w : ι → R) : Heights R ι (n + 1)

/-- Take a first letter i off, in coordinates. -/
def offFirst : {n : Nat} → Heights R ι n → ι → Coords R n → Coords R n
  | _, .floor, _, _ => (0 : R)
  | _, .up F g w, i, c => (scaleAdd c.2 _ (g i) (offFirst F i c.1), -(w i * c.2))

/-- The reading at the empty word, in coordinates: every new point has 1 there. -/
def total : (n : Nat) → Coords R n → R
  | 0, c => c
  | n + 1, c => total n c.1 + c.2

/-- `total` is an aggregate on dial 0, so every fact about aggregates reads on it. -/
theorem total_eq_aggregate : ∀ (n : Nat) (c : Coords R n), total n c = (CircleOp.chain 0 ((List.range (n + 1)).map (coord n c))).aggregate
  | 0, c => (CircleOp.circK_zero (0 : R) (show R from c)).symm
  | n + 1, c => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, CircleOp.aggregate_cons, CircleOp.circK_weight_zero]
    exact (congrArg (· + c.2) (total_eq_aggregate n c.1)).trans (Lean.Grind.Semiring.add_comm _ _)

/-- The reading with these coordinates. -/
def valueAt {n : Nat} (F : Heights R ι n) : Coords R n → List ι → R
  | c, [] => total n c
  | c, i :: w => valueAt F (offFirst F i c) w

theorem total_scaleAdd (r : R) : ∀ (n : Nat) (x y : Coords R n), total n (scaleAdd r n x y) = r * total n x + total n y
  | 0, _, _ => rfl
  | n + 1, x, y => by
    show total n (scaleAdd r n x.1 y.1) + (r * x.2 + y.2) = r * (total n x.1 + x.2) + (total n y.1 + y.2)
    rw [total_scaleAdd r n]; constructive_ring

theorem offFirst_scaleAdd (r : R) : ∀ {n : Nat} (F : Heights R ι n) (i : ι) (x y : Coords R n),
    offFirst F i (scaleAdd r n x y) = scaleAdd r n (offFirst F i x) (offFirst F i y)
  | _, .floor, _, _, _ => by show (0 : R) = r * 0 + 0; constructive_ring
  | n + 1, .up F g w, i, x, y => by
    refine Prod.ext (coords_ext n fun j _ => ?_) ?_
    · show coord n (scaleAdd (r * x.2 + y.2) n (g i) (offFirst F i (scaleAdd r n x.1 y.1))) j
        = coord n (scaleAdd r n (scaleAdd x.2 n (g i) (offFirst F i x.1)) (scaleAdd y.2 n (g i) (offFirst F i y.1))) j
      rw [offFirst_scaleAdd r F]; simp only [coord_scaleAdd]; constructive_ring
    · show -(w i * (r * x.2 + y.2)) = r * -(w i * x.2) + -(w i * y.2); constructive_ring

theorem valueAt_scaleAdd (r : R) {n : Nat} (F : Heights R ι n) : ∀ (w : List ι) (x y : Coords R n),
    valueAt F (scaleAdd r n x y) w = r * valueAt F x w + valueAt F y w
  | [], x, y => total_scaleAdd r n x y
  | i :: w, x, y => by
    show valueAt F (offFirst F i (scaleAdd r n x y)) w = _
    rw [offFirst_scaleAdd, valueAt_scaleAdd r F w]; rfl

theorem valueAt_zeros {n : Nat} (F : Heights R ι n) (w : List ι) : valueAt F (zeros n) w = 0 := by
  have e := valueAt_scaleAdd (-1) F w (zeros n) (zeros n)
  rw [show scaleAdd (-1) n (zeros n) (zeros n) = (zeros n : Coords R n) from
    coords_ext n fun j _ => by rw [coord_scaleAdd, coord_zeros]; constructive_ring] at e
  rw [e]; constructive_ring

/-- A point below keeps its reading when a height is added. -/
theorem valueAt_up {n : Nat} (F : Heights R ι n) (g : ι → Coords R n) (v : ι → R) : ∀ (w : List ι) (c : Coords R n),
    valueAt (F.up g v) (c, 0) w = valueAt F c w
  | [], c => by show total n c + 0 = total n c; constructive_ring
  | i :: w, c => by
    show valueAt (F.up g v) (scaleAdd 0 n (g i) (offFirst F i c), -(v i * 0)) w = valueAt F (offFirst F i c) w
    rw [show scaleAdd 0 n (g i) (offFirst F i c) = offFirst F i c from coords_ext n fun j _ => by rw [coord_scaleAdd]; constructive_ring,
      show -(v i * 0) = (0 : R) by constructive_ring]
    exact valueAt_up F g v w _

/-- The empty chain is in every such space. -/
theorem unit_has_coords : ∀ {n : Nat} (F : Heights R ι n), ∃ c, valueAt F c = unitReading
  | _, .floor => ⟨(1 : R), funext fun w => match w with | [] => rfl | _ :: w => valueAt_zeros .floor w⟩
  | _, .up F g w => by
    obtain ⟨c, h⟩ := unit_has_coords F
    exact ⟨(c, 0), (funext fun u => valueAt_up F g w u c).trans h⟩

/-- **Faithful**: different coordinates read differently, so no height is there for nothing. Standard term: observable. -/
def Heights.Faithful {n : Nat} (F : Heights R ι n) : Prop := ∀ x y, valueAt F x = valueAt F y → x = y

theorem faithful_floor : (Heights.floor (R := R) (ι := ι)).Faithful := fun _ _ h => congrFun h []

theorem Heights.Faithful.below {n : Nat} {F : Heights R ι n} {g : ι → Coords R n} {w : ι → R} (h : (F.up g w).Faithful) : F.Faithful :=
  fun x y e => congrArg Prod.fst (h (x, 0) (y, 0) (by funext u; rw [valueAt_up, valueAt_up, e]))

/-- The points a chain of edges passes, latest edge first, with their coordinates. -/
def Passes {n : Nat} (F : Heights R ι n) : List ((ι → R) × (ι → R)) → Coords R n → Prop
  | [], c => valueAt F c = unitReading
  | (a, b) :: es, c => ∃ d, Passes F es d ∧ Edge a b (valueAt F d) (valueAt F c)

theorem Passes.reading_eq {n : Nat} {F : Heights R ι n} : ∀ {es : List ((ι → R) × (ι → R))} {c : Coords R n}, Passes F es c →
    valueAt F c = reading (chainOfEdges es)
  | [], _, h => h
  | (a, b) :: es, c, ⟨d, hd, e⟩ => by rw [Passes.reading_eq hd] at e; exact e.reading_eq

theorem Passes.total_eq {n : Nat} {F : Heights R ι n} : ∀ {es : List ((ι → R) × (ι → R))} {c : Coords R n}, Passes F es c → total n c = 1
  | [], _, h => congrFun h []
  | (_, _) :: _, _, ⟨_, hd, e⟩ => (congrFun e []).trans (Passes.total_eq hd)

/-- On the floor there is one point, the start. -/
theorem Passes.unit_of_floor {es : List ((ι → R) × (ι → R))} {c : Coords R 0} (h : Passes (Heights.floor (ι := ι)) es c) :
    valueAt .floor c = (unitReading : List ι → R) := by
  obtain ⟨o, ho⟩ := unit_has_coords (Heights.floor (R := R) (ι := ι))
  rw [show c = o from h.total_eq.trans (congrFun ho []).symm, ho]

theorem Passes.up {n : Nat} {F : Heights R ι n} (g : ι → Coords R n) (w : ι → R) : ∀ {es : List ((ι → R) × (ι → R))} {c : Coords R n},
    Passes F es c → Passes (F.up g w) es (c, 0)
  | [], c, h => (funext fun u => valueAt_up F g w u c).trans h
  | (a, b) :: es, c, ⟨d, hd, e⟩ => ⟨(d, 0), hd.up g w, by
      rw [show valueAt (F.up g w) (d, 0) = valueAt F d from funext fun u => valueAt_up F g w u d,
        show valueAt (F.up g w) (c, 0) = valueAt F c from funext fun u => valueAt_up F g w u c]; exact e⟩

/-- An edge, letter by letter, in coordinates. -/
theorem edge_of_coords {n : Nat} {F : Heights R ι n} {a b : ι → R} {d c : Coords R n} (h0 : total n c = total n d)
    (h : ∀ i, scaleAdd (b i) n c (offFirst F i c) = scaleAdd (a i) n d (offFirst F i d)) : Edge a b (valueAt F d) (valueAt F c) :=
  .of_cons h0 fun i w => by
    have e := congrArg (fun x => valueAt F x w) (h i)
    simp only [valueAt_scaleAdd] at e
    calc _ = b i * valueAt F c w + valueAt F (offFirst F i c) w := by show valueAt F (offFirst F i c) w + _ = _; constructive_ring
      _ = a i * valueAt F d w + valueAt F (offFirst F i d) w := e
      _ = _ := by show _ = valueAt F (offFirst F i d) w + _; constructive_ring

theorem Edge.coords {n : Nat} {F : Heights R ι n} (hF : F.Faithful) {a b : ι → R} {d c : Coords R n} (h : Edge a b (valueAt F d) (valueAt F c)) (i : ι) :
    scaleAdd (b i) n c (offFirst F i c) = scaleAdd (a i) n d (offFirst F i d) :=
  hF _ _ (funext fun w => by
    have e : valueAt F (offFirst F i c) w + b i * valueAt F c w = valueAt F (offFirst F i d) w + a i * valueAt F d w := h.at_cons i w
    rw [valueAt_scaleAdd, valueAt_scaleAdd]
    calc _ = valueAt F (offFirst F i c) w + b i * valueAt F c w := by constructive_ring
      _ = _ := by rw [e]; constructive_ring)

/-- **The height rule**: an edge that takes a and undoes b, from height f to height h, has h·(b − w) = f·(a − w). -/
theorem Edge.height_rule {n : Nat} {F : Heights R ι n} {g : ι → Coords R n} {w : ι → R} (hF : (F.up g w).Faithful) {a b : ι → R}
    {d c : Coords R (n + 1)} (e : Edge a b (valueAt (F.up g w) d) (valueAt (F.up g w) c)) (i : ι) : c.2 * (b i - w i) = d.2 * (a i - w i) := by
  have t : b i * c.2 + -(w i * c.2) = a i * d.2 + -(w i * d.2) := congrArg Prod.snd (e.coords hF i)
  calc _ = b i * c.2 + -(w i * c.2) := by constructive_ring
    _ = _ := by rw [t]; constructive_ring

end Heights

/-! ## 4. Whether a point is new can be decided -/

section Decide
variable {R κ : Type} [Field R] [DecidableEq R]

/-- One more unknown: if finitely many linear conditions can be decided in M, they can be decided in M × R. Solve one condition for
    the new unknown and put it into the others. Standard term: one step of elimination. -/
theorem solvable_or_not_step (ks : List κ) {M : Type} (comb : R → M → M → M) (z : M) (hz : ∀ f c, comb f z c = c)
    (ih : ∀ (L : M → κ → R), (∀ r x y k, L (comb r x y) k = r * L x k + L y k) → ∀ b : κ → R, (∃ c, ∀ k ∈ ks, L c k = b k) ∨ ¬ ∃ c, ∀ k ∈ ks, L c k = b k)
    (L : M × R → κ → R) (hL : ∀ r x y k, L (comb r x.1 y.1, r * x.2 + y.2) k = r * L x k + L y k) (b : κ → R) :
    (∃ c, ∀ k ∈ ks, L c k = b k) ∨ ¬ ∃ c, ∀ k ∈ ks, L c k = b k := by
  have split : ∀ c f k, L (c, f) k = f * L (z, 1) k + L (c, 0) k := fun c f k => by
    rw [← hL f (z, 1) (c, 0) k]; show L (c, f) k = L (comb f z c, f * 1 + 0) k
    rw [hz, show f * 1 + 0 = f by constructive_ring]
  have lin : ∀ r x y k, L (comb r x y, 0) k = r * L (x, 0) k + L (y, 0) k := fun r x y k => by
    rw [← hL r (x, 0) (y, 0) k]; show _ = L (comb r x y, r * 0 + 0) k; rw [show r * 0 + 0 = (0 : R) by constructive_ring]
  rcases all_or_exists (p := fun k => L (z, 1) k = 0) ks with h | ⟨k₀, hk, h⟩
  · rcases ih (fun c => L (c, 0)) lin b with ⟨c, hc⟩ | no
    · exact .inl ⟨(c, 0), hc⟩
    · exact .inr fun ⟨c, hc⟩ => no ⟨c.1, fun k hk => by
        have e := hc k hk
        rw [show c = (c.1, c.2) from rfl, split, h k hk] at e
        rw [← e]; constructive_ring⟩
  · have hu : (L (z, 1) k₀)⁻¹ * L (z, 1) k₀ = 1 := by rw [CommSemiring.mul_comm]; exact Field.mul_inv_cancel h
    generalize (L (z, 1) k₀)⁻¹ = u at hu
    rcases ih (fun c k => L (c, 0) k - u * L (z, 1) k * L (c, 0) k₀) (fun r x y k => by simp only [lin]; constructive_ring)
      (fun k => b k - u * L (z, 1) k * b k₀) with ⟨c, hc⟩ | no
    · refine .inl ⟨(c, u * (b k₀ - L (c, 0) k₀)), fun k hk => ?_⟩
      rw [split]
      calc _ = (L (c, 0) k - u * L (z, 1) k * L (c, 0) k₀) + u * L (z, 1) k * b k₀ := by constructive_ring
        _ = b k := by rw [hc k hk]; constructive_ring
    · refine .inr fun ⟨c, hc⟩ => no ⟨c.1, fun k hk' => ?_⟩
      have e := hc k hk'
      have e₀ := hc k₀ hk
      rw [show c = (c.1, c.2) from rfl, split] at e e₀
      show L (c.1, 0) k - u * L (z, 1) k * L (c.1, 0) k₀ = b k - u * L (z, 1) k * b k₀
      rw [← e, ← e₀]
      calc _ = 1 * c.2 * L (z, 1) k + L (c.1, 0) k - u * L (z, 1) k * L (c.1, 0) k₀ - c.2 * L (z, 1) k := by constructive_ring
        _ = u * L (z, 1) k₀ * c.2 * L (z, 1) k + L (c.1, 0) k - u * L (z, 1) k * L (c.1, 0) k₀ - c.2 * L (z, 1) k
            - (u * L (z, 1) k₀ - 1) * (c.2 * L (z, 1) k) := by rw [hu]; constructive_ring
        _ = c.2 * L (z, 1) k + L (c.1, 0) k - u * L (z, 1) k * (c.2 * L (z, 1) k₀ + L (c.1, 0) k₀)
            + (u * L (z, 1) k₀ - 1) * (c.2 * L (z, 1) k) := by constructive_ring
        _ = _ := by rw [hu]; constructive_ring

/-- Finitely many linear conditions on coordinates can be met, or can't; which one is found by elimination. -/
theorem solvable_or_not (ks : List κ) : ∀ (n : Nat) (L : Coords R n → κ → R), (∀ r x y k, L (scaleAdd r n x y) k = r * L x k + L y k) → ∀ b : κ → R,
    (∃ c, ∀ k ∈ ks, L c k = b k) ∨ ¬ ∃ c, ∀ k ∈ ks, L c k = b k
  | 0, L, hL, b => by
    have one := solvable_or_not_step ks (M := Unit) (fun _ _ _ => ()) () (fun _ _ => rfl)
      (fun L _ b => by
        rcases all_or_exists (p := fun k => L () k = b k) ks with h | ⟨k, hk, h⟩
        · exact .inl ⟨(), h⟩
        · exact .inr fun ⟨_, hc⟩ => h (hc k hk))
      (fun x => L x.2) (fun r x y k => hL r x.2 y.2 k) b
    rcases one with ⟨c, hc⟩ | no
    · exact .inl ⟨c.2, hc⟩
    · exact .inr fun ⟨c, hc⟩ => no ⟨((), c), hc⟩
  | n + 1, L, hL, b => solvable_or_not_step ks (scaleAdd · n) (zeros n)
      (fun f c => coords_ext n fun j _ => by rw [coord_scaleAdd, coord_zeros]; constructive_ring) (solvable_or_not ks n) L hL b

end Decide

/-! ## 5. Every chain has such a space, and every closed one comes down to the floor -/

section Lower
variable {R ι : Type} [Field R] [DecidableEq R]

/-- The next point is already there, or it isn't. -/
theorem next_is_there_or_not (dirs : List ι) (hd : ∀ i, i ∈ dirs) {n : Nat} {F : Heights R ι n} (hF : F.Faithful) (a b : ι → R) (d : Coords R n) :
    (∃ c, Edge a b (valueAt F d) (valueAt F c)) ∨ ¬ ∃ c, Edge a b (valueAt F d) (valueAt F c) := by
  let keys : List (Option (ι × Nat)) := none :: dirs.flatMap fun i => (List.range (n + 1)).map fun j => some (i, j)
  let L : Coords R n → Option (ι × Nat) → R
    | c, none => total n c
    | c, some (i, j) => coord n (scaleAdd (b i) n c (offFirst F i c)) j
  let r : Option (ι × Nat) → R
    | none => total n d
    | some (i, j) => coord n (scaleAdd (a i) n d (offFirst F i d)) j
  have hL : ∀ s x y k, L (scaleAdd s n x y) k = s * L x k + L y k := fun s x y k => by
    match k with
    | none => exact total_scaleAdd s n x y
    | some (i, j) =>
      show coord n (scaleAdd (b i) n (scaleAdd s n x y) (offFirst F i (scaleAdd s n x y))) j
        = s * coord n (scaleAdd (b i) n x (offFirst F i x)) j + coord n (scaleAdd (b i) n y (offFirst F i y)) j
      rw [offFirst_scaleAdd]; simp only [coord_scaleAdd]; constructive_ring
  rcases solvable_or_not keys n L hL r with ⟨c, hc⟩ | no
  · refine .inl ⟨c, edge_of_coords (hc none List.mem_cons_self) fun i => coords_ext n fun j hj => ?_⟩
    exact hc (some (i, j)) (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i, hd i, List.mem_map.mpr ⟨j, List.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩⟩))
  · refine .inr fun ⟨c, hc⟩ => no ⟨c, fun k _ => ?_⟩
    match k with
    | none => exact congrFun hc []
    | some (i, j) => exact congrArg (fun x => coord n x j) (hc.coords hF i)

/-- **A new point adds a height**, and different coordinates still read differently. -/
theorem add_height {n : Nat} {F : Heights R ι n} (hF : F.Faithful) {a b : ι → R} {d : Coords R n} (h1 : total n d = 1)
    (new : ¬ ∃ c, Edge a b (valueAt F d) (valueAt F c)) : ∃ g : ι → Coords R n, (F.up g b).Faithful ∧
      Edge a b (valueAt (F.up g b) (d, 0)) (valueAt (F.up g b) (zeros n, 1)) := by
  let g : ι → Coords R n := fun i => scaleAdd (a i) n d (offFirst F i d)
  have total_zeros : total n (zeros n : Coords R n) = 0 := valueAt_zeros F []
  have edge : Edge a b (valueAt (F.up g b) (d, 0)) (valueAt (F.up g b) (zeros n, 1)) := by
    refine edge_of_coords ?_ fun i => ?_
    · show total n (zeros n) + 1 = total n d + 0; rw [total_zeros, h1]; constructive_ring
    · have hz : offFirst F i (zeros n) = zeros n := hF _ _ (by
        funext w
        exact (valueAt_zeros F (i :: w)).trans (valueAt_zeros F w).symm)
      refine Prod.ext (coords_ext n fun j _ => ?_) ?_
      · show coord n (scaleAdd (b i) n (zeros n) (scaleAdd 1 n (g i) (offFirst F i (zeros n)))) j
          = coord n (scaleAdd (a i) n d (scaleAdd 0 n (g i) (offFirst F i d))) j
        rw [hz]; simp only [coord_scaleAdd, coord_zeros, g]; constructive_ring
      · show b i * 1 + -(b i * 1) = a i * 0 + -(b i * 0); constructive_ring
  refine ⟨g, fun x y e => ?_, edge⟩
  have low : ∀ (c : Coords R (n + 1)) (w : List ι), valueAt (F.up g b) c w = c.2 * valueAt (F.up g b) (zeros n, 1) w + valueAt F c.1 w := fun c w => by
    refine Eq.trans ?_ ((valueAt_scaleAdd c.2 (F.up g b) w (zeros n, 1) (c.1, 0)).trans (by rw [valueAt_up F g b w c.1]))
    refine congrArg (fun x => valueAt (F.up g b) x w) (Prod.ext (coords_ext n fun j _ => ?_) ?_)
    · show coord n c.1 j = coord n (scaleAdd c.2 n (zeros n) c.1) j; rw [coord_scaleAdd, coord_zeros]; constructive_ring
    · show c.2 = c.2 * 1 + 0; constructive_ring
  have e' := fun w => (low x w).symm.trans ((congrFun e w).trans (low y w))
  by_cases hf : x.2 - y.2 = 0
  · have t : x.2 = y.2 := by calc x.2 = (x.2 - y.2) + y.2 := by constructive_ring
                                   _ = y.2 := by rw [hf]; constructive_ring
    refine Prod.ext (hF _ _ (funext fun w => ?_)) t
    calc valueAt F x.1 w = x.2 * valueAt (F.up g b) (zeros n, 1) w + valueAt F x.1 w - x.2 * valueAt (F.up g b) (zeros n, 1) w := by constructive_ring
      _ = _ := by rw [e' w, t]; constructive_ring
  · refine absurd ⟨scaleAdd (-(x.2 - y.2)⁻¹) n x.1 (scaleAdd (x.2 - y.2)⁻¹ n y.1 (zeros n)), ?_⟩ new
    have hs : (x.2 - y.2) * (x.2 - y.2)⁻¹ = 1 := Field.mul_inv_cancel hf
    generalize (x.2 - y.2)⁻¹ = s at hs
    have same : valueAt F (scaleAdd (-s) n x.1 (scaleAdd s n y.1 (zeros n))) = valueAt (F.up g b) (zeros n, 1) := funext fun w => by
      rw [valueAt_scaleAdd, valueAt_scaleAdd, valueAt_zeros]
      have q := e' w
      generalize valueAt (F.up g b) (zeros n, 1) w = p at q ⊢
      calc _ = -s * (x.2 * p + valueAt F x.1 w) + s * valueAt F y.1 w + s * x.2 * p := by constructive_ring
        _ = (x.2 - y.2) * s * p := by rw [q]; constructive_ring
        _ = p := by rw [hs]; constructive_ring
    rw [same, ← show valueAt (F.up g b) (d, 0) = valueAt F d from funext fun u => valueAt_up F g b u d]; exact edge

/-- Every chain of edges runs in a space with heights where different coordinates read differently. -/
theorem exists_heights (dirs : List ι) (hd : ∀ i, i ∈ dirs) : ∀ es : List ((ι → R) × (ι → R)),
    ∃ (n : Nat) (F : Heights R ι n), F.Faithful ∧ ∃ c, Passes F es c
  | [] => ⟨0, .floor, faithful_floor, unit_has_coords .floor⟩
  | (a, b) :: es => by
    obtain ⟨n, F, hF, d, hd'⟩ := exists_heights dirs hd es
    rcases next_is_there_or_not dirs hd hF a b d with ⟨c, hc⟩ | new
    · exact ⟨n, F, hF, c, d, hd', hc⟩
    · obtain ⟨g, hG, e⟩ := add_height hF hd'.total_eq new
      exact ⟨n + 1, F.up g b, hG, (zeros n, 1), (d, 0), hd'.up g b, e⟩

/-- **Down to the floor.** A walk that ends on the floor unwinds to one that never left it; a walk that ends off the floor unwinds to
    one that never left it before its last edge, which undoes w. The step "undo w" is carried along by trades, since off the floor
    w lies on the line through the step taken and the step undone, until the walk comes back by taking w. -/
theorem down_to_floor {n : Nat} {F : Heights R ι n} {g : ι → Coords R n} {w : ι → R} (hG : (F.up g w).Faithful) :
    ∀ (es : List ((ι → R) × (ι → R))) (c : Coords R (n + 1)), Passes (F.up g w) es c →
      (c.2 = 0 → ∃ es', UnwindsTo (chainOfEdges es) (chainOfEdges es') ∧ Passes F es' c.1) ∧
      (c.2 ≠ 0 → ∃ es' a d, UnwindsTo (chainOfEdges es) (chainOfEdges ((a, w) :: es')) ∧ Passes F es' d ∧
        Edge a w (valueAt F d) (valueAt (F.up g w) c))
  | [], c, h => by
    obtain ⟨o, ho⟩ := unit_has_coords F
    have e : c = (o, 0) := hG _ _ (Eq.trans h (ho.symm.trans (funext fun u => (valueAt_up F g w u o).symm)))
    subst e
    exact ⟨fun _ => ⟨[], .refl _, ho⟩, fun k => absurd rfl k⟩
  | (a, b) :: es, c, ⟨m, hm, e⟩ => by
    have below : ∀ x : Coords R (n + 1), x.2 = 0 → valueAt (F.up g w) x = valueAt F x.1 := fun x hx => by
      funext u; rw [← valueAt_up F g w u x.1, ← hx]; rfl
    have rule := fun i => e.height_rule hG i
    obtain ⟨on, off⟩ := down_to_floor hG es m hm
    by_cases hf : m.2 = 0
    · obtain ⟨es', u, hp⟩ := on hf
      rw [below m hf] at e
      constructor
      · intro hh
        rw [below c hh] at e
        exact ⟨(a, b) :: es', .cons _ (.cons _ u), m.1, hp, e⟩
      · intro hh
        have bw : b = w := funext fun i => by
          have z := eq_zero_of_mul_eq_zero hh ((rule i).trans (by rw [hf]; constructive_ring))
          calc b i = b i - w i + w i := by constructive_ring
            _ = w i := by rw [z]; constructive_ring
        subst bw
        exact ⟨es', a, m.1, .cons _ (.cons _ u), hp, e⟩
    · obtain ⟨es', a₁, d, u, hp, e₁⟩ := off hf
      have u' : UnwindsTo (chainOfEdges ((a, b) :: es)) ((true, b) :: (false, a) :: (true, w) :: (false, a₁) :: chainOfEdges es') := .cons _ (.cons _ u)
      constructor
      · intro hh
        have aw : a = w := funext fun i => by
          have z := eq_zero_of_mul_eq_zero hf ((rule i).symm.trans (by rw [hh]; constructive_ring))
          calc a i = a i - w i + w i := by constructive_ring
            _ = w i := by rw [z]; constructive_ring
        subst aw
        rw [below c hh] at e
        exact ⟨(a₁, b) :: es', .trans u' (.cons _ (.cancel false a _)), d, hp, Eq.trans e e₁⟩
      · intro hh
        by_cases eq : c.2 - m.2 = 0
        · have t : c.2 = m.2 := by calc c.2 = (c.2 - m.2) + m.2 := by constructive_ring
                                         _ = m.2 := by rw [eq]; constructive_ring
          have ab : a = b := funext fun i => by
            have z : a i - b i = 0 := eq_zero_of_mul_eq_zero hf (by
              have r := rule i; rw [t] at r
              calc m.2 * (a i - b i) = m.2 * (a i - w i) - m.2 * (b i - w i) := by constructive_ring
                _ = 0 := by rw [r]; constructive_ring)
            calc a i = a i - b i + b i := by constructive_ring
              _ = b i := by rw [z]; constructive_ring
          subst ab
          have cm : valueAt (F.up g w) c = valueAt (F.up g w) m := takeInFront_injective e
          rw [cm]
          exact ⟨es', a₁, d, .trans (.cancel true a _) u, hp, e₁⟩
        · have hs : (c.2 - m.2) * (c.2 - m.2)⁻¹ = 1 := Field.mul_inv_cancel eq
          generalize (c.2 - m.2)⁻¹ = s at hs
          have mid : ∀ i, s * c.2 * b i - s * m.2 * a i = w i := fun i => by
            calc _ = s * (c.2 * (b i - w i)) - s * (m.2 * a i) + s * c.2 * w i := by constructive_ring
              _ = (c.2 - m.2) * s * w i := by rw [rule i]; constructive_ring
              _ = w i := by rw [hs]; constructive_ring
          have line : Collinear b a w := fun i j => by rw [← mid i, ← mid j]; calc
            _ = s * c.2 * ((b i - a i) * (b j - a j)) + ((c.2 - m.2) * s - 1) * a j * (b i - a i) := by constructive_ring
            _ = s * c.2 * ((b i - a i) * (b j - a j)) + ((c.2 - m.2) * s - 1) * a i * (b j - a j) := by rw [hs]; constructive_ring
            _ = _ := by constructive_ring
          let z : Coords R (n + 1) := scaleAdd (s * c.2) (n + 1) m (scaleAdd (-(s * m.2)) (n + 1) c (zeros (n + 1)))
          have hz : z.2 = 0 := by show s * c.2 * m.2 + (-(s * m.2) * c.2 + 0) = 0; constructive_ring
          have vz : ∀ v, valueAt (F.up g w) z v = s * c.2 * valueAt (F.up g w) m v - s * m.2 * valueAt (F.up g w) c v := fun v => by
            rw [valueAt_scaleAdd, valueAt_scaleAdd, valueAt_zeros]; constructive_ring
          have start : valueAt (F.up g w) c [] = valueAt (F.up g w) m [] := congrFun e []
          have ze : Edge a₁ b (valueAt F d) (valueAt F z.1) := by
            rw [← below z hz]
            refine Eq.trans ?_ e₁
            refine Edge.of_cons ?_ fun i v => ?_
            · rw [vz, start]
              calc _ = (c.2 - m.2) * s * valueAt (F.up g w) m [] := by constructive_ring
                _ = _ := by rw [hs]; constructive_ring
            · have k := e.at_cons i v
              rw [vz, vz, ← mid i]
              calc _ = s * c.2 * valueAt (F.up g w) m (i :: v) - s * m.2 * (valueAt (F.up g w) c (i :: v) + b i * valueAt (F.up g w) c v)
                    + s * c.2 * b i * valueAt (F.up g w) m v := by constructive_ring
                _ = (c.2 - m.2) * s * valueAt (F.up g w) m (i :: v) + (s * c.2 * b i - s * m.2 * a i) * valueAt (F.up g w) m v := by rw [k]; constructive_ring
                _ = _ := by rw [hs]; constructive_ring
          refine ⟨(a₁, b) :: es', a, z.1, .trans u' (.trade true b a w _ line), ⟨d, hp, ze⟩, ?_⟩
          rw [← below z hz]
          refine Edge.of_cons ?_ fun i v => ?_
          · rw [vz, start]
            calc _ = 1 * valueAt (F.up g w) m [] := by constructive_ring
              _ = _ := by rw [← hs]; constructive_ring
          · have k := e.at_cons i v
            rw [vz, vz, ← mid i]
            generalize valueAt (F.up g w) c (i :: v) = C at k ⊢
            generalize valueAt (F.up g w) m (i :: v) = M at k ⊢
            generalize valueAt (F.up g w) c v = C₀ at k ⊢
            generalize valueAt (F.up g w) m v = M₀ at k ⊢
            have k' : C = M + a i * M₀ - b i * C₀ := by
              calc C = C + b i * C₀ - b i * C₀ := by constructive_ring
                _ = _ := by rw [k]
            rw [k']
            calc _ = 1 * (M + a i * M₀ - b i * C₀) + (s * c.2 * b i - s * m.2 * a i) * C₀ := by constructive_ring
              _ = (c.2 - m.2) * s * (M + a i * M₀ - b i * C₀) + (s * c.2 * b i - s * m.2 * a i) * C₀ := by rw [hs]
              _ = _ := by constructive_ring

/-- A walk that ends where it started unwinds to nothing, one height at a time. -/
theorem closed_walk_unwinds : ∀ {n : Nat} (F : Heights R ι n), F.Faithful → ∀ (es : List ((ι → R) × (ι → R))) (c : Coords R n), Passes F es c →
    valueAt F c = unitReading → UnwindsTo (chainOfEdges es) []
  | _, .floor, _, es, c, hp, _ => by
    induction es generalizing c with
    | nil => exact .refl _
    | cons ab es ih =>
      obtain ⟨a, b⟩ := ab
      have hc : c = (1 : R) := hp.total_eq
      obtain ⟨d, hd, e⟩ := hp
      have h1 : d = (1 : R) := hd.total_eq
      subst hc; subst h1
      have ab : a = b := funext fun i => by
        have k : (0 : R) + b i * 1 = 0 + a i * 1 := e.at_cons i []
        calc a i = 0 + a i * 1 := by constructive_ring
          _ = b i := by rw [← k]; constructive_ring
      subst ab
      exact .trans (.cancel true a _) (ih _ hd hd.unit_of_floor)
  | _, .up F g w, hG, es, c, hp, hc => by
    obtain ⟨o, ho⟩ := unit_has_coords F
    have e : c = (o, 0) := hG _ _ (hc.trans (ho.symm.trans (funext fun u => (valueAt_up F g w u o).symm)))
    subst e
    obtain ⟨es', u, hp'⟩ := (down_to_floor hG es _ hp).1 rfl
    exact .trans u (closed_walk_unwinds F hG.below es' o hp' ho)

/-- **A chain that reads as nothing comes undone by trades and cancellations alone.** -/
theorem unwinds_to_nothing_of_reading_unit (dirs : List ι) (hd : ∀ i, i ∈ dirs) (l : List (SignedStep R ι)) (h : reading l = unitReading) : UnwindsTo l [] := by
  obtain ⟨n, F, hF, c, hc⟩ := exists_heights dirs hd (edgesOfChain l)
  exact .trans (unwinds_to_edges l) (closed_walk_unwinds F hF _ c hc (by rw [hc.reading_eq, ← (unwinds_to_edges l).reading_eq, h]))

theorem reading_append_congr (m : List (SignedStep R ι)) {l l' : List (SignedStep R ι)} (h : reading l = reading l') : reading (m ++ l) = reading (m ++ l') := by
  induction m with
  | nil => exact h
  | cons s m ih => obtain ⟨s, v⟩ := s; cases s <;> (show reading (_ :: (m ++ l)) = reading (_ :: (m ++ l')); simp only [reading]; rw [ih])

/-- **A chain that unwinds to both**, made of the steps of the two and no others: the second, its undo, and the first. -/
theorem unwinds_to_both_of_reading_eq (dirs : List ι) (hd : ∀ i, i ∈ dirs) {l l' : List (SignedStep R ι)} (h : reading l = reading l') :
    UnwindsTo (l' ++ (undoneChain l' ++ l)) l ∧ UnwindsTo (l' ++ (undoneChain l' ++ l)) l' := by
  have own : undoneChain (undoneChain l') = l' := by
    unfold undoneChain; rw [List.map_reverse, List.reverse_reverse, List.map_map]
    exact (List.map_congr_left fun s _ => by
      show (!(!s.1), s.2) = id s
      rw [Bool.not_not]; rfl).trans (List.map_id _)
  refine ⟨?_, ?_⟩
  · have u := undoneChain_append_unwinds (undoneChain l') l
    rw [own] at u; exact u
  · have z := undoneChain_append_unwinds l' []
    rw [List.append_nil] at z
    have u := UnwindsTo.append_left l' (unwinds_to_nothing_of_reading_unit dirs hd _ ((reading_append_congr (undoneChain l') h).trans z.reading_eq))
    rw [List.append_nil] at u; exact u

/-- Two chains read the same exactly when one chain unwinds to both. -/
theorem reading_eq_iff_common_unwinding (dirs : List ι) (hd : ∀ i, i ∈ dirs) (l l' : List (SignedStep R ι)) :
    reading l = reading l' ↔ ∃ m, UnwindsTo m l ∧ UnwindsTo m l' :=
  ⟨fun h => ⟨_, unwinds_to_both_of_reading_eq dirs hd h⟩, fun ⟨_, h, h'⟩ => h.reading_eq.symm.trans h'.reading_eq⟩

end Lower

/-! ## 6. The layer aggregates, on any dial with an inverse -/

section OnTheLayerAggregates
variable {R ι : Type}

/-- **layerAggregatesOfSignedSteps**: the layer aggregates of a chain with undone steps, on dial k.
    Plain words: compose the layer aggregates in order, using the undo of a step's layer aggregates wherever the step is undone.
    Formal: the aggregate over compose k of `step v` for a step taken and `(step v).undo k` for a step undone.
    Was: chainOfSignedSteps (renamed Dec 24, 2026, with LayerAggregates). -/
def layerAggregatesOfSignedSteps [CommRing R] (k : R) (l : List (SignedStep R ι)) : LayerAggregates R ι :=
  (Chain.mk (compose k) rest (l.map fun s => cond s.1 ((step s.2).undo k) (step s.2))).aggregate

/-- With nothing undone these are the layer aggregates of page 9.2.5.9.1. -/
theorem layerAggregatesOfSignedSteps_taken [CommRing R] (k : R) (l : List (ι → R)) : layerAggregatesOfSignedSteps k (l.map fun v => (false, v)) = layerAggregatesOfSteps k l := by
  unfold layerAggregatesOfSignedSteps layerAggregatesOfSteps; rw [List.map_map]; rfl

/-- Layer aggregates on dial k as a reading: k times each entry, with 1 at the empty word. -/
def withLeadingOne [CommRing R] (k : R) (a : LayerAggregates R ι) : List ι → R
  | [] => 1
  | i :: w => k * a.entry (i :: w)

theorem withLeadingOne_step [CommRing R] (k : R) (v : ι → R) (a : LayerAggregates R ι) :
    withLeadingOne k (compose k (step v) a) = takeInFront (fun i => k * v i) (withLeadingOne k a) := by
  funext w
  match w with
  | [] => rfl
  | i :: w =>
    have c := cutSum_of_zero_after a.entry (fun u => (step v).entry (i :: u)) w fun _ _ => rfl
    show k * ((step v).entry (i :: w) + a.entry (i :: w) + k * (0 * a.entry (i :: w) + cutSum (fun u => (step v).entry (i :: u)) a.entry w))
      = k * a.entry (i :: w) + k * v i * withLeadingOne k a w
    rw [c]
    match w with
    | [] => rw [a.empty]; show k * (v i + a.entry [i] + k * (0 * a.entry [i] + v i * 0)) = k * a.entry [i] + k * v i * 1; constructive_ring
    | j :: w =>
      show k * (0 + a.entry (i :: j :: w) + k * (0 * a.entry (i :: j :: w) + v i * a.entry (j :: w))) = k * a.entry (i :: j :: w) + k * v i * (k * a.entry (j :: w))
      constructive_ring

theorem withLeadingOne_undo [CommRing R] (k : R) (v : ι → R) (a : LayerAggregates R ι) :
    withLeadingOne k (compose k ((step v).undo k) a) = undoInFront (fun i => k * v i) (withLeadingOne k a) :=
  takeInFront_injective (by rw [take_undo, ← withLeadingOne_step, ← compose_assoc, compose_undo, rest_compose])

theorem withLeadingOne_layerAggregates [CommRing R] (k : R) : ∀ l : List (SignedStep R ι),
    withLeadingOne k (layerAggregatesOfSignedSteps k l) = reading (l.map fun s => (s.1, fun i => k * s.2 i))
  | [] => funext fun w => match w with | [] => rfl | _ :: _ => by show k * 0 = 0; constructive_ring
  | (false, v) :: l => by
    show withLeadingOne k (compose k (step v) (layerAggregatesOfSignedSteps k l)) = _
    rw [withLeadingOne_step, withLeadingOne_layerAggregates k l]; rfl
  | (true, v) :: l => by
    show withLeadingOne k (compose k ((step v).undo k) (layerAggregatesOfSignedSteps k l)) = _
    rw [withLeadingOne_undo, withLeadingOne_layerAggregates k l]; rfl

/-- **What layer aggregates forget when steps can be undone** (working name: common unwinding).
    Plain words: two chains with steps taken and undone leave the same layer aggregates exactly when one chain folds down to both, by leaving out
    steps of nothing, cancelling a step against its own undo, and trading the outer two of three steps on one line.
    Formal: on a dial k with an inverse, over a field with decidable equality and finitely many directions, the layer aggregates are equal if and
    only if some chain `UnwindsTo` both.
    Settings: against the empty chain, the chain itself unwinds to nothing (`unwinds_to_nothing_of_reading_unit`); for steps taken only,
    `yield_equal_layer_aggregates_iff_reordered_along_lines`, which says more, since no undone step is needed on the way.
    Standard terms: a presentation of the group generated by the 1 + k·v; injectivity of the discrete signature.
    Was: yield equal records with undos iff common unwinding (renamed Dec 24, 2026, with LayerAggregates). -/
theorem yield_equal_layer_aggregates_with_undos_iff_common_unwinding [Field R] [DecidableEq R] (dirs : List ι) (hd : ∀ i, i ∈ dirs) {k u : R} (hu : u * k = 1)
    (l l' : List (SignedStep R ι)) : layerAggregatesOfSignedSteps k l = layerAggregatesOfSignedSteps k l' ↔ ∃ m, UnwindsTo m l ∧ UnwindsTo m l' := by
  have back : ∀ l : List (SignedStep R ι), (l.map fun s => (s.1, fun i => k * s.2 i)).map (fun s => (s.1, fun i => u * s.2 i)) = l := fun l => by
    rw [List.map_map]
    refine (List.map_congr_left fun s _ => ?_).trans (List.map_id l)
    refine Prod.ext rfl (funext fun i => ?_)
    show u * (k * s.2 i) = s.2 i
    calc _ = u * k * s.2 i := by constructive_ring
      _ = _ := by rw [hu]; constructive_ring
  constructor
  · intro h
    have r := congrArg (withLeadingOne k) h
    rw [withLeadingOne_layerAggregates, withLeadingOne_layerAggregates] at r
    obtain ⟨m, h1, h2⟩ := (reading_eq_iff_common_unwinding dirs hd _ _).mp r
    have h1 := h1.map_scale u
    have h2 := h2.map_scale u
    rw [back] at h1 h2
    exact ⟨_, h1, h2⟩
  · rintro ⟨m, h1, h2⟩
    have e := (h1.map_scale k).reading_eq.symm.trans (h2.map_scale k).reading_eq
    rw [← withLeadingOne_layerAggregates, ← withLeadingOne_layerAggregates] at e
    apply LayerAggregates.ext; funext w
    match w with
    | [] => rw [LayerAggregates.empty, LayerAggregates.empty]
    | i :: w =>
      have q : k * (layerAggregatesOfSignedSteps k l).entry (i :: w) = k * (layerAggregatesOfSignedSteps k l').entry (i :: w) := congrFun e (i :: w)
      calc _ = u * k * (layerAggregatesOfSignedSteps k l).entry (i :: w) := by rw [hu]; constructive_ring
        _ = u * (k * (layerAggregatesOfSignedSteps k l).entry (i :: w)) := by constructive_ring
        _ = u * k * (layerAggregatesOfSignedSteps k l').entry (i :: w) := by rw [q]; constructive_ring
        _ = _ := by rw [hu]; constructive_ring

end OnTheLayerAggregates
end Moves.Layers
