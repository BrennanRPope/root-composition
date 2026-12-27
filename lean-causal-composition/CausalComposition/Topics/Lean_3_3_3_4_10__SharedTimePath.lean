/-
  3.3.3.4.10 No tie without a shared path
  =========================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_10__shared-path/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  A. Paths, acts on them, meetings, and the past of an end, read off the list of meetings. `Act.on_comm`: acts with no path in common trade places.
  B. `pasts_first`: the two pasts can be written first and everything else last.
  C. `meeting_elsewhere`: a meeting that touches neither end leaves their table alone, up to scale.
  D. `no_tie_without_a_shared_time_path`: so two ends whose pasts start untied have a product table.
  E. `every_tie_from_one_meeting`: and one meeting can make any two-by-two table.

  Known: standard for quantum circuits; the common-cause principle. See the page's Known vs new.
-/
import CausalComposition.Topics.Lean_3_3_3_4_8__SquaresHere

namespace SharedTimePath

open AnyNumberOfSteps EvenHere SquaresHere

variable {I V : Type} [DecidableEq I] [Entries V] [DecidableEq V]

/-! ## A. Paths and meetings -/

/-- An arrow for each way the values can stand on the paths. -/
abbrev Arrows (I V : Type) := (I → V) → Int

/-- The values x, with p on path i. -/
def put (x : I → V) (i : I) (p : V) : I → V := fun k => if k = i then p else x k

omit [Entries V] [DecidableEq V] in
theorem put_self (x : I → V) (i : I) (p : V) : put x i p i = p := ite_eq_left rfl

omit [Entries V] [DecidableEq V] in
theorem put_of_ne (x : I → V) {i k : I} (p : V) (h : k ≠ i) : put x i p k = x k := ite_eq_right h

/-- **An act on some of the paths.** It touches the arrows on its own paths and nowhere else. A meeting, a turn of one path and a reading are acts.
Plain words: `uses` says which paths are its own. The new arrow for x is a mix of old arrows, one for each `Way` the values on its paths could have stood before; `put` says how they stood. How much of each goes in, `rule`, hangs only on what stands on its own paths now.
Formal: a local operation, a kernel that is the identity off `uses`. Known as a gate or a measurement in quantum circuits. -/
structure Act (I V : Type) where
  Way : Type
  [ways : Entries Way]
  uses : I → Bool
  put : Way → I → V
  rule : (I → V) → Way → Int
  own : ∀ x y, (∀ i, uses i = true → x i = y i) → rule x = rule y

attribute [instance] Act.ways

/-- The values x, with the values on the act's own paths standing the way p. -/
def Act.before (d : Act I V) (x : I → V) (p : d.Way) : I → V := fun i => if d.uses i = true then d.put p i else x i

/-- The arrows after the act. -/
def Act.on (d : Act I V) (v : Arrows I V) : Arrows I V := fun x => total fun p => d.rule x p * v (d.before x p)

omit [DecidableEq I] [Entries V] [DecidableEq V] in
/-- **Acts with no path in common trade places,** whatever they do.
Plain words: two people each work on their own strings of one instrument. Who goes first makes no difference to it.
Formal: if no path is used by both, d after e is e after d, on any arrows. -/
theorem Act.on_comm {d e : Act I V} (apart : ∀ i, d.uses i = true → e.uses i = true → False) (v : Arrows I V) : d.on (e.on v) = e.on (d.on v) := funext fun x => by
  have far : ∀ {d e : Act I V}, (∀ i, d.uses i = true → e.uses i = true → False) → ∀ p, e.rule (d.before x p) = e.rule x := fun h p => Act.own _ _ _ fun i hi => ite_eq_right fun di => h i di hi
  have both : ∀ p r, e.before (d.before x p) r = d.before (e.before x r) p := fun p r => funext fun i => by
    unfold Act.before
    by_cases hd : d.uses i = true
    · rw [ite_eq_right fun he => apart i hd he, ite_eq_left hd, ite_eq_left hd]
    · rw [ite_eq_right hd, ite_eq_right hd]
  show (total fun p => d.rule x p * total fun r => e.rule (d.before x p) r * v (e.before (d.before x p) r)) = total fun r => e.rule x r * total fun p => d.rule (e.before x r) p * v (d.before (e.before x r) p)
  rw [total_congr fun p => (total_times _ _).symm, total_swap]
  exact total_congr fun r => (total_congr fun p => by rw [far apart, far fun i a b => apart i b a, both]; constructive_ring).trans (total_times _ _)

/-- **A meeting:** two paths whose arrows are turned together by a whole-number rule that keeps squares, up to a scale. -/
structure Meeting (I V : Type) [Entries V] [DecidableEq V] where
  first : I
  second : I
  apart : second ≠ first
  rule : Tab (V × V) (V × V)
  scale : Int
  keeps : Turn rule scale

/-- The values x, with the pair p on the two paths of the meeting. -/
def Meeting.set (m : Meeting I V) (x : I → V) (p : V × V) : I → V := put (put x m.first p.1) m.second p.2

/-- The arrows after the meeting. -/
def Meeting.on (m : Meeting I V) (v : Arrows I V) : Arrows I V := fun x => total fun p => m.rule (x m.first, x m.second) p * v (m.set x p)

/-- A list of meetings, the latest first, done one after the other. -/
def run (l : List (Meeting I V)) (v : Arrows I V) : Arrows I V := l.foldr Meeting.on v

/-- Does the meeting touch a path of E? -/
def Meeting.touches (m : Meeting I V) (E : I → Bool) : Bool := E m.first || E m.second

/-- **The past of the paths E,** read backwards off the list, the latest meeting first: a meeting that touches the past so far brings in both of its paths. -/
def past : List (Meeting I V) → (I → Bool) → I → Bool
  | [], E => E
  | m :: l, E => past l (if m.touches E then fun k => E k || decide (k = m.first) || decide (k = m.second) else E)

/-- v looks only at the paths of G. -/
def Only (G : I → Bool) (v : Arrows I V) : Prop := ∀ x y, (∀ k, G k = true → x k = y k) → v x = v y

/-! ## B. The two pasts first, everything else last -/

/-- A meeting is an act on its two paths. -/
def Meeting.act (m : Meeting I V) : Act I V where
  Way := V × V
  uses k := decide (k = m.first) || decide (k = m.second)
  put p k := if k = m.second then p.2 else p.1
  rule x := m.rule (x m.first, x m.second)
  own x y h := by rw [h m.first (by rw [decide_eq_true rfl]; rfl), h m.second (by rw [decide_eq_true rfl, Bool.or_true])]

theorem Meeting.act_on (m : Meeting I V) (v : Arrows I V) : m.act.on v = m.on v := funext fun x => total_congr fun p => by
  have e : m.act.before x p = m.set x p := funext fun k => by
    unfold Act.before Meeting.set put
    show (if (decide (k = m.first) || decide (k = m.second)) = true then if k = m.second then p.2 else p.1 else x k) = _
    by_cases kb : k = m.second
    · rw [ite_eq_left kb, ite_eq_left kb, ite_eq_left (by rw [decide_eq_true kb, Bool.or_true])]
    · by_cases ka : k = m.first
      · rw [ite_eq_right kb, ite_eq_right kb, ite_eq_left ka, ite_eq_left (by rw [decide_eq_true ka]; rfl)]
      · refine Eq.trans ?_ ((ite_eq_right kb).trans (ite_eq_right ka)).symm; exact ite_eq_right (by rw [decide_eq_false ka, decide_eq_false kb]; decide)
  rw [e]; rfl

/-- Meetings with no path in common trade places. -/
theorem meetings_swap {m n : Meeting I V} (h : ∀ k, (k = m.first ∨ k = m.second) → k ≠ n.first ∧ k ≠ n.second) (v : Arrows I V) : m.on (n.on v) = n.on (m.on v) := by
  have uses : ∀ {m : Meeting I V} {k}, m.act.uses k = true → k = m.first ∨ k = m.second := fun u => ((Bool.or_eq_true ..).mp u).imp of_decide_eq_true of_decide_eq_true
  have := Act.on_comm (d := m.act) (e := n.act) (fun k km kn => (uses kn).elim (h k (uses km)).1 (h k (uses km)).2) v
  rwa [n.act_on, m.act_on, m.act_on, n.act_on] at this

/-- A meeting inside G leaves alone a factor that looks only outside G. -/
theorem Meeting.on_mul (m : Meeting I V) {G : I → Bool} {u w : Arrows I V} (out : Only (fun k => !G k) w) (ha : G m.first = true) (hb : G m.second = true) : m.on (fun x => u x * w x) = fun x => m.on u x * w x := funext fun x => by
  have same : ∀ p, w (m.set x p) = w x := fun p => out _ _ fun k hk => by
    have no : ∀ i, G i = true → k ≠ i := fun i hi e => by have hk : (!G k) = true := hk; rw [e, hi] at hk; cases hk
    unfold Meeting.set; rw [put_of_ne _ _ (no _ hb), put_of_ne _ _ (no _ ha)]
  show (total fun p => m.rule (x m.first, x m.second) p * (u (m.set x p) * w (m.set x p))) = (total fun p => m.rule (x m.first, x m.second) p * u (m.set x p)) * w x
  rw [Int.mul_comm (total _), ← total_times]
  exact total_congr fun p => by rw [same]; constructive_ring

theorem Meeting.on_only (m : Meeting I V) {G : I → Bool} {u : Arrows I V} (only : Only G u) (ha : G m.first = true) (hb : G m.second = true) : Only G (m.on u) := fun x y h => by
  show (total fun p => _) = total fun p => _
  exact total_congr fun p => by
    rw [h _ ha, h _ hb, only (m.set x p) (m.set y p) fun k hk => by unfold Meeting.set put; rw [h k hk]]

omit [DecidableEq I] in
theorem or_three {a b c : Bool} (h : (a || b || c) = true) : a = true ∨ b = true ∨ c = true := by revert h; cases a <;> cases b <;> cases c <;> decide

theorem past_eq_true : ∀ (l : List (Meeting I V)) (E : I → Bool) (k : I), E k = true → past l E k = true
  | [], _, _, h => h
  | m :: l, E, k, h => past_eq_true l _ k (by by_cases t : m.touches E = true
                                              · rw [ite_eq_left t, h]; rfl
                                              · rw [ite_eq_right t]; exact h)

/-- Meetings done after v may also be done before a meeting that shares no path with any of them. -/
theorem Meeting.on_run_comm (m : Meeting I V) (v : Arrows I V) : ∀ r : List (Meeting I V), (∀ n ∈ r, ∀ k, (k = m.first ∨ k = m.second) → k ≠ n.first ∧ k ≠ n.second) → m.on (run r v) = run r (m.on v)
  | [], _ => rfl
  | n :: r, h => (meetings_swap (h n (List.mem_cons_self ..)) _).trans (congrArg n.on (Meeting.on_run_comm m v r fun n' hn => h n' (List.mem_cons_of_mem _ hn)))

/-- **The two pasts first, everything else last.**
Plain words: whatever order the meetings came in, the ones behind either end can be written first. If the two pasts lie in different groups, that part is a product; the rest touches neither end.
Formal: v = u·w with u on G and w off G. If the past of E lies in G and that of F off G, then run l v = run r (u'·w') with u' on G, w' off G, and no meeting of r touching E or F. -/
theorem pasts_first {G : I → Bool} {u w : Arrows I V} (on : Only G u) (off : Only (fun k => !G k) w) : ∀ (l : List (Meeting I V)) (E F : I → Bool),
    (∀ k, past l E k = true → G k = true) → (∀ k, past l F k = true → G k = false) →
    ∃ (r : List (Meeting I V)) (u' w' : Arrows I V), Only G u' ∧ Only (fun k => !G k) w' ∧ (∀ m ∈ r, m.touches E = false ∧ m.touches F = false) ∧ run l (fun x => u x * w x) = run r fun x => u' x * w' x
  | [], _, _, _, _ => ⟨[], u, w, on, off, fun _ h => (nomatch h), rfl⟩
  | m :: l, E, F, hE, hF => by
    have grown : ∀ {D : I → Bool}, m.touches D = true → past l (fun k => D k || decide (k = m.first) || decide (k = m.second)) = past (m :: l) D := fun t => by
      show _ = past l _; rw [ite_eq_left t]
    have same : ∀ {D : I → Bool}, m.touches D = false → past l D = past (m :: l) D := fun t => by
      show _ = past l _; rw [ite_eq_right (by rw [t]; decide)]
    have inside : ∀ {D : I → Bool} (k : I), (k = m.first ∨ k = m.second) → m.touches D = true → past (m :: l) D k = true := fun k hk t => by
      rw [← grown t]; refine past_eq_true _ _ _ ?_
      rcases hk with e | e
      · rw [decide_eq_true e, Bool.or_true, Bool.true_or]
      · rw [decide_eq_true e, Bool.or_true]
    have clear : ∀ {D : I → Bool} {n : Meeting I V}, n.touches (fun k => D k || decide (k = m.first) || decide (k = m.second)) = false → n.touches D = false ∧ ∀ k, (k = m.first ∨ k = m.second) → k ≠ n.first ∧ k ≠ n.second := fun {D n} t => by
      have t := Bool.or_eq_false_iff.1 t
      have ta := Bool.or_eq_false_iff.1 t.1; have tb := Bool.or_eq_false_iff.1 t.2
      have ta' := Bool.or_eq_false_iff.1 ta.1; have tb' := Bool.or_eq_false_iff.1 tb.1
      refine ⟨Bool.or_eq_false_iff.2 ⟨ta'.1, tb'.1⟩, fun k hk => hk.elim (fun e => ?_) fun e => ?_⟩
      · exact ⟨fun e' => of_decide_eq_false ta'.2 (e'.symm.trans e), fun e' => of_decide_eq_false tb'.2 (e'.symm.trans e)⟩
      · exact ⟨fun e' => of_decide_eq_false ta.2 (e'.symm.trans e), fun e' => of_decide_eq_false tb.2 (e'.symm.trans e)⟩
    cases tE : m.touches E with
    | true =>
      have ga := hE _ (inside m.first (.inl rfl) tE); have gb := hE _ (inside m.second (.inr rfl) tE)
      have tF : m.touches F = false := by
        cases tF : m.touches F with
        | false => rfl
        | true => have := hF _ (inside m.first (.inl rfl) tF); rw [ga] at this; cases this
      obtain ⟨r, u', w', on', off', free, e⟩ := pasts_first on off l _ F (by rw [grown tE]; exact hE) (by rw [same tF]; exact hF)
      exact ⟨r, m.on u', w', Meeting.on_only m on' ga gb, off', fun n hn => ⟨(clear (free n hn).1).1, (free n hn).2⟩,
        (congrArg m.on e).trans ((Meeting.on_run_comm m _ r fun n hn => (clear (free n hn).1).2).trans (congrArg (run r) (Meeting.on_mul m off' ga gb)))⟩
    | false =>
      cases tF : m.touches F with
      | true =>
        have ga := hF _ (inside m.first (.inl rfl) tF); have gb := hF _ (inside m.second (.inr rfl) tF)
        obtain ⟨r, u', w', on', off', free, e⟩ := pasts_first on off l E _ (by rw [same tE]; exact hE) (by rw [grown tF]; exact hF)
        have on'' : Only (fun k => !!G k) u' := fun x y h => on' x y fun k hk => h k (by show (!!G k) = true; rw [hk]; rfl)
        have turn := Meeting.on_mul (G := fun k => !G k) (u := w') (w := u') m on'' (by show (!G m.first) = true; rw [ga]; rfl) (by show (!G m.second) = true; rw [gb]; rfl)
        have turn : m.on (fun x => u' x * w' x) = fun x => u' x * m.on w' x := by
          rw [show (fun x => u' x * w' x) = fun x => w' x * u' x from funext fun _ => Int.mul_comm .., turn]; exact funext fun _ => Int.mul_comm ..
        exact ⟨r, u', m.on w', on', Meeting.on_only m off' (by show (!G m.first) = true; rw [ga]; rfl) (by show (!G m.second) = true; rw [gb]; rfl), fun n hn => ⟨(free n hn).1, (clear (free n hn).2).1⟩,
          (congrArg m.on e).trans ((Meeting.on_run_comm m _ r fun n hn => (clear (free n hn).2).2).trans (congrArg (run r) turn))⟩
      | false =>
        obtain ⟨r, u', w', on', off', free, e⟩ := pasts_first on off l E F (by rw [same tE]; exact hE) (by rw [same tF]; exact hF)
        exact ⟨m :: r, u', w', on', off', fun n hn => (List.mem_cons.1 hn).elim (fun h => h ▸ ⟨tE, tF⟩) (free n), congrArg m.on e⟩

/-! ## C. What touches neither end doesn't show -/

/-- The sum over all values of the paths in the list. -/
def addUp : List I → Arrows I V → Arrows I V
  | [], F, x => F x
  | i :: l, F, x => total fun p => addUp l F (put x i p)

/-- The squares of the arrows. -/
def squares (v : Arrows I V) : Arrows I V := fun x => v x * v x

omit [DecidableEq V] in
theorem addUp_congr {F F' : Arrows I V} : ∀ (l : List I) (x : I → V), (∀ y, F y = F' y) → addUp l F x = addUp l F' x
  | [], x, h => h x
  | _ :: l, _, h => total_congr fun _ => addUp_congr l _ h

omit [DecidableEq V] in
theorem addUp_append (F : Arrows I V) : ∀ (l l' : List I) (x : I → V), addUp (l ++ l') F x = addUp l (addUp l' F) x
  | [], _, _ => rfl
  | _ :: l, l', _ => total_congr fun _ => addUp_append F l l' _

omit [DecidableEq V] in
theorem addUp_mul_left (c : Int) (F : Arrows I V) : ∀ (l : List I) (x : I → V), addUp l (fun y => c * F y) x = c * addUp l F x
  | [], _ => rfl
  | _ :: l, _ => (total_congr fun _ => addUp_mul_left c F l _).trans (total_times ..)

omit [Entries V] [DecidableEq V] in
theorem put_put (x : I → V) {i j : I} (h : i ≠ j) (p q : V) : put (put x i p) j q = put (put x j q) i p := funext fun k => by
  unfold put; by_cases a : k = j
  · rw [ite_eq_left a, ite_eq_right fun e => h (e.symm.trans a), ite_eq_left a]
  · rw [ite_eq_right a, ite_eq_right (c := k = j) a]

omit [DecidableEq V] in
theorem addUp_perm {F : Arrows I V} {l l' : List I} (h : l.Perm l') : ∀ x, addUp l F x = addUp l' F x := by
  induction h with
  | nil => exact fun _ => rfl
  | cons i _ ih => exact fun x => total_congr fun p => ih _
  | swap i j l =>
    intro x
    by_cases e : i = j
    · rw [e]
    · show (total fun p => total fun q => addUp l F (put (put x j p) i q)) = total fun q => total fun p => addUp l F (put (put x i q) j p)
      rw [total_swap]; exact total_congr fun q => total_congr fun p => by rw [put_put x (Ne.symm e)]
  | trans _ _ ih ih' => exact fun x => (ih x).trans (ih' x)

theorem addUp_pair_squares_on (m : Meeting I V) (v : Arrows I V) (x : I → V) : addUp [m.first, m.second] (squares (m.on v)) x = m.scale * addUp [m.first, m.second] (squares v) x := by
  let Z : Tab (V × V) Unit := fun r _ => v (m.set x r)
  have after : ∀ p, m.on v (m.set x p) = times m.rule Z p () := fun p => by
    have ha : m.set x p m.first = p.1 := (put_of_ne _ _ m.apart.symm).trans (put_self ..)
    have hb : m.set x p m.second = p.2 := put_self ..
    have again : ∀ r, m.set (m.set x p) r = m.set x r := fun r => funext fun k => by
      unfold Meeting.set put; by_cases kb : k = m.second
      · rw [ite_eq_left kb, ite_eq_left kb]
      · by_cases ka : k = m.first
        · rw [ite_eq_right kb, ite_eq_left ka, ite_eq_right kb, ite_eq_left ka]
        · simp only [ite_eq_right ka, ite_eq_right kb]
    show (total fun r => m.rule (m.set x p m.first, m.set x p m.second) r * v (m.set (m.set x p) r)) = _
    exact total_congr fun r => by rw [ha, hb, again]
  have sum : ∀ F : Arrows I V, addUp [m.first, m.second] F x = total fun p => F (m.set x p) := fun F => (total_pair fun p => F (m.set x p)).symm
  have kept : times (transpose (times m.rule Z)) (times m.rule Z) = scaled m.scale (times (transpose Z) Z) := by
    rw [transpose_times, times_assoc, ← times_assoc (transpose m.rule), m.keeps.columns, times_scaled, still_times]
    exact funext fun _ => funext fun _ => (total_congr fun _ => by unfold scaled; constructive_ring).trans (total_times ..)
  rw [sum, sum]
  exact (total_congr fun p => by show m.on v _ * m.on v _ = _; rw [after]; rfl).trans (congrFun (congrFun kept ()) ())

/-- **A meeting elsewhere doesn't show.** Its two paths are among those added up, and it keeps squares, so the sum of squares only takes its scale. -/
theorem meeting_elsewhere (m : Meeting I V) (v : Arrows I V) {rest : List I} (ha : m.first ∈ rest) (hb : m.second ∈ rest) (x : I → V) : addUp rest (squares (m.on v)) x = m.scale * addUp rest (squares v) x := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  have hb : m.second ∈ s ++ t := (List.mem_cons.1 (List.perm_middle.mem_iff.1 hb)).resolve_left m.apart
  obtain ⟨s', t', e⟩ := List.append_of_mem hb
  have p : (s ++ m.first :: t).Perm ((s' ++ t') ++ [m.first, m.second]) :=
    (List.perm_middle.trans (.cons m.first (e ▸ List.perm_middle))).trans (List.perm_append_comm (l₁ := [m.first, m.second]))
  rw [addUp_perm p, addUp_perm p]
  exact (addUp_append ..).trans ((addUp_congr _ _ (addUp_pair_squares_on m v)).trans ((addUp_mul_left ..).trans (congrArg _ (addUp_append ..).symm)))

/-- Any number of meetings elsewhere: one scale. -/
theorem exists_addUp_squares_run_eq_mul (v : Arrows I V) {rest : List I} : ∀ r : List (Meeting I V), (∀ m ∈ r, m.first ∈ rest ∧ m.second ∈ rest) → ∃ c : Int, ∀ x, addUp rest (squares (run r v)) x = c * addUp rest (squares v) x
  | [], _ => ⟨1, fun _ => (Int.one_mul _).symm⟩
  | m :: r, h => by
    obtain ⟨c, hc⟩ := exists_addUp_squares_run_eq_mul v r fun n hn => h n (List.mem_cons_of_mem _ hn)
    obtain ⟨ha, hb⟩ := h m (List.mem_cons_self ..)
    exact ⟨m.scale * c, fun x => (meeting_elsewhere m _ ha hb x).trans ((congrArg _ (hc x)).trans (Int.mul_assoc ..).symm)⟩

/-! ## D. No tie without a shared path -/

omit [DecidableEq V] in
theorem addUp_only {G : I → Bool} {F : Arrows I V} (h : Only G F) : ∀ l : List I, Only G (addUp l F)
  | [] => h
  | i :: l => fun _ _ e => total_congr fun _ => addUp_only h l _ _ fun k hk => by unfold put; rw [e k hk]

omit [DecidableEq V] in
/-- A product over two groups adds up to a product. -/
theorem addUp_mul {G : I → Bool} {F K : Arrows I V} (on : Only G F) (off : Only (fun k => !G k) K) : ∀ (l : List I) (x : I → V),
    addUp l (fun y => F y * K y) x = addUp (l.filter G) F x * addUp (l.filter fun k => !G k) K x
  | [], _ => rfl
  | i :: l, x => by
    refine (total_congr fun p => addUp_mul on off l (put x i p)).trans ?_
    cases g : G i with
    | true =>
      rw [List.filter_cons_of_pos g, List.filter_cons_of_neg (by rw [g]; decide), Int.mul_comm (addUp _ F x)]
      refine (total_congr fun p => ?_).trans (total_times ..)
      rw [addUp_only off _ (put x i p) x fun k hk => put_of_ne _ _ fun e => by have hk : (!G k) = true := hk; rw [e, g] at hk; cases hk]; exact Int.mul_comm ..
    | false =>
      rw [List.filter_cons_of_neg (by rw [g]; decide), List.filter_cons_of_pos (by rw [g]; rfl)]
      refine (total_congr fun p => ?_).trans (total_times ..)
      rw [addUp_only on _ (put x i p) x fun k hk => put_of_ne _ _ fun e => by rw [e, g] at hk; cases hk]

/-- The table of the ends e and f: the squares, added up over the rest. -/
def table (rest : List I) (v : Arrows I V) (x : I → V) (e f : I) : Tab V V := fun a b => addUp rest (squares v) (put (put x e a) f b)

/-- **No tie without a shared path.**
Plain words: follow each of two ends back through its meetings, taking in every path met on the way. If those two pasts come from groups of paths that started untied, the two ends are independent, whatever else met whatever else, before, between or after.
Shape: two cones into the past that share no path; cut the page between them.
Formal: v = u·w at the start, u looking only at G and w only outside G. If the past of e lies in G and that of f outside it, then T(a, b) · ΣΣT = (Σ T(a, ·)) · (Σ T(·, b)) for the table T of e and f after the meetings l. -/
theorem no_tie_without_a_shared_time_path {G : I → Bool} {u w : Arrows I V} (on : Only G u) (off : Only (fun k => !G k) w) (l : List (Meeting I V)) {e f : I}
    (he : ∀ k, past l (fun k => decide (k = e)) k = true → G k = true) (hf : ∀ k, past l (fun k => decide (k = f)) k = true → G k = false)
    {rest : List I} (all : ∀ k, k ≠ e → k ≠ f → k ∈ rest) (x : I → V) (a b : V) :
    let T := table rest (run l fun x => u x * w x) x e f
    T a b * (total fun a => total (T a)) = total (T a) * total fun a => T a b := by
  intro T
  obtain ⟨r, u', w', on', off', free, same⟩ := pasts_first on off l _ _ he hf
  have ge : G e = true := he e (past_eq_true _ _ _ (decide_eq_true rfl))
  have gf : G f = false := hf f (past_eq_true _ _ _ (decide_eq_true rfl))
  obtain ⟨c, hc⟩ := exists_addUp_squares_run_eq_mul (fun x => u' x * w' x) r (rest := rest) fun m hm => by
    obtain ⟨t, t'⟩ := free m hm
    have t := Bool.or_eq_false_iff.1 t; have t' := Bool.or_eq_false_iff.1 t'
    exact ⟨all _ (of_decide_eq_false t.1) (of_decide_eq_false t'.1), all _ (of_decide_eq_false t.2) (of_decide_eq_false t'.2)⟩
  have sq : ∀ {D : I → Bool} {F : Arrows I V}, Only D F → Only D (squares F) := fun h x y e => by unfold squares; rw [h x y e]
  let U : V → Int := fun a => c * addUp (rest.filter G) (squares u') (put x e a)
  let W : V → Int := fun b => addUp (rest.filter fun k => !G k) (squares w') (put x f b)
  have product : ∀ a b, T a b = U a * W b := fun a b => by
    show addUp rest (squares (run l _)) _ = _
    rw [same, hc, addUp_congr _ _ fun y => show squares (fun x => u' x * w' x) y = squares u' y * squares w' y by show u' y * w' y * (u' y * w' y) = u' y * u' y * (w' y * w' y); constructive_ring, addUp_mul (sq on') (sq off'),
      addUp_only (sq on') _ (put (put x e a) f b) (put x e a) (fun k hk => put_of_ne _ _ fun h => by rw [h, gf] at hk; cases hk),
      addUp_only (sq off') _ (put (put x e a) f b) (put x f b) fun k hk => by
        have ne : k ≠ e := fun h => by have hk : (!G k) = true := hk; rw [h, ge] at hk; cases hk
        unfold put; rw [ite_eq_right (c := k = e) ne]]
    exact (Int.mul_assoc ..).symm
  have rows : ∀ a, total (T a) = U a * total W := fun a => (total_congr (product a)).trans (total_times ..)
  have columns : (total fun a => T a b) = W b * total U := (total_congr fun a => (product a b).trans (Int.mul_comm ..)).trans (total_times ..)
  rw [total_congr rows, rows, columns, product, total_congr fun a => Int.mul_comm (U a) (total W), total_times]; constructive_ring

/-! ## E. A shared meeting makes any tie -/

instance : Entries Bool := ⟨[false, true], by decide, fun b => by cases b <;> decide⟩

/-- A whole-number quaternion turn whose first column holds the four entries of t. -/
def tieRule (t : Tab Bool Bool) : Tab (Bool × Bool) (Bool × Bool)
  | (false, false), (false, false) => t false false | (false, false), (false, true) => -t false true | (false, false), (true, false) => -t true false | (false, false), (true, true) => -t true true
  | (false, true), (false, false) => t false true | (false, true), (false, true) => t false false | (false, true), (true, false) => -t true true | (false, true), (true, true) => t true false
  | (true, false), (false, false) => t true false | (true, false), (false, true) => t true true | (true, false), (true, false) => t false false | (true, false), (true, true) => -t false true
  | (true, true), (false, false) => t true true | (true, true), (false, true) => -t true false | (true, true), (true, false) => t false true | (true, true), (true, true) => t false false

/-- **Any tie from one meeting.**
Plain words: two paths that start untied, one certain value each. One meeting can leave them with any two-by-two table of whole numbers you like, short of all zeros.
Formal: for t with some entry not 0 there is a rule, a turn, whose first column is t. -/
theorem every_tie_from_one_meeting {t : Tab Bool Bool} {a b : Bool} (live : t a b ≠ 0) : ∃ (rule : Tab (Bool × Bool) (Bool × Bool)) (q : Int), Turn rule q ∧ ∀ p, rule p (false, false) = t p.1 p.2 := by
  have both : ∀ f : Bool × Bool → Int, total f = f (false, false) + f (false, true) + f (true, false) + f (true, true) := fun f => by
    show f (false, false) + (f (false, true) + (f (true, false) + (f (true, true) + 0))) = _; constructive_ring
  refine ⟨tieRule t, t false false * t false false + t false true * t false true + t true false * t true false + t true true * t true true, ⟨?_, ?_, ?_⟩, fun p => by obtain ⟨_ | _, _ | _⟩ := p <;> rfl⟩
  · have sq : ∀ z : Int, 0 ≤ z * z := fun z => by rw [← Int.natAbs_mul_self]; exact Int.natCast_nonneg _
    have pos : 0 < t a b * t a b := by rw [← Int.natAbs_mul_self]; exact Int.natCast_pos.2 (Nat.mul_pos (Int.natAbs_pos.2 live) (Int.natAbs_pos.2 live))
    have h1 := sq (t false false); have h2 := sq (t false true); have h3 := sq (t true false); have h4 := sq (t true true)
    cases a <;> cases b <;> constructive_linarith
  · funext p r
    show (total fun s => tieRule t p s * tieRule t r s) = _ * unit r p
    rw [both]
    obtain ⟨_ | _, _ | _⟩ := p <;> obtain ⟨_ | _, _ | _⟩ := r <;> dsimp only [tieRule] <;> unfold unit <;> (first | rw [ite_eq_left rfl] | rw [ite_eq_right (by decide)]) <;> constructive_ring
  · funext p r
    show (total fun s => tieRule t s p * tieRule t s r) = _ * unit r p
    rw [both]
    obtain ⟨_ | _, _ | _⟩ := p <;> obtain ⟨_ | _, _ | _⟩ := r <;> dsimp only [tieRule] <;> unfold unit <;> (first | rw [ite_eq_left rfl] | rw [ite_eq_right (by decide)]) <;> constructive_ring

end SharedTimePath
