/-
  3.3.3.4.7 Undone far away, even here
  ====================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_7__undone-far-away-even-here/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  A. Whole-number tables over listed entries: `times`, `transpose`, and `Turn` (rows and columns at right angles and equally long).
  B. `undone_far_away`: swapping two rows of a turn is undone by a turn of its columns, up to scale.
  C. `even_here`: a log of two readings, the far one not behind the one here, tied by a turn. If its order never shows, only the table counts, and names don't matter, then every answer here has the same count.

  Known: the swap undone elsewhere is Zurek's (2003), its no-signalling form Barnum's (2003). See the page's Known vs new.
-/
import CausalComposition.Topics.Lean_3_3_3_4_4__OutsideTheFuture
import CausalComposition.Topics.Lean_3_3_3_4_6__AnyNumberOfSteps

namespace EvenHere

open WriteOrder HiddenOrderForcesAdding AnyNumberOfSteps

variable {A B C D σ : Type}

/-! ## A. Tables and turns -/

/-- The entries of an index, listed once each. -/
class Entries (A : Type) where
  list : List A
  once : list.Nodup
  all : ∀ a, a ∈ list

/-- The sum over all entries. -/
def total [Entries A] (f : A → Int) : Int := ((Entries.list : List A).map f).sum

theorem total_congr [Entries A] {f g : A → Int} (h : ∀ a, f a = g a) : total f = total g := congrArg total (funext h)

theorem total_times [Entries A] (c : Int) (f : A → Int) : total (fun a => c * f a) = c * total f := by
  unfold total; induction (Entries.list : List A) with
  | nil => exact (Int.mul_zero c).symm
  | cons a l ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, Int.mul_add]

theorem total_add [Entries A] (f g : A → Int) : total (fun a => f a + g a) = total f + total g := by
  unfold total; induction (Entries.list : List A) with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; constructive_ring

theorem total_swap [Entries A] [Entries B] (f : A → B → Int) : total (fun a => total (f a)) = total fun b => total fun a => f a b := by
  unfold total; induction (Entries.list : List A) with
  | nil => simp only [List.map_nil, List.sum_nil]; induction (Entries.list : List B) with
    | nil => rfl
    | cons b l ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; exact (total_add (f a) fun b => (l.map fun a => f a b).sum).symm

theorem sum_perm {l l' : List Int} (p : l.Perm l') : l.sum = l'.sum := by
  induction p with
  | nil => rfl
  | cons a _ ih => rw [List.sum_cons, List.sum_cons, ih]
  | swap a b l => simp only [List.sum_cons]; exact Int.add_left_comm ..
  | trans _ _ ih ih' => exact ih.trans ih'

/-- Going through the entries in another order gives the same sum. -/
theorem total_renamed [Entries A] {π : A → A} (back : ∀ a, π (π a) = a) (f : A → Int) : total (fun a => f (π a)) = total f := by
  have p : ((Entries.list : List A).map π).Perm Entries.list := OutsideTheFuture.same_members_perm
    (List.pairwise_map.2 (List.Pairwise.imp (fun h e => h ((back _).symm.trans ((congrArg π e).trans (back _)))) Entries.once)) Entries.once
    fun a => ⟨fun _ => Entries.all a, fun _ => List.mem_map.2 ⟨π a, Entries.all _, back a⟩⟩
  have := sum_perm (p.map f)
  rw [List.map_map] at this; exact this

/-- A whole-number table with rows A and columns B. -/
abbrev Tab (A B : Type) := A → B → Int

def times [Entries B] (M : Tab A B) (N : Tab B C) : Tab A C := fun a c => total fun b => M a b * N b c
def transpose (M : Tab A B) : Tab B A := fun b a => M a b
def scaled (q : Int) (M : Tab A B) : Tab A B := fun a b => q * M a b
/-- The table that does nothing: 1 on the diagonal. -/
def still [DecidableEq A] : Tab A A := fun a c => unit c a

theorem times_assoc [Entries B] [Entries C] (M : Tab A B) (N : Tab B C) (K : Tab C D) : times (times M N) K = times M (times N K) := funext fun a => funext fun d => by
  show total (fun c => total (fun b => M a b * N b c) * K c d) = total fun b => M a b * total fun c => N b c * K c d
  rw [total_congr fun c => (Int.mul_comm _ _).trans (total_times _ _).symm, total_swap]
  exact total_congr fun b => ((total_times _ _).symm.trans (total_congr fun c => by constructive_ring)).symm

theorem transpose_times [Entries B] (M : Tab A B) (N : Tab B C) : transpose (times M N) = times (transpose N) (transpose M) := funext fun _ => funext fun _ => total_congr fun _ => Int.mul_comm ..

theorem times_scaled [Entries B] (q : Int) (M : Tab A B) (N : Tab B C) : times (scaled q M) N = scaled q (times M N) :=
  funext fun _ => funext fun _ => (total_congr fun _ => Int.mul_assoc ..).trans (total_times ..)

theorem unit_comm [DecidableEq A] (a c : A) : unit a c = unit c a := by
  unfold unit; by_cases h : a = c
  · rw [h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem times_still [Entries B] [DecidableEq B] (M : Tab A B) : times M still = M := funext fun a => funext fun c =>
  (total_congr fun b => by show M a b * unit c b = M a b * unit b c; rw [unit_comm]).trans
    ((units_give_back (M a) c Entries.list Entries.once).trans (ite_eq_left (Entries.all c)))

theorem transpose_still [DecidableEq A] : transpose (still : Tab A A) = still := funext fun a => funext fun c => unit_comm a c

theorem still_times [Entries A] [DecidableEq A] (M : Tab A B) : times still M = M := by
  have := congrArg transpose (times_still (transpose M)); rwa [transpose_times, transpose_still] at this

/-- **A turn, up to scale:** the rows are at right angles to each other and all have squared length q, and so have the columns. -/
structure Turn [Entries A] [Entries B] [DecidableEq A] [DecidableEq B] (M : Tab A B) (q : Int) : Prop where
  positive : 0 < q
  rows : times M (transpose M) = scaled q still
  columns : times (transpose M) M = scaled q still

variable [Entries A] [Entries B] [DecidableEq A] [DecidableEq B]

theorem Turn.transpose {M : Tab A B} {q : Int} (h : Turn M q) : Turn (transpose M) q := ⟨h.positive, h.columns, h.rows⟩

omit [Entries A] [Entries B] [DecidableEq A] [DecidableEq B] in
theorem scaled_scaled (p q : Int) (M : Tab A B) : scaled p (scaled q M) = scaled (p * q) M := funext fun _ => funext fun _ => (Int.mul_assoc ..).symm

theorem Turn.times [Entries C] [DecidableEq C] {M : Tab A B} {N : Tab B C} {p q : Int} (hM : Turn M p) (hN : Turn N q) : Turn (times M N) (q * p) := by
  have half : ∀ {A B C : Type} [Entries A] [Entries B] [Entries C] [DecidableEq A] [DecidableEq B] [DecidableEq C] {M : Tab A B} {N : Tab B C} {p q : Int}, Turn M p → Turn N q →
      EvenHere.times (EvenHere.times M N) (EvenHere.transpose (EvenHere.times M N)) = scaled (q * p) still := fun {_ _ _ _ _ _ _ _ _ M N p q} hM hN => by
    rw [transpose_times, times_assoc, ← times_assoc N, hN.rows, times_scaled, still_times, ← scaled_scaled, ← hM.rows]
    exact funext fun _ => funext fun _ => (total_congr fun _ => by unfold scaled; constructive_ring).trans (total_times ..)
  refine ⟨Int.mul_pos hN.positive hM.positive, half hM hN, ?_⟩
  have := half hN.transpose hM.transpose
  rw [← transpose_times] at this; rw [Int.mul_comm]; exact this

theorem still_turns : Turn (still : Tab A A) 1 := by
  have h : times still (transpose still) = scaled 1 (still : Tab A A) := by rw [transpose_still, still_times]; exact funext fun _ => funext fun _ => (Int.one_mul _).symm
  exact ⟨by decide, h, by rw [transpose_still] at h ⊢; exact h⟩

/-- The table with its rows renamed. -/
def renamed (π : A → A) (M : Tab A B) : Tab A B := fun a => M (π a)

omit [Entries A] in
theorem unit_renamed {π : A → A} (back : ∀ a, π (π a) = a) (a c : A) : unit (π c) (π a) = unit c a := by
  unfold unit; by_cases e : a = c
  · rw [e, ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right e, ite_eq_right fun e' => e (by rw [← back a, e', back])]

theorem Turn.renamed {π : A → A} (back : ∀ a, π (π a) = a) {M : Tab A B} {q : Int} (h : Turn M q) : Turn (renamed π M) q := by
  refine ⟨h.positive, funext fun a => funext fun c => (congrFun (congrFun h.rows (π a)) (π c)).trans (congrArg (q * ·) (unit_renamed back a c)), ?_⟩
  rw [← h.columns]; exact funext fun b => funext fun d => total_renamed back fun a => M a b * M a d

/-! ## B. A swap here is undone there -/

/-- **Undone far away.** Let u be a turn and v the same table with its rows renamed. The far turn f = uᵀ·v is a true turn, and v·fᵀ is u again, up to scale. Shape: the picture is relabelled on one side and turned back on the other. -/
theorem undone_far_away {π : A → A} (back : ∀ a, π (π a) = a) {u : Tab A B} {q : Int} (h : Turn u q) :
    Turn (times (transpose u) (renamed π u)) (q * q) ∧ times (renamed π u) (transpose (times (transpose u) (renamed π u))) = scaled q u :=
  ⟨h.transpose.times (h.renamed back), by
    rw [transpose_times, ← times_assoc]; show times (times (renamed π u) (transpose (renamed π u))) u = _
    rw [(h.renamed back).rows, times_scaled, still_times]⟩

/-! ## C. The log of the two readings -/

/-- A setting is a turn. -/
abbrev Setting (A : Type) [Entries A] [DecidableEq A] := { g : Tab A A // ∃ q, Turn g q }

/-- What is written at the two places so far: a setting and an answer at each, or nothing yet. -/
abbrev Written (A B : Type) [Entries A] [Entries B] [DecidableEq A] [DecidableEq B] := Option (Setting A × A) × Option (Setting B × B)

/-- Both events, in an order that `before` allows. -/
def Allowed (before : Step → Step → Prop) (l : List Step) : Prop := l.Perm [.here, .there] ∧ Legal before l

/-- **Two tied places and the log of their readings.** The table that ties them; the settings that may be chosen (a finite list of runs can't serve every turn there is); which event is before which; a clock that picks an allowed write order for each two settings;
and the two answers, each of which may use the start, its own setting and whatever is already written at the other place. -/
structure TiedLog (σ A B : Type) [Entries A] [Entries B] [DecidableEq A] [DecidableEq B] where
  tie : Tab A B
  menu : Setting A → Prop
  farMenu : Setting B → Prop
  before : Step → Step → Prop
  clock : Setting A → Setting B → List Step
  allowed : ∀ g f, Allowed before (clock g f)
  answer : σ → Setting A → Option (Setting B × B) → A
  farAnswer : σ → Setting B → Option (Setting A × A) → B

/-- One event is written. -/
def TiedLog.write (r : TiedLog σ A B) (g : Setting A) (f : Setting B) (s : σ) (log : Written A B) : Step → Written A B
  | .here => (some (g, r.answer s g log.2), log.2)
  | .there => (log.1, some (f, r.farAnswer s f log.1))

/-- Does the log answer yes to a question about the two answers? Nothing written, no yes. -/
def says (ask : A → B → Bool) (log : Written A B) : Bool := log.1.any fun a => log.2.any fun b => ask a.2 b.2

/-- In how many of the runs the two answers get a yes, when the events are written in the order l. -/
def TiedLog.countIn (r : TiedLog σ A B) (runs : List σ) (l : List Step) (g : Setting A) (f : Setting B) (ask : A → B → Bool) : Nat := runs.countP fun s => says ask (l.foldl (r.write g f s) (none, none))

/-- The same in the order the clock picks. -/
def TiedLog.count (r : TiedLog σ A B) (runs : List σ) (g : Setting A) (f : Setting B) (ask : A → B → Bool) : Nat := r.countIn runs (r.clock g f) g f ask

/-- The table at two settings: g here and f far away turn the tie t into g · t · fᵀ. -/
def TiedLog.table (r : TiedLog σ A B) (g : Setting A) (f : Setting B) : Tab A B := times (times g.1 r.tie) (transpose f.1)

/-- Given 1. The order never shows: at any two settings, two allowed orders give every question the same count. -/
def TiedLog.OrderNeverShows (r : TiedLog σ A B) (runs : List σ) : Prop :=
  ∀ g f l l', r.menu g → r.farMenu f → Allowed r.before l → Allowed r.before l' → ∀ ask, r.countIn runs l g f ask = r.countIn runs l' g f ask

/-- Given 2. Only the table counts: where two logs show the same table, up to its scale, every question has the same count. The second log may cut the same places in two another way, so `cut` says where each pair of answers of the first stands in the second. -/
def OnlyTheTableCounts [Entries C] [Entries D] [DecidableEq C] [DecidableEq D] (r : TiedLog σ A B) (r' : TiedLog σ C D) (cut : A → B → C × D) (runs : List σ) : Prop :=
  ∀ g f g' f' m n, r.menu g → r.farMenu f → r'.menu g' → r'.farMenu f' → 0 < m → 0 < n → (∀ a b, m * r.table g f a b = n * r'.table g' f' (cut a b).1 (cut a b).2) →
    ∀ ask, r.count runs g f (fun a b => ask (cut a b).1 (cut a b).2) = r'.count runs g' f' ask

/-- The entries i and j, exchanged. -/
def exchange (i j a : A) : A := if a = i then j else if a = j then i else a

omit [Entries A] in
theorem exchange_back (i j a : A) : exchange i j (exchange i j a) = a := by
  unfold exchange
  by_cases h : a = i
  · rw [ite_eq_left h]
    by_cases e : j = i
    · rw [ite_eq_left e, h, e]
    · rw [ite_eq_right e, ite_eq_left rfl, h]
  · rw [ite_eq_right h]
    by_cases e : a = j
    · rw [ite_eq_left e, ite_eq_left rfl, e]
    · rw [ite_eq_right e, ite_eq_right h, ite_eq_right e]

/-- The setting g with its rows i and j exchanged. -/
def Setting.exchange (i j : A) (g : Setting A) : Setting A := ⟨renamed (EvenHere.exchange i j) g.1, g.2.elim fun q h => ⟨q, h.renamed (exchange_back i j)⟩⟩

/-- No turn at all. -/
def rest : Setting B := ⟨still, 1, still_turns⟩

/-- Given 3. Names don't matter: with two rows of the setting here exchanged, the two answers exchange their counts. -/
def TiedLog.NamesDontMatter (r : TiedLog σ A B) (runs : List σ) : Prop :=
  ∀ g f i j, r.menu g → r.farMenu f → r.count runs (g.exchange i j) f (fun a _ => decide (a = i)) = r.count runs g f fun a _ => decide (a = j)

/-- In how many of the runs the reading here, written first, gives a. -/
def TiedLog.first (r : TiedLog σ A B) (runs : List σ) (g : Setting A) (a : A) : Nat := runs.countP fun s => decide (r.answer s g none = a)

/-- **The far setting never shows.** Plain words: written first, the answer here can't know what is chosen far away; and if the order never shows, neither does it in any other order.
Formal: if the far event isn't before the one here, a question P about the answer here has the count it has when the reading here is written first, whatever f is. With P saying "the answer is a", that is `first g a`. -/
theorem TiedLog.far_never_shows {r : TiedLog σ A B} (free : ¬ r.before .there .here) {runs : List σ} (hidden : r.OrderNeverShows runs) {g : Setting A} {f : Setting B} (hg : r.menu g) (hf : r.farMenu f) (P : A → Bool) :
    r.count runs g f (fun a _ => P a) = runs.countP fun s => P (r.answer s g none) :=
  hidden g f _ [.here, .there] hg hf (r.allowed g f) ⟨.refl _, .cons (fun z hz => by rw [List.mem_singleton.1 hz]; exact free) (.cons (fun _ h => by cases h) .nil)⟩ fun a _ => P a

/-- The same from the other end: if the event here isn't before the far one, the setting here never shows far away. -/
theorem TiedLog.near_never_shows {r : TiedLog σ A B} (free : ¬ r.before .here .there) {runs : List σ} (hidden : r.OrderNeverShows runs) {g : Setting A} {f : Setting B} (hg : r.menu g) (hf : r.farMenu f) (Q : B → Bool) :
    r.count runs g f (fun _ b => Q b) = runs.countP fun s => Q (r.farAnswer s f none) :=
  hidden g f _ [.there, .here] hg hf (r.allowed g f) ⟨.swap .., .cons (fun z hz => by rw [List.mem_singleton.1 hz]; exact free) (.cons (fun _ h => by cases h) .nil)⟩ fun _ b => Q b

/-- **Undone there, equal here.** Plain words: if some far turn undoes the exchange of two answers here, the two have the same count.
Shape: a die that looks the same after two faces trade places.
Formal: under givens 1 to 3, with undo a far setting whose table at g with i and j exchanged is the table at g, up to scale. -/
theorem TiedLog.undone_there_equal_here {r : TiedLog σ A B} (free : ¬ r.before .there .here) {runs : List σ} (hidden : r.OrderNeverShows runs) (table : OnlyTheTableCounts r r Prod.mk runs) (names : r.NamesDontMatter runs)
    {g : Setting A} {i j : A} (hg : r.menu g) (hx : r.menu (g.exchange i j)) {undo : Setting B} (hu : r.farMenu undo) (hr : r.farMenu rest) {n : Int} (pos : 0 < n)
    (undone : r.table (g.exchange i j) undo = scaled n (r.table g rest)) : r.first runs g i = r.first runs g j := by
  have back := table (g.exchange i j) undo g rest 1 n hx hu hg hr (by decide) pos (fun a b => (Int.one_mul _).trans (congrFun (congrFun undone a) b)) fun x _ => decide (x = i)
  rw [far_never_shows free hidden hg hr fun x => decide (x = i)] at back
  exact back.symm.trans ((names g undo i j hg hu).trans (far_never_shows free hidden hg hu fun x => decide (x = j)))

/-- Every run gives one answer, so counting the runs whose answer has a property is adding up the counts of the answers that have it. -/
theorem counts_fill (x : σ → A) (P : A → Prop) [DecidablePred P] (runs : List σ) : ((Entries.list : List A).map fun a => if P a then runs.countP fun s => decide (x s = a) else 0).sum = runs.countP fun s => decide (P (x s)) := by
  have one : ∀ (b : A) (l : List A), l.Nodup → ∀ c : A → Nat, (l.map fun a => if P a then c a + (if decide (b = a) = true then 1 else 0) else 0).sum = (l.map fun a => if P a then c a else 0).sum + if b ∈ l ∧ P b then 1 else 0 := by
    intro b l; induction l with
    | nil => intro _ _; rw [ite_eq_right fun h => nomatch h.1]; rfl
    | cons a l ih =>
      intro once c
      obtain ⟨na, once⟩ := List.nodup_cons.1 once
      rw [List.map_cons, List.sum_cons, ih once c, List.map_cons, List.sum_cons]
      by_cases e : b = a
      · subst e
        rw [show (if b ∈ l ∧ P b then 1 else 0) = 0 from ite_eq_right fun h => na h.1, Nat.add_zero]
        by_cases p : P b
        · rw [ite_eq_left p, ite_eq_left p, ite_eq_left (decide_eq_true rfl), ite_eq_left ⟨List.mem_cons_self .., p⟩]; exact Nat.add_right_comm ..
        · rw [ite_eq_right p, ite_eq_right p, ite_eq_right fun h => p h.2]; exact (Nat.zero_add _).trans (Nat.zero_add _).symm
      · rw [ite_eq_right (fun h => e (of_decide_eq_true h)), Nat.add_zero, Nat.add_assoc]
        congr 2
        by_cases m : b ∈ l ∧ P b
        · rw [ite_eq_left m, ite_eq_left ⟨List.mem_cons_of_mem _ m.1, m.2⟩]
        · rw [ite_eq_right m, ite_eq_right fun h => (List.mem_cons.1 h.1).elim e fun k => m ⟨k, h.2⟩]
  induction runs with
  | nil => induction (Entries.list : List A) with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.sum_cons, ih, List.countP_nil, ite_self]; rfl
  | cons s runs ih =>
    simp only [List.countP_cons]
    rw [one (x s) _ Entries.once, ih]
    congr 1
    by_cases p : P (x s)
    · rw [ite_eq_left ⟨Entries.all _, p⟩, ite_eq_left (decide_eq_true p)]
    · rw [ite_eq_right fun h => p h.2, ite_eq_right fun h => p (of_decide_eq_true h)]

/-- The counts of all answers add up to the runs. -/
theorem counts_total (x : σ → A) (runs : List σ) : ((Entries.list : List A).map fun a => runs.countP fun s => decide (x s = a)).sum = runs.length := by
  have h := counts_fill x (fun _ => True) runs
  simp only [ite_eq_left True.intro] at h
  rw [h]; clear h
  induction runs with
  | nil => rfl
  | cons s l ih => rw [List.countP_cons, ih]; rfl

/-- The far turn that undoes an exchange of rows i and j of g · t, where t is a turn. -/
def undo {t : Tab A B} (tied : ∃ q, Turn t q) (g : Setting A) (i j : A) : Setting B :=
  ⟨times (transpose (times g.1 t)) (renamed (EvenHere.exchange i j) (times g.1 t)), tied.elim fun _ h => g.2.elim fun _ k => ⟨_, (undone_far_away (exchange_back i j) (k.times h)).1⟩⟩

/-- The menus hold what the argument uses: here, the exchanges of whatever is on the menu; far away, no turn, and the turns that undo those exchanges. -/
structure TiedLog.Enough (r : TiedLog σ A B) (tied : ∃ q, Turn r.tie q) : Prop where
  exchanges : ∀ g i j, r.menu g → r.menu (g.exchange i j)
  undoes : ∀ g i j, r.menu g → r.farMenu (undo tied g i j)
  rests : r.farMenu rest

/-- **Undone far away, even here.**
Plain words: two far-apart readings of an evenly tied pair. Exchange two answers here: a turn far away puts the table back as it was. If only the table counts, the counts are then as before; if names don't matter, the two answers have traded their counts;
and if the write order never shows, the far turn changed nothing here. So the two counts were equal all along, for any two answers.
Shape: a die that looks the same after any two faces trade places.
Formal: the tie a turn, `before` not putting the far event behind this one. Under givens 1 to 3, N · count(a) = number of runs, for every answer a here and all settings g, f on the menus, where N is the number of answers. -/
theorem even_here {r : TiedLog σ A B} (free : ¬ r.before .there .here) (tied : ∃ q, Turn r.tie q) (enough : r.Enough tied) {runs : List σ} (hidden : r.OrderNeverShows runs)
    (table : OnlyTheTableCounts r r Prod.mk runs) (names : r.NamesDontMatter runs) {g : Setting A} {f : Setting B} (hg : r.menu g) (hf : r.farMenu f) (a : A) :
    (Entries.list : List A).length * r.count runs g f (fun x _ => decide (x = a)) = runs.length := by
  have same : ∀ i j, r.first runs g i = r.first runs g j := fun i j => by
    obtain ⟨p, turn⟩ := g.2
    obtain ⟨q, tie⟩ := id tied
    have u := turn.times tie
    refine TiedLog.undone_there_equal_here free hidden table names hg (enough.exchanges g i j hg) (enough.undoes g i j hg) enough.rests u.positive ?_
    show times (renamed (exchange i j) (times g.1 r.tie)) (transpose (times (transpose (times g.1 r.tie)) (renamed (exchange i j) (times g.1 r.tie)))) = scaled _ (times (times g.1 r.tie) (transpose still))
    rw [(undone_far_away (exchange_back i j) u).2, transpose_still, times_still]
  rw [TiedLog.far_never_shows free hidden hg hf fun x => decide (x = a), ← counts_total (fun s => r.answer s g none) runs]
  have flat : ∀ (l : List A) (c : A → Nat) (n : Nat), (∀ b, c b = n) → (l.map c).sum = l.length * n := fun l c n h => by
    induction l with
    | nil => exact (Nat.zero_mul n).symm
    | cons b l ih => rw [List.map_cons, List.sum_cons, ih, h, List.length_cons, Nat.succ_mul, Nat.add_comm]
  exact (flat _ _ (r.first runs g a) fun b => same b a).symm

end EvenHere
