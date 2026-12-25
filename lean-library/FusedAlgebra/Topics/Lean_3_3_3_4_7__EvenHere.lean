/-
  3.3.3.4.7 Undone far away, even here
  ====================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_7__undone-far-away-even-here/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  A. Whole-number tables over listed entries: `times`, `flip`, and `Turn` (rows and columns at right angles and equally long).
  B. `undone_far_away`: swapping two rows of a turn is undone by a turn of its columns, up to scale.
  C. `even_here`: a log of two readings, the far one not behind the one here, tied by a turn. If its order never shows, only the table counts, and names don't matter, then every answer here has the same count.

  Known: the swap undone elsewhere is Zurek's (2003), its no-signalling form Barnum's (2003). See the page's Known vs new.
-/
import FusedAlgebra.Topics.Lean_3_3_3_4_4__OutsideTheFuture
import FusedAlgebra.Topics.Lean_3_3_3_4_6__AnyNumberOfSteps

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

theorem total_swap [Entries A] [Entries B] (f : A → B → Int) : total (fun a => total (f a)) = total fun b => total fun a => f a b := by
  have add : ∀ (l : List B) (f g : B → Int), (l.map fun b => f b + g b).sum = (l.map f).sum + (l.map g).sum := fun l f g => by
    induction l with
    | nil => rfl
    | cons b l ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; constructive_ring
  unfold total; induction (Entries.list : List A) with
  | nil => simp only [List.map_nil, List.sum_nil]; induction (Entries.list : List B) with
    | nil => rfl
    | cons b l ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; rw [ih, ← add]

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
def flip (M : Tab A B) : Tab B A := fun b a => M a b
def scaled (q : Int) (M : Tab A B) : Tab A B := fun a b => q * M a b
/-- The table that does nothing: 1 on the diagonal. -/
def still [DecidableEq A] : Tab A A := fun a c => unit c a

theorem times_assoc [Entries B] [Entries C] (M : Tab A B) (N : Tab B C) (K : Tab C D) : times (times M N) K = times M (times N K) := funext fun a => funext fun d => by
  show total (fun c => total (fun b => M a b * N b c) * K c d) = total fun b => M a b * total fun c => N b c * K c d
  rw [total_congr fun c => (Int.mul_comm _ _).trans (total_times _ _).symm, total_swap]
  exact total_congr fun b => ((total_times _ _).symm.trans (total_congr fun c => by constructive_ring)).symm

theorem flip_times [Entries B] (M : Tab A B) (N : Tab B C) : flip (times M N) = times (flip N) (flip M) := funext fun _ => funext fun _ => total_congr fun _ => Int.mul_comm ..

theorem times_scaled [Entries B] (q : Int) (M : Tab A B) (N : Tab B C) : times (scaled q M) N = scaled q (times M N) :=
  funext fun _ => funext fun _ => (total_congr fun _ => Int.mul_assoc ..).trans (total_times ..)

theorem unit_comm [DecidableEq A] (a c : A) : unit a c = unit c a := by
  unfold unit; by_cases h : a = c
  · rw [h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem times_still [Entries B] [DecidableEq B] (M : Tab A B) : times M still = M := funext fun a => funext fun c =>
  (total_congr fun b => by show M a b * unit c b = M a b * unit b c; rw [unit_comm]).trans
    ((units_give_back (M a) c Entries.list Entries.once).trans (ite_eq_left (Entries.all c)))

theorem flip_still [DecidableEq A] : flip (still : Tab A A) = still := funext fun a => funext fun c => unit_comm a c

theorem still_times [Entries A] [DecidableEq A] (M : Tab A B) : times still M = M := by
  have := congrArg flip (times_still (flip M)); rwa [flip_times, flip_still] at this

/-- **A turn, up to scale:** the rows are at right angles to each other and all have squared length q, and so have the columns. -/
structure Turn [Entries A] [Entries B] [DecidableEq A] [DecidableEq B] (M : Tab A B) (q : Int) : Prop where
  positive : 0 < q
  rows : times M (flip M) = scaled q still
  columns : times (flip M) M = scaled q still

variable [Entries A] [Entries B] [DecidableEq A] [DecidableEq B]

theorem Turn.flip {M : Tab A B} {q : Int} (h : Turn M q) : Turn (flip M) q := ⟨h.positive, h.columns, h.rows⟩

omit [Entries A] [Entries B] [DecidableEq A] [DecidableEq B] in
theorem scaled_scaled (p q : Int) (M : Tab A B) : scaled p (scaled q M) = scaled (p * q) M := funext fun _ => funext fun _ => (Int.mul_assoc ..).symm

theorem Turn.times [Entries C] [DecidableEq C] {M : Tab A B} {N : Tab B C} {p q : Int} (hM : Turn M p) (hN : Turn N q) : Turn (times M N) (q * p) := by
  have half : ∀ {A B C : Type} [Entries A] [Entries B] [Entries C] [DecidableEq A] [DecidableEq B] [DecidableEq C] {M : Tab A B} {N : Tab B C} {p q : Int}, Turn M p → Turn N q →
      EvenHere.times (EvenHere.times M N) (EvenHere.flip (EvenHere.times M N)) = scaled (q * p) still := fun {_ _ _ _ _ _ _ _ _ M N p q} hM hN => by
    rw [flip_times, times_assoc, ← times_assoc N, hN.rows, times_scaled, still_times, ← scaled_scaled, ← hM.rows]
    exact funext fun _ => funext fun _ => (total_congr fun _ => by unfold scaled; constructive_ring).trans (total_times ..)
  refine ⟨Int.mul_pos hN.positive hM.positive, half hM hN, ?_⟩
  have := half hN.flip hM.flip
  rw [← flip_times] at this; rw [Int.mul_comm]; exact this

theorem still_turns : Turn (still : Tab A A) 1 := by
  have h : times still (flip still) = scaled 1 (still : Tab A A) := by rw [flip_still, still_times]; exact funext fun _ => funext fun _ => (Int.one_mul _).symm
  exact ⟨by decide, h, by rw [flip_still] at h ⊢; exact h⟩

/-- The table with its rows renamed. -/
def renamed (π : A → A) (M : Tab A B) : Tab A B := fun a => M (π a)

theorem Turn.renamed {π : A → A} (back : ∀ a, π (π a) = a) {M : Tab A B} {q : Int} (h : Turn M q) : Turn (renamed π M) q := by
  refine ⟨h.positive, funext fun a => funext fun c => (congrFun (congrFun h.rows (π a)) (π c)).trans (congrArg (q * ·) ?_), ?_⟩
  · show unit (π c) (π a) = unit c a
    unfold unit; by_cases e : a = c
    · rw [e, ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right e, ite_eq_right fun e' => e (by rw [← back a, e', back])]
  · rw [← h.columns]; exact funext fun b => funext fun d => total_renamed back fun a => M a b * M a d

/-! ## B. A swap here is undone there -/

/-- **Undone far away.** Let u be a turn and v the same table with its rows renamed. The far turn f = uᵀ·v is a true turn, and v·fᵀ is u again, up to scale. Shape: the picture is relabelled on one side and turned back on the other. -/
theorem undone_far_away {π : A → A} (back : ∀ a, π (π a) = a) {u : Tab A B} {q : Int} (h : Turn u q) :
    Turn (times (flip u) (renamed π u)) (q * q) ∧ times (renamed π u) (flip (times (flip u) (renamed π u))) = scaled q u :=
  ⟨h.flip.times (h.renamed back), by
    rw [flip_times, ← times_assoc]; show times (times (renamed π u) (flip (renamed π u))) u = _
    rw [(h.renamed back).rows, times_scaled, still_times]⟩

/-! ## C. The log of the two readings -/

/-- What is written at the two places so far: a setting and an answer at each, or nothing yet. -/
abbrev Written (G F A B : Type) := Option (G × A) × Option (F × B)

/-- **A writer of the two readings:** each answer may use the start, its own setting and whatever is already written at the other place. -/
structure Writer (σ G F A B : Type) where
  here : σ → G → Option (F × B) → A
  there : σ → F → Option (G × A) → B

variable {G F : Type}

/-- One event is written. -/
def Writer.write (w : Writer σ G F A B) (g : G) (f : F) (s : σ) (rec : Written G F A B) (e : Step) : Written G F A B :=
  match e with
  | .here => (some (g, w.here s g rec.2), rec.2)
  | .there => (rec.1, some (f, w.there s f rec.1))

/-- The two answers once the events of l are written. -/
def Writer.answers (w : Writer σ G F A B) (g : G) (f : F) (l : List Step) (s : σ) : Option A × Option B :=
  let done := l.foldl (w.write g f s) (none, none); (done.1.map Prod.snd, done.2.map Prod.snd)

/-- In how many of the runs the two answers get a yes to the question. -/
def Writer.count (w : Writer σ G F A B) (runs : List σ) (g : G) (f : F) (l : List Step) (ask : Option A × Option B → Bool) : Nat := runs.countP fun s => ask (w.answers g f l s)

/-- Both events, in an order that `before` allows. -/
def Allowed (before : Step → Step → Prop) (l : List Step) : Prop := l.Perm [.here, .there] ∧ Legal before l

/-- A setting is a turn. -/
abbrev Setting (A : Type) [Entries A] [DecidableEq A] := { g : Tab A A // ∃ q, Turn g q }

/-- The settings that may be chosen at the two places. The theorem needs only a few, so that a finite list of runs can serve them all. -/
structure Menu (A B : Type) [Entries A] [Entries B] [DecidableEq A] [DecidableEq B] where
  here : Setting A → Prop
  there : Setting B → Prop

/-- Given 1. The order never shows: at any two settings, two allowed orders give every question the same count. -/
def OrderNeverShows (menu : Menu A B) (before : Step → Step → Prop) (w : Writer σ (Setting A) (Setting B) A B) (runs : List σ) : Prop :=
  ∀ g f l l', menu.here g → menu.there f → Allowed before l → Allowed before l' → ∀ ask, w.count runs g f l ask = w.count runs g f l' ask

/-- The table at two settings: g here and f far away turn t into g · t · fᵀ. -/
def at_ (t : Tab A B) (g : Setting A) (f : Setting B) : Tab A B := times (times g.1 t) (flip f.1)

/-- Given 2. Only the table counts: settings that make the same table, up to its scale, get the same counts, each in the order the clock picks for them. -/
def OnlyTheTableCounts (menu : Menu A B) (t : Tab A B) (clock : Setting A → Setting B → List Step) (w : Writer σ (Setting A) (Setting B) A B) (runs : List σ) : Prop :=
  ∀ g f g' f' m n, menu.here g → menu.there f → menu.here g' → menu.there f' → 0 < m → 0 < n → scaled m (at_ t g f) = scaled n (at_ t g' f') → ∀ ask, w.count runs g f (clock g f) ask = w.count runs g' f' (clock g' f') ask

/-- The answers i and j, exchanged. -/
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

/-- The far turn that undoes an exchange of rows i and j of g · t. -/
def undo {t : Tab A B} (tied : ∃ q, Turn t q) (g : Setting A) (i j : A) : Setting B :=
  ⟨times (flip (times g.1 t)) (renamed (EvenHere.exchange i j) (times g.1 t)), tied.elim fun _ h => g.2.elim fun _ k => ⟨_, (undone_far_away (exchange_back i j) (k.times h)).1⟩⟩

/-- No turn at all. -/
def rest : Setting B := ⟨still, 1, still_turns⟩

/-- The menu holds what the argument uses: here, the exchanges of whatever it holds; far away, no turn and the turns that undo those exchanges. -/
structure Menu.Enough (menu : Menu A B) {t : Tab A B} (tied : ∃ q, Turn t q) : Prop where
  exchanges : ∀ g i j, menu.here g → menu.here (g.exchange i j)
  undoes : ∀ g i j, menu.here g → menu.there (undo tied g i j)
  rests : menu.there rest

/-- Given 3. Names don't matter: with two rows of the setting here exchanged, the two answers exchange their counts. -/
def NamesDontMatter (menu : Menu A B) (clock : Setting A → Setting B → List Step) (w : Writer σ (Setting A) (Setting B) A B) (runs : List σ) : Prop :=
  ∀ g f i j a, menu.here g → menu.there f → w.count runs (g.exchange i j) f (clock (g.exchange i j) f) (fun x => decide (x.1 = some a)) = w.count runs g f (clock g f) fun x => decide (x.1 = some (exchange i j a))

/-- Every run gives some answer, so the counts of the answers add up to the runs. -/
theorem counts_fill (x : σ → A) (runs : List σ) : ((Entries.list : List A).map fun a => runs.countP fun s => decide (some (x s) = some a)).sum = runs.length := by
  have one : ∀ (b : A) (l : List A), l.Nodup → ∀ c : A → Nat, (l.map fun a => c a + if decide (some b = some a) = true then 1 else 0).sum = (l.map c).sum + if b ∈ l then 1 else 0 := by
    intro b l; induction l with
    | nil => intro _ _; rfl
    | cons a l ih =>
      intro once c
      obtain ⟨na, once⟩ := List.nodup_cons.1 once
      rw [List.map_cons, List.sum_cons, ih once c, List.map_cons, List.sum_cons]
      by_cases e : b = a
      · rw [e, ite_eq_left (decide_eq_true rfl), ite_eq_right na, ite_eq_left (List.mem_cons_self ..)]; exact Nat.add_right_comm ..
      · rw [ite_eq_right (fun h => e (Option.some.inj (of_decide_eq_true h))), Nat.add_zero, Nat.add_assoc]
        congr 2
        by_cases m : b ∈ l
        · rw [ite_eq_left m, ite_eq_left (List.mem_cons_of_mem _ m)]
        · rw [ite_eq_right m, ite_eq_right fun h => (List.mem_cons.1 h).elim e m]
  induction runs with
  | nil => induction (Entries.list : List A) with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.sum_cons, ih]; rfl
  | cons s runs ih =>
    simp only [List.countP_cons]
    rw [one (x s) _ Entries.once, ih, ite_eq_left (Entries.all _), List.length_cons]

/-- **Undone far away, even here.**
Plain words: two far-apart readings of an evenly tied pair. Exchange two answers here: a turn far away puts the table back as it was. If only the table counts, the counts are then as before; if names don't matter, the two answers have traded their counts;
and if the write order never shows, the far turn changed nothing here. So the two counts were equal all along, for any two answers.
Shape: a die that looks the same after any two faces trade places.
Formal: t a turn, `before` not putting the far event behind this one, `clock` picking an allowed order for each two settings, `menu` any set of settings with the few that are used. Under givens 1 to 3, N · count(a) = number of runs, for every answer a here and all settings g, f of the menu, where N is the number of answers. -/
theorem even_here {before : Step → Step → Prop} (free : ¬ before .there .here) {t : Tab A B} (tied : ∃ q, Turn t q) {menu : Menu A B} (enough : menu.Enough tied)
    {clock : Setting A → Setting B → List Step} (allowed : ∀ g f, Allowed before (clock g f)) {w : Writer σ (Setting A) (Setting B) A B} {runs : List σ} (hidden : OrderNeverShows menu before w runs)
    (table : OnlyTheTableCounts menu t clock w runs) (names : NamesDontMatter menu clock w runs) {g : Setting A} {f : Setting B} (hg : menu.here g) (hf : menu.there f) (a : A) :
    (Entries.list : List A).length * w.count runs g f (clock g f) (fun x => decide (x.1 = some a)) = runs.length := by
  -- written first, the answer here can't know the far setting
  have two : ∀ {x y}, ¬ before y x → Legal before [x, y] := fun h => .cons (fun z hz => by rw [List.mem_singleton.1 hz]; exact h) (.cons (fun _ h => by cases h) .nil)
  have blind : ∀ {g f}, menu.here g → menu.there f → ∀ a, w.count runs g f (clock g f) (fun x => decide (x.1 = some a)) = runs.countP fun s => decide (some (w.here s g none) = some a) :=
    fun {g f} hg hf a => hidden g f _ [.here, .there] hg hf (allowed g f) ⟨.refl _, two free⟩ fun x => decide (x.1 = some a)
  -- any two answers have the same count
  have same : ∀ i j, (runs.countP fun s => decide (some (w.here s g none) = some i)) = runs.countP fun s => decide (some (w.here s g none) = some j) := fun i j => by
    obtain ⟨p, turn⟩ := g.2
    obtain ⟨q, tie⟩ := tied
    have u := turn.times tie
    have put_back : scaled 1 (at_ t (g.exchange i j) (undo ⟨q, tie⟩ g i j)) = scaled (q * p) (at_ t g rest) := by
      show scaled 1 (times (renamed (exchange i j) (times g.1 t)) (flip (times (flip (times g.1 t)) (renamed (exchange i j) (times g.1 t))))) = scaled _ (times (times g.1 t) (flip still))
      rw [(undone_far_away (exchange_back i j) u).2, scaled_scaled, Int.one_mul, flip_still, times_still]
    have hx := enough.exchanges g i j hg
    have hu := enough.undoes g i j hg
    have e1 := table _ _ _ _ 1 _ hx hu hg enough.rests (by decide) u.positive put_back fun x => decide (x.1 = some i)
    have e2 := names g _ i j i hg hu
    rw [show exchange i j i = j from ite_eq_left rfl, blind hg hu] at e2
    rw [blind hg enough.rests] at e1
    exact e1.symm.trans e2
  rw [blind hg hf, ← counts_fill (fun s => w.here s g none) runs]
  have flat : ∀ (l : List A) (c : A → Nat) (n : Nat), (∀ b, c b = n) → (l.map c).sum = l.length * n := fun l c n h => by
    induction l with
    | nil => exact (Nat.zero_mul n).symm
    | cons b l ih => rw [List.map_cons, List.sum_cons, ih, h, List.length_cons, Nat.succ_mul, Nat.add_comm]
  exact (flat _ _ _ fun b => same b a).symm

end EvenHere
