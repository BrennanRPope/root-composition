/-
  FusedAlgebra.Topics.Lean_0_2_6__ConstantForceCurves: curves with a rate and an area, built (tree 0.2.6)

  `Lean_0_2_6__DecrementPaths` proves its three theorems for any ring of curves that carries a rate and an area. This file builds one,
  big enough for all three: finite sums of pieces c·tᵖ·e^(μt), with any heights c and forces μ. Steady climbs are the pieces with
  μ = 0, constant forces the pieces with p = 0.

  **The view.** A curve is known by what it comes to when each shape tᵖ·e^(μt) is given a worth (`total`): its height at a time, its
  rate and its area are all such totals. So two sums of pieces are the same curve when they agree for every choice of worths, and
  nothing ever has to decide whether two forces are equal. Every ring law and every rule of the calculus is checked on one shape at a
  time.

  An exponential with its areas (`ExponentialAreas`) is all the ring needs, and `ofConstructiveReals` gives one on the constructive
  reals, so heights and forces can be any constructive real numbers. With it `constant_force_shares_are_proportional_to_forces`
  says what a cause of force μ takes when every cause i leaves e^(−μᵢt) alive: M times its share is μ·(1 − e^(−M)), for M the sum of
  the forces.

  Known mathematics: exponential polynomials, integration by parts. Core Lean only, no `sorry`, no choice, no real numbers.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_30__AreasUnderExp
import FusedAlgebra.Topics.Lean_0_2_6__DecrementPaths

namespace DecrementPaths
open CircleOp Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

/-- **One piece of a curve**: height·tᵖ·e^(force·t). -/
structure CurvePiece (K : Type) where
  height : K
  power : Nat
  force : K

variable {K : Type} [CommRing K]

namespace CurvePiece

/-- What a list of pieces comes to when the shape tᵖ·e^(μt) is worth φ p μ. Every fact about a curve is read this way: its height at a
    time, its rate, its area. -/
def total (φ : Nat → K → K) (l : List (CurvePiece K)) : K := sumL (l.map fun x => x.height * φ x.power x.force)

theorem total_append (φ : Nat → K → K) (l m : List (CurvePiece K)) : total φ (l ++ m) = total φ l + total φ m := by
  unfold total; rw [List.map_append]; exact sumL_append _ _

theorem total_nil (φ : Nat → K → K) : total φ [] = 0 := rfl

theorem total_cons (φ : Nat → K → K) (x : CurvePiece K) (l : List (CurvePiece K)) :
    total φ (x :: l) = x.height * φ x.power x.force + total φ l := rfl

def negatedPieces (l : List (CurvePiece K)) : List (CurvePiece K) := l.map fun x => ⟨-x.height, x.power, x.force⟩

theorem total_negatedPieces (φ : Nat → K → K) : ∀ l : List (CurvePiece K), total φ (negatedPieces l) = -total φ l
  | [] => by show (0 : K) = -0; constructive_ring
  | x :: l => by
    show -x.height * φ x.power x.force + total φ (negatedPieces l) = _
    rw [total_cons, total_negatedPieces φ l]; constructive_ring

/-- Heights multiply, powers and forces add. -/
def productOfPieces : List (CurvePiece K) → List (CurvePiece K) → List (CurvePiece K)
  | [], _ => []
  | x :: l, m => (m.map fun y => ⟨x.height * y.height, x.power + y.power, x.force + y.force⟩) ++ productOfPieces l m

theorem total_productOfPieces (φ : Nat → K → K) (m : List (CurvePiece K)) : ∀ l : List (CurvePiece K),
    total φ (productOfPieces l m) = total (fun p μ => total (fun q ν => φ (p + q) (μ + ν)) m) l
  | [] => rfl
  | x :: l => by
    show total φ (_ ++ productOfPieces l m) = _
    rw [total_append, total_productOfPieces φ m l, total_cons]
    congr 1
    induction m with
    | nil => show (0 : K) = _ * 0; constructive_ring
    | cons y m ih =>
      show x.height * y.height * φ (x.power + y.power) (x.force + y.force) + total φ (m.map _) = _
      rw [ih, total_cons]; constructive_ring

/-- The product rule on one piece: tᵖ·e^(μt) rises at μ·tᵖ·e^(μt) + p·tᵖ⁻¹·e^(μt). -/
def ratePieces : List (CurvePiece K) → List (CurvePiece K)
  | [] => []
  | x :: l => ⟨x.height * x.force, x.power, x.force⟩ :: ⟨x.height * (x.power : K), x.power - 1, x.force⟩ :: ratePieces l

theorem total_ratePieces (φ : Nat → K → K) : ∀ l : List (CurvePiece K),
    total φ (ratePieces l) = total (fun p μ => μ * φ p μ + (p : K) * φ (p - 1) μ) l
  | [] => rfl
  | x :: l => by
    show x.height * x.force * φ x.power x.force + (x.height * (x.power : K) * φ (x.power - 1) x.force + total φ (ratePieces l)) = _
    rw [total_cons, total_ratePieces φ l]; constructive_ring

protected theorem total_fun_add (φ ψ : Nat → K → K) : ∀ l : List (CurvePiece K), total (fun p μ => φ p μ + ψ p μ) l = total φ l + total ψ l
  | [] => by show (0 : K) = 0 + 0; constructive_ring
  | x :: l => by rw [total_cons, total_cons, total_cons, CurvePiece.total_fun_add φ ψ l]; constructive_ring

theorem total_mul_left (c : K) (φ : Nat → K → K) : ∀ l : List (CurvePiece K), total (fun p μ => c * φ p μ) l = c * total φ l
  | [] => by show (0 : K) = c * 0; constructive_ring
  | x :: l => by rw [total_cons, total_cons, total_mul_left c φ l]; constructive_ring

/-- The order of two totals doesn't matter. -/
theorem total_comm (Φ : Nat → K → Nat → K → K) (m : List (CurvePiece K)) : ∀ l : List (CurvePiece K),
    total (fun p μ => total (fun q ν => Φ p μ q ν) m) l = total (fun q ν => total (fun p μ => Φ p μ q ν) l) m
  | [] => by
    show (0 : K) = total (fun _ _ => 0) m
    induction m with
    | nil => rfl
    | cons y m ih => rw [total_cons, ← ih]; constructive_ring
  | x :: l => by
    rw [total_cons, total_comm Φ m l, ← total_mul_left, ← CurvePiece.total_fun_add]; rfl

/-- Two lists make the same curve when they come to the same, whatever the shapes tᵖ·e^(μt) are worth. -/
instance instSameCurve (K : Type) [CommRing K] : Setoid (List (CurvePiece K)) :=
  ⟨fun l m => ∀ φ, total φ l = total φ m, fun _ _ => rfl, fun h φ => (h φ).symm, fun h g φ => (h φ).trans (g φ)⟩

end CurvePiece


/-- **Curves of constant force**: finite sums of pieces c·tᵖ·e^(μt), with any heights c and forces μ.
    Plain words: everything you can build from steady climbs and steady decays by adding and multiplying.
    Formal: the free K-module on ℕ × K with (p, μ)·(q, ν) = (p + q, μ + ν). Standard terms: exponential polynomials. -/
def ExponentialPolynomial (K : Type) [CommRing K] : Type := Quotient (CurvePiece.instSameCurve K)

namespace ExponentialPolynomial

/-- What a curve comes to when tᵖ·e^(μt) is worth φ p μ. -/
def total (φ : Nat → K → K) : ExponentialPolynomial K → K := Quotient.lift (CurvePiece.total φ) fun _ _ h => h φ

theorem ext {f g : ExponentialPolynomial K} (same_totals : ∀ φ, total φ f = total φ g) : f = g := by
  induction f using Quotient.ind; induction g using Quotient.ind; exact Quotient.sound same_totals

/-- The curve c·tᵖ·e^(μt). -/
def piece (c : K) (p : Nat) (μ : K) : ExponentialPolynomial K := Quotient.mk _ [⟨c, p, μ⟩]

instance : Add (ExponentialPolynomial K) := ⟨Quotient.lift₂ (fun l m => Quotient.mk _ (l ++ m)) fun _ _ _ _ h g => Quotient.sound fun φ => by
  show CurvePiece.total φ (_ ++ _) = CurvePiece.total φ (_ ++ _); rw [CurvePiece.total_append, CurvePiece.total_append, h φ, g φ]⟩
instance : Neg (ExponentialPolynomial K) := ⟨Quotient.lift (fun l => Quotient.mk _ (CurvePiece.negatedPieces l)) fun _ _ h => Quotient.sound fun φ => by rw [CurvePiece.total_negatedPieces, CurvePiece.total_negatedPieces, h φ]⟩
instance : Sub (ExponentialPolynomial K) := ⟨fun f g => f + -g⟩
instance : Mul (ExponentialPolynomial K) := ⟨Quotient.lift₂ (fun l m => Quotient.mk _ (CurvePiece.productOfPieces l m)) fun _ _ _ _ h g => Quotient.sound fun φ => by
  rw [CurvePiece.total_productOfPieces, CurvePiece.total_productOfPieces, h]; congr 1; funext p μ; exact g _⟩

/-- The steady curve at height c. -/
def steady (c : K) : ExponentialPolynomial K := piece c 0 0

/-- How fast the curve rises, piece by piece. -/
def rate : ExponentialPolynomial K → ExponentialPolynomial K :=
  Quotient.lift (fun l => Quotient.mk _ (CurvePiece.ratePieces l)) fun _ _ h => Quotient.sound fun φ => by rw [CurvePiece.total_ratePieces, CurvePiece.total_ratePieces, h]

theorem total_piece (φ : Nat → K → K) (c : K) (p : Nat) (μ : K) : total φ (piece c p μ) = c * φ p μ := by
  show c * φ p μ + 0 = _; constructive_ring

theorem total_steady (φ : Nat → K → K) (c : K) : total φ (steady c) = c * φ 0 0 := total_piece φ c 0 0

theorem total_add (φ : Nat → K → K) (f g : ExponentialPolynomial K) : total φ (f + g) = total φ f + total φ g := by
  induction f using Quotient.ind; induction g using Quotient.ind; exact CurvePiece.total_append φ _ _

theorem total_neg (φ : Nat → K → K) (f : ExponentialPolynomial K) : total φ (-f) = -total φ f := by
  induction f using Quotient.ind; exact CurvePiece.total_negatedPieces φ _

theorem total_mul (φ : Nat → K → K) (f g : ExponentialPolynomial K) :
    total φ (f * g) = total (fun p μ => total (fun q ν => φ (p + q) (μ + ν)) g) f := by
  induction f using Quotient.ind; induction g using Quotient.ind; exact CurvePiece.total_productOfPieces φ _ _

theorem total_rate (φ : Nat → K → K) (f : ExponentialPolynomial K) :
    total φ (rate f) = total (fun p μ => μ * φ p μ + (p : K) * φ (p - 1) μ) f := by
  induction f using Quotient.ind; exact CurvePiece.total_ratePieces φ _

theorem total_fun_add (φ ψ : Nat → K → K) (f : ExponentialPolynomial K) :
    total (fun p μ => φ p μ + ψ p μ) f = total φ f + total ψ f := by
  induction f using Quotient.ind; exact CurvePiece.total_fun_add φ ψ _

theorem total_fun_mul (c : K) (φ : Nat → K → K) (f : ExponentialPolynomial K) : total (fun p μ => c * φ p μ) f = c * total φ f := by
  induction f using Quotient.ind; exact CurvePiece.total_mul_left c φ _

theorem total_comm (Φ : Nat → K → Nat → K → K) (f g : ExponentialPolynomial K) :
    total (fun p μ => total (fun q ν => Φ p μ q ν) g) f = total (fun q ν => total (fun p μ => Φ p μ q ν) f) g := by
  induction f using Quotient.ind; induction g using Quotient.ind; exact CurvePiece.total_comm Φ _ _

instance : NatCast (ExponentialPolynomial K) := ⟨fun n => steady n⟩
instance : IntCast (ExponentialPolynomial K) := ⟨fun n => steady n⟩
instance (n : Nat) : OfNat (ExponentialPolynomial K) n := ⟨steady (OfNat.ofNat n)⟩
instance : SMul Nat (ExponentialPolynomial K) := ⟨fun n f => (n : ExponentialPolynomial K) * f⟩
instance : SMul Int (ExponentialPolynomial K) := ⟨fun n f => (n : ExponentialPolynomial K) * f⟩
def pow (f : ExponentialPolynomial K) : Nat → ExponentialPolynomial K
  | 0 => 1
  | n + 1 => pow f n * f
instance : HPow (ExponentialPolynomial K) Nat (ExponentialPolynomial K) := ⟨pow⟩

theorem mul_comm (f g : ExponentialPolynomial K) : f * g = g * f := ext fun φ => by
  rw [total_mul, total_mul, total_comm]; congr 1; funext q ν; congr 1; funext p μ
  rw [Nat.add_comm, show μ + ν = ν + μ by constructive_ring]

theorem total_steady_mul (c : K) (φ : Nat → K → K) (f : ExponentialPolynomial K) : total φ (steady c * f) = c * total φ f := by
  rw [total_mul, total_steady]; congr 2; funext q ν; rw [Nat.zero_add, show (0 : K) + ν = ν by constructive_ring]

theorem steady_add (a b : K) : steady (a + b) = steady a + steady b := ext fun φ => by
  rw [total_add, total_steady, total_steady, total_steady]; constructive_ring

theorem steady_neg (a : K) : steady (-a) = -steady a := ext fun φ => by
  rw [total_neg, total_steady, total_steady]; constructive_ring

theorem mul_one (f : ExponentialPolynomial K) : f * 1 = f := by
  rw [mul_comm]; exact ext fun φ => by rw [show (1 : ExponentialPolynomial K) = steady 1 from rfl, total_steady_mul]; constructive_ring

theorem mul_add (f g h : ExponentialPolynomial K) : f * (g + h) = f * g + f * h := ext fun φ => by
  rw [total_mul, total_add, total_mul, total_mul, ← total_fun_add]; congr 1; funext p μ; rw [total_add]

theorem zero_mul (f : ExponentialPolynomial K) : 0 * f = 0 := ext fun φ => by
  rw [show (0 : ExponentialPolynomial K) = steady 0 from rfl, total_steady_mul, total_steady]; constructive_ring

/-- **Curves of constant force are a commutative ring.** -/
instance : CommRing (ExponentialPolynomial K) where
  add_zero f := ext fun φ => by rw [total_add, show (0 : ExponentialPolynomial K) = steady 0 from rfl, total_steady]; constructive_ring
  add_comm f g := ext fun φ => by rw [total_add, total_add]; constructive_ring
  add_assoc f g h := ext fun φ => by rw [total_add, total_add, total_add, total_add]; constructive_ring
  mul_assoc f g h := ext fun φ => by
    rw [total_mul, total_mul, total_mul]; congr 1; funext p μ; rw [total_mul]; congr 1; funext q ν; congr 1; funext r ξ
    rw [Nat.add_assoc, show μ + ν + ξ = μ + (ν + ξ) by constructive_ring]
  mul_one := mul_one
  one_mul f := by rw [mul_comm, mul_one]
  left_distrib := mul_add
  right_distrib f g h := by rw [mul_comm, mul_add, mul_comm h, mul_comm h]
  zero_mul := zero_mul
  mul_zero f := by rw [mul_comm, zero_mul]
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    show steady (OfNat.ofNat (n + 1)) = steady (OfNat.ofNat n) + steady 1; rw [← steady_add, Semiring.ofNat_succ]
  neg_add_cancel f := ext fun φ => by
    rw [total_add, total_neg, show (0 : ExponentialPolynomial K) = steady 0 from rfl, total_steady]; constructive_ring
  sub_eq_add_neg _ _ := rfl
  neg_zsmul n f := ext fun φ => by
    show total φ (steady ((-n : Int) : K) * f) = total φ (-(steady (n : K) * f))
    rw [total_neg, total_steady_mul, total_steady_mul, Ring.intCast_neg]; constructive_ring
  mul_comm := mul_comm
  ofNat_eq_natCast n := by show steady (OfNat.ofNat n) = steady (n : K); rw [Semiring.ofNat_eq_natCast]
  zsmul_natCast_eq_nsmul n f := by show steady ((n : Int) : K) * f = steady (n : K) * f; rw [Ring.intCast_natCast]
  intCast_ofNat n := by show steady ((OfNat.ofNat n : Int) : K) = steady (OfNat.ofNat n); rw [Ring.intCast_ofNat]
  intCast_neg n := by show steady ((-n : Int) : K) = -steady (n : K); rw [Ring.intCast_neg, steady_neg]

end ExponentialPolynomial

/-- **An exponential, and the areas under its curves**: `area p μ` is the area under tᵖ·e^(μt) from t = 0 to 1, pinned down by the one
    rule that a curve's rate has its rise as area. -/
structure ExponentialAreas (K : Type) [CommRing K] where
  exp : K → K
  exp_zero : exp 0 = 1
  exp_add : ∀ a b, exp (a + b) = exp a * exp b
  area : Nat → K → K
  area_step : ∀ p μ, μ * area p μ + (p : K) * area (p - 1) μ = exp μ - 0 ^ p

namespace ExponentialAreas
open ExponentialPolynomial
variable (X : ExponentialAreas K)

/-- The curve's height at time t. -/
def heightAt (t : K) (f : ExponentialPolynomial K) : K := f.total fun p μ => t ^ p * X.exp (μ * t)

theorem heightAt_steady (t c : K) : X.heightAt t (steady c) = c := by
  unfold heightAt; rw [total_steady, Semiring.pow_zero, show (0 : K) * t = 0 by constructive_ring, X.exp_zero]; constructive_ring

theorem heightAt_mul (t : K) (f g : ExponentialPolynomial K) : X.heightAt t (f * g) = X.heightAt t f * X.heightAt t g := by
  unfold heightAt
  rw [total_mul, show ∀ a b : K, a * b = b * a from fun a b => by constructive_ring, ← total_fun_mul]
  congr 1; funext p μ
  rw [show ∀ a b : K, a * b = b * a from fun a b => by constructive_ring, ← total_fun_mul]
  congr 1; funext q ν
  rw [Semiring.pow_add, show (μ + ν) * t = μ * t + ν * t by constructive_ring, X.exp_add]; constructive_ring

theorem heightAt_sub (t : K) (f g : ExponentialPolynomial K) : X.heightAt t (f - g) = X.heightAt t f - X.heightAt t g := by
  show total _ (f + -g) = _
  rw [total_add, total_neg]; unfold heightAt; constructive_ring

/-- **A ring of curves with a rate and an area**, for every exponential. -/
def areaUnderRate : AreaUnderRate K (ExponentialPolynomial K) where
  const := steady
  rate := rate
  start := X.heightAt 0
  finish := X.heightAt 1
  area := total X.area
  const_one := rfl
  const_add := steady_add
  const_mul a b := ext fun φ => by rw [total_steady_mul, total_steady, total_steady]; constructive_ring
  rate_const c := ext fun φ => by
    rw [total_rate, total_steady, show (0 : ExponentialPolynomial K) = steady 0 from rfl, total_steady, Semiring.natCast_zero]; constructive_ring
  rate_add f g := ext fun φ => by rw [total_rate, total_add, total_add, total_rate, total_rate]
  rate_mul f g := ext fun φ => by
    rw [total_rate, total_mul, total_add, total_mul, total_mul, total_rate, ← total_fun_add]
    congr 1; funext p μ
    rw [total_rate, ← total_fun_mul, ← total_fun_mul, ← total_fun_add, ← total_fun_add]
    congr 1; funext q ν
    rw [Semiring.natCast_add]
    cases p with
    | zero => rw [Semiring.natCast_zero]; cases q <;> (try simp only [Nat.zero_add]) <;> constructive_ring
    | succ p =>
      rw [show p + 1 + q - 1 = p + q by rw [Nat.add_right_comm]; rfl, show p + 1 - 1 = p from rfl]
      cases q with
      | zero => rw [Semiring.natCast_zero]; constructive_ring
      | succ q => rw [show q + 1 - 1 = q from rfl, show p + (q + 1) = p + 1 + q by rw [Nat.add_right_comm]; rfl]; constructive_ring
  start_const := X.heightAt_steady 0
  start_mul := X.heightAt_mul 0
  start_sub := X.heightAt_sub 0
  finish_const := X.heightAt_steady 1
  finish_mul := X.heightAt_mul 1
  finish_sub := X.heightAt_sub 1
  area_add := total_add X.area
  area_const_mul c f := total_steady_mul c X.area f
  area_rate f := by
    unfold heightAt
    rw [total_rate, show ∀ a b : K, a - b = a + -1 * b from fun a b => by constructive_ring, ← total_fun_mul, ← total_fun_add]
    congr 1; funext p μ
    rw [X.area_step, show μ * 0 = 0 by constructive_ring, X.exp_zero, show μ * 1 = μ by constructive_ring,
      show (1 : K) ^ p = 1 from OrderedFieldFacts.one_pow p]
    constructive_ring

/-- The steady climb t: rate 1, from 0 to 1. -/
def climb : ExponentialPolynomial K := piece 1 1 0

theorem rate_climb : rate (climb : ExponentialPolynomial K) = 1 := ext fun φ => by
  rw [show (1 : ExponentialPolynomial K) = steady 1 from rfl, total_steady]; unfold climb
  rw [total_rate, total_piece, Semiring.natCast_one]; constructive_ring

theorem heightAt_climb (t : K) : X.heightAt t climb = t := by
  unfold heightAt climb
  rw [total_piece, Semiring.pow_succ, Semiring.pow_zero, show (0 : K) * t = 0 by constructive_ring, X.exp_zero]; constructive_ring

/-- The area under tᵐ is 1/(m + 1). -/
theorem natCast_succ_mul_area_zero (m : Nat) : ((m + 1 : Nat) : K) * X.area m 0 = 1 := by
  have h := X.area_step (m + 1) 0
  rw [show m + 1 - 1 = m from rfl, X.exp_zero, Semiring.pow_succ] at h
  calc _ = 0 * X.area (m + 1) 0 + ((m + 1 : Nat) : K) * X.area m 0 := by constructive_ring
    _ = _ := by rw [h]; constructive_ring

/-- **Uniform timing shares each corner equally**, with nothing left to assume: when cause i strikes evenly, by the chance qᵢ·t up to
    time t, cause q takes for every group g of the others the corner worth (−1)^|g|·q·∏g divided by |g| + 1.
    Plain words: if every cause strikes evenly through the year, a collision of three causes is split in thirds.
    Formal: `AreaUnderRate.uniform_share` on this ring, with t the steady climb and 1/(m + 1) the area under tᵐ. -/
theorem uniform_shares_split_each_corner_into_equal_parts (q : K) (others : List K) :
    X.areaUnderRate.area (alive (others.map fun x => steady x * climb) * rate (steady q * climb)) =
      sumL ((groups others).map (AreaUnderRate.cornerShare (fun m => X.area m 0) q)) :=
  X.areaUnderRate.uniform_share (t := climb) rate_climb (X.heightAt_climb 0) (X.heightAt_climb 1) X.natCast_succ_mul_area_zero
    q others

/-- What a constant force μ leaves alive: e^(−μt). -/
def survivors (μ : K) : ExponentialPolynomial K := piece 1 0 (-μ)

theorem rate_survivors (μ : K) : rate (survivors μ) = -(steady μ * survivors μ) := ext fun φ => by
  rw [total_neg, total_steady_mul]; unfold survivors
  rw [total_rate, total_piece, total_piece, Semiring.natCast_zero]; constructive_ring

theorem heightAt_survivors (t μ : K) : X.heightAt t (survivors μ) = X.exp (-(μ * t)) := by
  unfold heightAt survivors
  rw [total_piece, Semiring.pow_zero, show -μ * t = -(μ * t) by constructive_ring]; constructive_ring

/-- e to a sum is the product of the e's. -/
theorem prodL_exp_neg : ∀ forces : List K, prodL (forces.map fun μ => X.exp (-(μ * 1))) = X.exp (-sumL forces)
  | [] => by show 1 = X.exp (-0); rw [show -(0 : K) = 0 by constructive_ring, X.exp_zero]
  | μ :: forces => by
    show X.exp (-(μ * 1)) * prodL _ = X.exp (-(μ + sumL forces))
    rw [prodL_exp_neg forces, ← X.exp_add]; congr 1; constructive_ring

/-- **Constant forces share the total in proportion**, with nothing left to assume: when each cause i leaves e^(−μᵢt) alive, M times
    what a cause of force μ takes is μ·(1 − e^(−M)), for M the sum of all the forces.
    Plain words: if each cause strikes at a steady rate, blame is shared in proportion to the rates.
    Formal: (Σμᵢ)·∫₀¹ ∏_{others} e^(−μᵢt) · μe^(−μt) dt = μ·(1 − e^(−Σμᵢ)). No division, so Σμᵢ = 0 needs no exception. -/
theorem constant_force_shares_are_proportional_to_forces (μ : K) (others : List K) :
    sumL (μ :: others) * X.areaUnderRate.area (alive (others.map fun ν => 1 - survivors ν) * rate (1 - survivors μ)) =
      μ * (1 - X.exp (-sumL (μ :: others))) := by
  have h := X.areaUnderRate.constant_force_share (μ, survivors μ) (others.map fun ν => (ν, survivors ν)) (by
    intro d hd
    have : ∃ ν, d = (ν, survivors ν) := by
      rcases List.mem_cons.mp hd with e | e
      · exact ⟨μ, e⟩
      · obtain ⟨ν, _, e⟩ := List.mem_map.mp e; exact ⟨ν, e.symm⟩
    obtain ⟨ν, rfl⟩ := this
    exact rate_survivors ν)
  have fst : ((μ, survivors μ) :: others.map fun ν => (ν, survivors ν)).map Prod.fst = μ :: others := by
    rw [List.map_cons, List.map_map]; exact congrArg _ (List.map_id' _)
  have ends : ∀ t : K, prodL (((μ, survivors μ) :: others.map fun ν => (ν, survivors ν)).map fun d => X.heightAt t d.2) =
      prodL ((μ :: others).map fun ν => X.exp (-(ν * t))) := fun t => by
    rw [List.map_cons, List.map_map, List.map_cons, X.heightAt_survivors]
    exact congrArg (fun l => prodL (_ :: l)) (List.map_congr_left fun ν _ => X.heightAt_survivors t ν)
  have start : ∀ l : List K, prodL (l.map fun ν => X.exp (-(ν * 0))) = 1 := by
    intro l; induction l with
    | nil => rfl
    | cons ν l ih =>
      show X.exp _ * prodL _ = 1
      rw [ih, show -(ν * 0) = 0 by constructive_ring, X.exp_zero]; constructive_ring
  rw [fst, List.map_map] at h
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · show μ * (prodL (_ : List K) - prodL (_ : List K)) = _
    rw [show X.areaUnderRate.start = X.heightAt 0 from rfl, show X.areaUnderRate.finish = X.heightAt 1 from rfl, ends 0, ends 1, start,
      X.prodL_exp_neg]

section ConstructiveReals
open Moves.Limits Moves.Limits.Bracket Moves.Limits.BracketConstructiveReals Moves.Limits.AreasUnderExp Moves.Limits.PowerOfNumber
open BracketConstructiveReal (sound ofQ)
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] OrderedFieldFacts.decEqOfDecLE

omit [OrderedFieldFacts.WholeNumbersUnbounded α] in
theorem ofQ_zero_pow (p : Nat) : ofQ ((0 : α) ^ p) = 0 ^ p := by
  cases p with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero]; rfl
  | succ p =>
    rw [Semiring.pow_succ, Semiring.pow_succ, show (0 : α) ^ p * 0 = 0 by constructive_ring]
    show (0 : BracketConstructiveReal α) = _; constructive_ring

/-- **e and its areas on the constructive reals**: e^X, and the area under tᵖ·e^(Xt), for any constructive real X. -/
def ofConstructiveReals : ExponentialAreas (BracketConstructiveReal α) where
  exp := Quotient.lift (fun X => BracketConstructiveReal.mk (expOfNumber X)) fun _ _ h => sound (expOfNumber_congr h)
  exp_zero := sound expOfNumber_zero_equal_one
  exp_add a b := by
    induction a using BracketConstructiveReal.ind; induction b using BracketConstructiveReal.ind
    exact sound (expOfNumber_add_equal_mul _ _)
  area p := Quotient.lift (fun X => BracketConstructiveReal.mk (areaUnderPowerTimesExp p X)) fun _ _ h => sound (areaUnderPowerTimesExp_congr p h)
  area_step p a := by
    induction a using BracketConstructiveReal.ind with | h A =>
    rw [← ofQ_zero_pow]; exact sound (area_under_rate_of_power_times_exponential_equal_rise p A)

end ConstructiveReals
end ExponentialAreas
end DecrementPaths
