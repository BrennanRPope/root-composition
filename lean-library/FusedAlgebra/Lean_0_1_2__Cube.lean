/-
  FusedAlgebra.Lean_0_1_2__Cube: the layers of the circle-operation cube (called mult-add cube before 1.0)
  ==================================================

  1 + (a ◯ a ◯ … ◯ a) = (1 + a)^n, and the n-cube behind it has
  `layer n k` corners with k switches on (Pascal's triangle). Shared by the
  e, topology (Lucas, Fermat, AKS, Kummer, Wilson) modules.

  From topology/lean/CubeProofs.lean and e/EFromMultAdd.lean, which each
  built the same layers. Core Lean only, no `sorry`.
-/
import FusedAlgebra.Lean_0_1__Base

namespace CircleOp.Cube

/-! ## The cube's layers -/

/-- `layer n k`: how many corners of the n-cube have exactly k switches on
    (grade k). Built by Pascal's rule: adding one more axis to the cube
    copies it twice, once with the new switch off and once with it on. -/
def layer : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => layer n k + layer n (k + 1)

theorem layer_zero_right (n : Nat) : layer n 0 = 1 := by cases n <;> rfl

theorem layer_succ_succ (n k : Nat) : layer (n + 1) (k + 1) = layer n k + layer n (k + 1) := rfl

theorem layer_eq_zero : ∀ n k, n < k → layer n k = 0
  | 0, 0, h => absurd h (by decide)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (by constructive_linarith)
  | n + 1, k + 1, h => by
    rw [layer_succ_succ, layer_eq_zero n k (by constructive_linarith), layer_eq_zero n (k + 1) (by constructive_linarith)]

theorem layer_self : ∀ n, layer n n = 1
  | 0 => rfl
  | n + 1 => by rw [layer_succ_succ, layer_self n, layer_eq_zero n (n + 1) (by constructive_linarith)]

/-- Absorption: (k+1)·C(n+1,k+1) = (n+1)·C(n,k). -/
theorem absorb : ∀ n k, (k + 1) * layer (n + 1) (k + 1) = (n + 1) * layer n k := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => rfl
    | succ k => rfl
  | succ n ih =>
    intro k
    cases k with
    | zero =>
      have h := ih 0
      rw [layer_succ_succ]
      rw [layer_zero_right] at *
      have h' : layer (n + 1) (0 + 1) = n + 1 := by
        rw [Nat.zero_add, Nat.one_mul, Nat.mul_one] at h; exact h
      rw [h']; constructive_ring
    | succ j =>
      have h1 := ih j
      have h2 := ih (j + 1)
      have hp := layer_succ_succ n j
      rw [layer_succ_succ (n + 1) (j + 1)]
      generalize layer (n + 1) (j + 1) = X at *
      generalize layer (n + 1) (j + 1 + 1) = Y at *
      generalize layer n j = A at *
      generalize layer n (j + 1) = B at *
      subst hp
      calc (j + 1 + 1) * (A + B + Y) = (j + 1) * (A + B) + (A + B) + (j + 1 + 1) * Y := by constructive_ring
        _ = (n + 1) * A + (A + B) + (n + 1) * B := by rw [h1, h2]
        _ = (n + 1 + 1) * (A + B) := by constructive_ring

/-! ## Primes -/

/-- Factorial. -/
def fact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * fact k

theorem fact_pos : ∀ k, 0 < fact k
  | 0 => by decide
  | k + 1 => Nat.mul_pos (by constructive_linarith) (fact_pos k)


/-- (k+1)·C(n,k+1) = (n-k)·C(n,k). -/
theorem layer_step (n k : Nat) : (k + 1) * layer n (k + 1) = (n - k) * layer n k := by
  cases n with
  | zero =>
    rw [layer_eq_zero 0 (k + 1) (by constructive_linarith), Nat.zero_sub, Nat.mul_zero, Nat.zero_mul]
  | succ m =>
    cases Nat.lt_or_ge m k with
    | inl h =>
      rw [layer_eq_zero (m + 1) (k + 1) (by constructive_linarith)]
      have h0 : m + 1 - k = 0 := by constructive_linarith
      rw [h0, Nat.mul_zero, Nat.zero_mul]
    | inr h =>
      have ha := absorb m k
      have hp := layer_succ_succ m k
      cases k with
      | zero =>
        simp only [layer_zero_right, Nat.sub_zero] at *
        rw [hp] at ha
        generalize layer (m + 1) 1 = X at *
        generalize layer m 1 = B at *
        rw [hp]; exact ha
      | succ j =>
        -- (j+2) C(m+1, j+2) = (m - j) C(m+1, j+1)
        have ha2 := absorb m (j + 1)
        have hp2 := layer_succ_succ m (j + 1)
        rw [hp2] at ha2
        have hpj := layer_succ_succ m j
        have hsub : m + 1 - (j + 1) = m - j := Nat.add_sub_add_right m 1 j
        rw [hsub, hpj]
        have hab := absorb m j
        rw [hpj] at hab
        generalize layer m (j + 1 + 1) = C at *
        generalize layer m (j + 1) = B at *
        generalize layer m j = A at *
        have hmj : m = (m - j) + j := (Nat.sub_add_cancel (Nat.le_of_succ_le h)).symm
        generalize m - j = d at *
        subst hmj
        rw [hp2, ha2]
        have e : (j + 1) * A + (j + 1) * B = (j + 1) * A + d * A := by
          rw [← Nat.mul_add, hab]; constructive_ring
        have hB : (j + 1) * B = d * A := Nat.add_left_cancel e
        calc (d + j + 1) * B = d * B + (j + 1) * B := by constructive_ring
          _ = d * B + d * A := by rw [hB]
          _ = d * (A + B) := by constructive_ring

end CircleOp.Cube
