module

public import Bernoulli.Spatial
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic

/-!
Bernoulli-only Definition 1.2 and Proposition 3.1 of arXiv:2606.27261v1.
Every sum below is finite. Time `r` is absolute and `n` is a duration.
-/
@[expose] public section

set_option autoImplicit false

namespace Bernoulli

/-- The probability assumptions, without the paper's unnecessary uniform bounds. -/
structure Environment where
  rate : ℕ → ℝ
  alpha : ℕ → ℝ
  rate_pos : ∀ x, 0 < rate x
  alpha_nonneg : ∀ t, 0 ≤ alpha t
  admissible : ∀ x t, rate x * alpha t ≤ 1

/-- A finite history of choices, listed chronologically. -/
@[reducible] def History (A : Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => A × History A n

instance historyFintype (A : Type) [Fintype A] : (n : ℕ) → Fintype (History A n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => by
      letI := historyFintype A n
      exact inferInstanceAs (Fintype (A × History A n))

/-- `false` means stay and `true` means jump one site. -/
def advance (x : ℕ) (b : Bool) : ℕ := if b then x + 1 else x

@[simp] theorem advance_false (x : ℕ) : advance x false = x := rfl
@[simp] theorem advance_true (x : ℕ) : advance x true = x + 1 := rfl

/-- The weight of a Bernoulli choice at absolute time `t`. -/
def choiceWeight (E : Environment) (t x : ℕ) (b : Bool) : ℝ :=
  if b then E.rate x * E.alpha t else 1 - E.rate x * E.alpha t

@[simp] theorem choiceWeight_false (E : Environment) (t x : ℕ) :
    choiceWeight E t x false = 1 - E.rate x * E.alpha t := rfl
@[simp] theorem choiceWeight_true (E : Environment) (t x : ℕ) :
    choiceWeight E t x true = E.rate x * E.alpha t := rfl

theorem choiceWeight_nonneg (E : Environment) (t x : ℕ) (b : Bool) :
    0 ≤ choiceWeight E t x b := by
  cases b
  · exact sub_nonneg.mpr (E.admissible x t)
  · exact mul_nonneg (E.rate_pos x).le (E.alpha_nonneg t)

/-- Definition 1.2, with a Bernoulli update at every time. -/
def step (E : Environment) (t x y : ℕ) : ℝ :=
  if y = x then 1 - E.rate x * E.alpha t
  else if y = x + 1 then E.rate x * E.alpha t else 0

/-- Position at the end of a history. -/
def endpoint : {n : ℕ} → ℕ → History Bool n → ℕ
  | 0, x, _ => x
  | _ + 1, x, (b, p) => endpoint (advance x b) p

/-- Product of the one-step probabilities along a history. -/
def pathWeight (E : Environment) : {n : ℕ} → ℕ → ℕ → History Bool n → ℝ
  | 0, _, _, _ => 1
  | _ + 1, r, x, (b, p) =>
      choiceWeight E r x b * pathWeight E (r + 1) (advance x b) p

/-- The single-particle transition kernel, defined as a weighted path sum. -/
noncomputable def kernel (E : Environment) (r n x y : ℕ) : ℝ :=
  ∑ p : History Bool n, if endpoint x p = y then pathWeight E r x p else 0

/-- Finite weighted expectation, valid even for unbounded complex functions. -/
noncomputable def expectation (E : Environment) (r n x : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ p : History Bool n, (pathWeight E r x p : ℂ) * f (endpoint x p)

@[simp] theorem kernel_zero (E : Environment) (r x y : ℕ) :
    kernel E r 0 x y = if x = y then 1 else 0 := by
  simp +instances [kernel, endpoint, pathWeight]
  rfl

@[simp] theorem expectation_zero (E : Environment) (r x : ℕ) (f : ℕ → ℂ) :
    expectation E r 0 x f = f x := by
  simp [expectation, endpoint, pathWeight]

theorem kernel_succ (E : Environment) (r n x y : ℕ) :
    kernel E r (n + 1) x y =
      (1 - E.rate x * E.alpha r) * kernel E (r + 1) n x y +
      (E.rate x * E.alpha r) * kernel E (r + 1) n (x + 1) y := by
  simp only [kernel, Fintype.sum_prod_type, endpoint, pathWeight]
  simp +instances [Finset.mul_sum, mul_ite, add_comm]
  rfl

theorem expectation_succ (E : Environment) (r n x : ℕ) (f : ℕ → ℂ) :
    expectation E r (n + 1) x f =
      (1 - (E.rate x : ℂ) * E.alpha r) * expectation E (r + 1) n x f +
      ((E.rate x : ℂ) * E.alpha r) * expectation E (r + 1) n (x + 1) f := by
  simp only [expectation, Fintype.sum_prod_type, endpoint, pathWeight]
  simp [Finset.mul_sum, mul_assoc, add_comm]

/-- Equation (9), including its empty product at site zero. -/
noncomputable def rho (E : Environment) (x : ℕ) (w : ℂ) : ℂ :=
  Inhomogeneous.rho E.rate x w

@[simp] theorem rho_zero (E : Environment) (w : ℂ) : rho E 0 w = 1 := by
  simp [rho]

theorem rho_succ (E : Environment) (x : ℕ) (w : ℂ) :
    rho E (x + 1) w = rho E x w * (1 - w / (E.rate x : ℂ)) := by
  exact Finset.prod_range_succ _ _

/-- The Bernoulli one-step eigenfunction calculation, for every complex `w`. -/
theorem one_step_eigenfunction (E : Environment) (t x : ℕ) (w : ℂ) :
    (1 - (E.rate x : ℂ) * E.alpha t) * rho E x w +
      ((E.rate x : ℂ) * E.alpha t) * rho E (x + 1) w =
      (1 - (E.alpha t : ℂ) * w) * rho E x w := by
  rw [rho_succ]
  have h : (E.rate x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (E.rate_pos x))
  field_simp
  ring

/-- Iterated eigenfunction identity, with an arbitrary absolute starting time. -/
theorem expectation_rho (E : Environment) (r n x : ℕ) (w : ℂ) :
    expectation E r n x (fun y => rho E y w) =
      rho E x w * ∏ t ∈ Finset.range n, (1 - (E.alpha (r + t) : ℂ) * w) := by
  induction n generalizing r x with
  | zero => simp
  | succ n ih =>
    rw [expectation_succ, ih, ih]
    simp only [← mul_assoc]
    rw [← add_mul, one_step_eigenfunction]
    rw [Finset.prod_range_succ']
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
    ring

/-- Proposition 3.1, equation (146), with all steps Bernoulli (`τ = 0`).
The theorem holds on all of `ℂ`, hence in particular on the paper's disk. -/
theorem proposition_3_1 (E : Environment) (s x : ℕ) (w : ℂ) :
    expectation E 0 s x (fun y => rho E y w) =
      rho E x w * ∏ t ∈ Finset.range s, (1 - (E.alpha t : ℂ) * w) := by
  simpa using expectation_rho E 0 s x w

theorem endpoint_bounds {n : ℕ} (x : ℕ) (p : History Bool n) :
    x ≤ endpoint x p ∧ endpoint x p ≤ x + n := by
  induction n generalizing x with
  | zero => simp [endpoint]
  | succ n ih =>
    obtain ⟨b, p⟩ := p
    have h := ih (advance x b) p
    cases b <;> simp only [endpoint, advance_false, advance_true] at * <;> omega

theorem pathWeight_nonneg (E : Environment) {n : ℕ} (r x : ℕ) (p : History Bool n) :
    0 ≤ pathWeight E r x p := by
  induction n generalizing r x with
  | zero => exact zero_le_one
  | succ n ih =>
    obtain ⟨b, p⟩ := p
    exact mul_nonneg (choiceWeight_nonneg E r x b) (ih (r + 1) (advance x b) p)

theorem pathWeight_total (E : Environment) (r n x : ℕ) :
    ∑ p : History Bool n, pathWeight E r x p = 1 := by
  induction n generalizing r x with
  | zero => simp [pathWeight]
  | succ n ih =>
    simp only [Fintype.sum_prod_type, pathWeight, ← Finset.mul_sum]
    simp [ih]

theorem kernel_nonneg (E : Environment) (r n x y : ℕ) : 0 ≤ kernel E r n x y := by
  apply Finset.sum_nonneg
  intro p _
  split_ifs
  · exact pathWeight_nonneg E r x p
  · exact le_refl 0

/-- All omitted endpoints have zero weight: the truncation is exact. -/
theorem kernel_eq_zero_of_outside (E : Environment) (r n x y : ℕ)
    (h : y < x ∨ x + n < y) : kernel E r n x y = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  have hp := endpoint_bounds x p
  have : endpoint x p ≠ y := by omega
  simp [this]

/-- The path-sum expectation is the usual expectation against the same kernel. -/
theorem expectation_eq_kernel_sum (E : Environment) (r n x : ℕ) (f : ℕ → ℂ) :
    expectation E r n x f =
      ∑ y ∈ Finset.range (x + n + 1), (kernel E r n x y : ℂ) * f y := by
  classical
  simp only [kernel, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  have hp : endpoint x p ∈ Finset.range (x + n + 1) := by
    rw [Finset.mem_range]
    have := (endpoint_bounds x p).2
    omega
  simp only [apply_ite, Complex.ofReal_zero, ite_mul, zero_mul]
  rw [Finset.sum_eq_single (endpoint x p)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · exact fun h => (h hp).elim

/-- In particular the finite path kernel has total mass one. -/
theorem kernel_total (E : Environment) (r n x : ℕ) :
    ∑ y ∈ Finset.range (x + n + 1), kernel E r n x y = 1 := by
  classical
  simp only [kernel]
  rw [Finset.sum_comm]
  calc
    _ = ∑ p : History Bool n, pathWeight E r x p := by
      apply Finset.sum_congr rfl
      intro p _
      have hp : endpoint x p ∈ Finset.range (x + n + 1) := by
        rw [Finset.mem_range]
        have := (endpoint_bounds x p).2
        omega
      simp [hp]
    _ = 1 := pathWeight_total E r n x

/-- The finite kernel's one-step law is exactly Definition 1.2. -/
theorem kernel_one (E : Environment) (r x y : ℕ) : kernel E r 1 x y = step E r x y := by
  rw [show 1 = 0 + 1 from rfl, kernel_succ]
  simp only [kernel_zero, step]
  by_cases h : x = y
  · subst y
    simp
  · by_cases h' : x + 1 = y
    · subst y
      simp
    · simp [h, h', Ne.symm h, Ne.symm h']


/-- Equation (146) written as a finite sum against the transition kernel. -/
theorem proposition_3_1_kernel (E : Environment) (s x : ℕ) (w : ℂ) :
    (∑ y ∈ Finset.range (x + s + 1), (kernel E 0 s x y : ℂ) * rho E y w) =
      rho E x w * ∏ t ∈ Finset.range s, (1 - (E.alpha t : ℂ) * w) := by
  rw [← expectation_eq_kernel_sum]
  exact proposition_3_1 E s x w

end Bernoulli
