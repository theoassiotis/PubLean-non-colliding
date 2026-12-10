module

public import Bernoulli.ContinuousTime
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed

/-! Exact finite restrictions identify the uniformized kernels with the
finite pure-birth matrix exponential. In particular the clock ceiling is
auxiliary: the generator only contains the spatial rates. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory
open scoped NNReal Matrix.Norms.Operator

namespace PureBirth

noncomputable def stepMatrix (E : Environment) (B : ℕ) : Matrix (Fin B) (Fin B) ℝ :=
  fun i j => Mixed.step (discrete E) 0 i.val j.val

theorem discrete_step_time (E : Environment) (r x y : ℕ) :
    Mixed.step (discrete E) r x y = Mixed.step (discrete E) 0 x y := by
  rfl

/-- Truncation at any endpoint-containing box is exact for every step count. -/
theorem discrete_kernel_pow (E : Environment) (B r n : ℕ) (i j : Fin B) :
    Mixed.kernel (discrete E) r n i.val j.val = (stepMatrix E B ^ n) i j := by
  rw [Mixed.kernel_eq_bounded (discrete E) B r n i.val j.val j.isLt]
  induction n generalizing r i with
  | zero => simp [Matrix.one_apply, Fin.ext_iff]
  | succ n ih =>
    rw [Mixed.boundedKernel_succ, pow_succ', Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro z _
    rw [ih, discrete_step_time]
    rfl

/-- The finite generator kills a path when it leaves the box. Its entries
are `-rate i` on the diagonal and `rate i` immediately above it. -/
noncomputable def generatorMatrix (E : Environment) (B : ℕ) : Matrix (Fin B) (Fin B) ℝ :=
  E.ceiling • (stepMatrix E B - 1)

/-- A real-time extension of the transition matrix on a finite box. -/
noncomputable def flow (E : Environment) (B : ℕ) (t : ℝ) : Matrix (Fin B) (Fin B) ℝ :=
  Real.exp (-E.ceiling * t) • NormedSpace.exp ((E.ceiling * t) • stepMatrix E B)

/-- The normalized infinite-state construction agrees exactly with the finite
matrix flow for every entry inside the box. -/
theorem kernel_eq_flow (E : Environment) (B : ℕ) (t : ℝ≥0) (i j : Fin B) :
    kernel E t i.val j.val = flow E B t i j := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((E.ceiling * (t : ℝ)) • stepMatrix E B)
  have h' := ((Pi.hasSum.mp ((Pi.hasSum.mp h) i)) j).mul_left
    (Real.exp (-E.ceiling * (t : ℝ)))
  apply (kernel_hasSum E t i.val j.val).unique
  change HasSum _ (Real.exp (-E.ceiling * (t : ℝ)) *
    NormedSpace.exp ((E.ceiling * (t : ℝ)) • stepMatrix E B) i j)
  convert h' using 1
  · ext n
    simp only [discrete_kernel_pow E B, smul_pow, Matrix.smul_apply, smul_eq_mul]
    simp only [poissonWeight]
    change Real.exp (-(E.ceiling * (t : ℝ))) * (E.ceiling * (t : ℝ)) ^ n /
      (n.factorial : ℝ) * (stepMatrix E B ^ n) i j = _
    rw [neg_mul]
    ring

@[simp] theorem flow_zero (E : Environment) (B : ℕ) : flow E B 0 = 1 := by
  simp [flow]

/-- The finite restrictions form a semigroup at all real times. -/
theorem flow_add (E : Environment) (B : ℕ) (t u : ℝ) :
    flow E B (t + u) = flow E B t * flow E B u := by
  have hc : Commute ((E.ceiling * t) • stepMatrix E B)
      ((E.ceiling * u) • stepMatrix E B) :=
    ((Commute.refl (stepMatrix E B)).smul_left _).smul_right _
  simp only [flow, mul_add, add_smul]
  rw [NormedSpace.exp_add_of_commute hc, Real.exp_add, smul_mul_smul_comm]

/-- Identification with the matrix exponential of the generator itself. -/
theorem flow_eq_exp_generator (E : Environment) (B : ℕ) (t : ℝ) :
    flow E B t = NormedSpace.exp (t • generatorMatrix E B) := by
  have hs (c : ℝ) : NormedSpace.exp (c • (1 : Matrix (Fin B) (Fin B) ℝ)) =
      Real.exp c • (1 : Matrix (Fin B) (Fin B) ℝ) := by
    simpa only [Algebra.algebraMap_eq_smul_one, ← Real.exp_eq_exp_ℝ] using
      (NormedSpace.algebraMap_exp_comm (𝔸 := Matrix (Fin B) (Fin B) ℝ) c).symm
  have hc : Commute ((-E.ceiling * t) • (1 : Matrix (Fin B) (Fin B) ℝ))
      ((E.ceiling * t) • stepMatrix E B) :=
    ((Commute.one_left (stepMatrix E B)).smul_left _).smul_right _
  calc
    flow E B t = NormedSpace.exp ((-E.ceiling * t) • (1 : Matrix (Fin B) (Fin B) ℝ)) *
        NormedSpace.exp ((E.ceiling * t) • stepMatrix E B) := by
      rw [hs, smul_mul_assoc, one_mul]
      rfl
    _ = NormedSpace.exp ((-E.ceiling * t) • (1 : Matrix (Fin B) (Fin B) ℝ) +
        (E.ceiling * t) • stepMatrix E B) := (NormedSpace.exp_add_of_commute hc).symm
    _ = NormedSpace.exp (t • generatorMatrix E B) := by
      congr 1
      dsimp only [generatorMatrix]
      module

/-- The derivative at zero is precisely the pure-birth generator on the box. -/
theorem flow_hasDerivAt_zero (E : Environment) (B : ℕ) :
    HasDerivAt (flow E B) (generatorMatrix E B) 0 := by
  have he : flow E B = fun t => NormedSpace.exp (t • generatorMatrix E B) :=
    funext (flow_eq_exp_generator E B)
  rw [he]
  simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
    hasDerivAt_exp_smul_const (generatorMatrix E B) (0 : ℝ)

/-- The generator has exactly the rates of Definition 1.1. -/
theorem generatorMatrix_apply (E : Environment) (B : ℕ) (i j : Fin B) :
    generatorMatrix E B i j =
      if i = j then -E.rate i.val
      else if j.val = i.val + 1 then E.rate i.val else 0 := by
  have hc : E.ceiling ≠ 0 := E.ceiling_pos.ne'
  simp only [generatorMatrix, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    smul_eq_mul, stepMatrix, Mixed.step, discrete, Bool.false_eq_true,
    ↓reduceIte, Bernoulli.step]
  by_cases hij : i = j
  · subst j
    simp
    field_simp
  · have hval : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
    simp [hij, hval]
    split_ifs <;> field_simp

/-- Chapman--Kolmogorov, with an exact endpoint-containing finite truncation. -/
theorem kernel_comp (E : Environment) (B : ℕ) (t u : ℝ≥0) (i j : Fin B) :
    kernel E (t + u) i.val j.val =
      ∑ z : Fin B, kernel E t i.val z.val * kernel E u z.val j.val := by
  simp only [kernel_eq_flow E B, NNReal.coe_add, flow_add, Matrix.mul_apply]

/-- The transition family never moves left. -/
theorem kernel_eq_zero_of_lt (E : Environment) (t : ℝ≥0) (x y : ℕ) (hy : y < x) :
    kernel E t x y = 0 := by
  have hz (n : ℕ) : Mixed.kernel (discrete E) 0 n x y = 0 := by
    unfold Mixed.kernel WeightedPaths.full
    trans ∑' _ : Bernoulli.History ℕ n, (0 : ℝ)
    swap
    · exact tsum_zero
    apply tsum_congr
    intro p
    unfold WeightedPaths.term
    split_ifs with hp
    · by_contra hn
      have hle := WeightedPaths.le_endpoint_of_weight_ne_zero (Mixed.step (discrete E))
        (Mixed.step_mono (discrete E)) 0 x p hn
      rw [hp.1] at hle
      omega
    · rfl
  rw [← (kernel_hasSum E t x y).tsum_eq]
  simp [hz]

/-- Full-state Chapman--Kolmogorov. The infinite sum has the exact finite
support given by the endpoint-containing box. -/
theorem kernel_comp_tsum (E : Environment) (t u : ℝ≥0) (x y : ℕ) :
    kernel E (t + u) x y = ∑' z, kernel E t x z * kernel E u z y := by
  let B := max x y + 1
  let i : Fin B := ⟨x, by dsimp [B]; omega⟩
  let j : Fin B := ⟨y, by dsimp [B]; omega⟩
  have h := kernel_comp E B t u i j
  change kernel E (t + u) x y = _ at h
  rw [h]
  have hz (z : ℕ) (hn : z ∉ Set.range (Fin.val : Fin B → ℕ)) :
      kernel E t x z * kernel E u z y = 0 := by
    have hB : B ≤ z := by
      by_contra hc
      exact hn ⟨⟨z, by omega⟩, rfl⟩
    rw [kernel_eq_zero_of_lt E u z y (by dsimp [B] at hB; omega), mul_zero]
  exact ((Fin.val_injective.hasSum_iff hz).mp (hasSum_fintype
    (fun z : Fin B => kernel E t x z.val * kernel E u z.val y))).tsum_eq.symm

/-- The finite generator is independent of the chosen uniformization ceiling. -/
theorem generatorMatrix_congr (E F : Environment) (h : E.rate = F.rate) (B : ℕ) :
    generatorMatrix E B = generatorMatrix F B := by
  ext i j
  simp only [generatorMatrix_apply, h]

/-- Different admissible clock ceilings give exactly the same transition law. -/
theorem kernel_ceiling_independent (E F : Environment) (h : E.rate = F.rate)
    (t : ℝ≥0) (x y : ℕ) : kernel E t x y = kernel F t x y := by
  let B := max x y + 1
  let i : Fin B := ⟨x, by dsimp [B]; omega⟩
  let j : Fin B := ⟨y, by dsimp [B]; omega⟩
  change kernel E t i.val j.val = kernel F t i.val j.val
  rw [kernel_eq_flow E B, kernel_eq_flow F B, flow_eq_exp_generator,
    flow_eq_exp_generator, generatorMatrix_congr E F h B]

end PureBirth
