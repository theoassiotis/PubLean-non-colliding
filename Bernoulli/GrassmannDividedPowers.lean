module
public import Bernoulli.GrassmannIntegration
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Divided powers of the exterior area solve the ordered-integral recursion. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology Matrix.Norms.Operator
namespace GaussianVandermonde

theorem hasDerivAt_pow_of_commute {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {g : ℝ → A} {g' : A} {x : ℝ} (hg : HasDerivAt g g' x)
    (hcomm : Commute (g x) g') (n : ℕ) :
    HasDerivAt (fun t => g t ^ n) ((n : ℝ) • (g x ^ (n - 1) * g')) x := by
  convert hg.fun_pow' n using 1
  have he : ∀ i ∈ Finset.range n,
      g x ^ (n.pred - i) * g' * g x ^ i = g x ^ (n - 1) * g' := by
    intro i hi
    rw [mul_assoc, (hcomm.symm.pow_right i).eq, ← mul_assoc, ← pow_add]
    have hi' := Finset.mem_range.mp hi
    have heq : n.pred - i + i = n - 1 := by rw [Nat.pred_eq_sub_one]; omega
    rw [heq]
  rw [Finset.sum_congr rfl he]
  simp only [Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]

noncomputable def evenPrimitive {N : ℕ} (f : ℝ → Space N) (m : ℕ) (x : ℝ) : GrassmannMatrix N :=
  (m.factorial : ℝ)⁻¹ • area f x ^ m

noncomputable def oddPrimitive {N : ℕ} (f : ℝ → Space N) (m : ℕ) (x : ℝ) : GrassmannMatrix N :=
  evenPrimitive f m x * primitive f x

theorem evenPrimitive_zero {N : ℕ} (f : ℝ → Space N) (x : ℝ) : evenPrimitive f 0 x = 1 := by
  simp [evenPrimitive]

theorem evenPrimitive_hasDerivAt {N : ℕ} {f : ℝ → Space N}
    (hf : Integrable f) (hc : Continuous f) (m : ℕ) (x : ℝ) :
    HasDerivAt (evenPrimitive f (m + 1)) (oddPrimitive f m x * curve f x) x := by
  have hcomm := (area_commutes_primitive hf hc x).mul_right (area_commutes_curve hf hc x)
  have hd := (hasDerivAt_pow_of_commute (area_hasDerivAt hf hc x) hcomm (m + 1)).const_smul
    (((m + 1).factorial : ℝ)⁻¹)
  have hfac : (((m + 1).factorial : ℝ)⁻¹) * ((m + 1 : ℕ) : ℝ) = (m.factorial : ℝ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
    field_simp
  simpa only [evenPrimitive, oddPrimitive, Nat.add_sub_cancel, smul_smul, hfac,
    smul_mul_assoc, mul_assoc] using! hd

theorem oddPrimitive_mul_curve_mul_primitive {N : ℕ} {f : ℝ → Space N}
    (hf : Integrable f) (m : ℕ) (x : ℝ) :
    oddPrimitive f m x * curve f x * primitive f x = 0 := by
  simp only [oddPrimitive, mul_assoc,
    primitive_curve_primitive_zero hf, mul_zero]

theorem oddPrimitive_hasDerivAt {N : ℕ} {f : ℝ → Space N}
    (hf : Integrable f) (hc : Continuous f) (m : ℕ) (x : ℝ) :
    HasDerivAt (oddPrimitive f m) (evenPrimitive f m x * curve f x) x := by
  cases m with
  | zero =>
    unfold oddPrimitive
    simp only [evenPrimitive_zero, one_mul]
    exact primitive_hasDerivAt hf hc x
  | succ m =>
    have hd := (evenPrimitive_hasDerivAt hf hc m x).mul (primitive_hasDerivAt hf hc x)
    change HasDerivAt (oddPrimitive f (m + 1))
      (oddPrimitive f m x * curve f x * primitive f x + evenPrimitive f (m + 1) x * curve f x) x at hd
    simpa only [oddPrimitive_mul_curve_mul_primitive hf, zero_add] using hd

theorem evenPrimitive_tendsto_bot {N : ℕ} (f : ℝ → Space N) (m : ℕ) :
    Tendsto (evenPrimitive f (m + 1)) atBot (𝓝 0) := by
  have hh := (leftPrimitive_tendsto_bot
    (f := fun t => primitive f t * curve f t)).pow (m + 1)
  simpa only [evenPrimitive, area, zero_pow (Nat.succ_ne_zero m), smul_zero] using!
    hh.const_smul (((m + 1).factorial : ℝ)⁻¹)

theorem oddPrimitive_tendsto_bot {N : ℕ} (f : ℝ → Space N) (m : ℕ) :
    Tendsto (oddPrimitive f m) atBot (𝓝 0) := by
  cases m with
  | zero =>
      unfold oddPrimitive
      simp only [evenPrimitive_zero, one_mul]
      exact leftPrimitive_tendsto_bot
  | succ m => simpa only [oddPrimitive, primitive, mul_zero] using!
      (evenPrimitive_tendsto_bot f m).mul (leftPrimitive_tendsto_bot (f := curve f))

end GaussianVandermonde
