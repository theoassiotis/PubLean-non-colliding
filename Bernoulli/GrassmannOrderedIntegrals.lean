module
public import Bernoulli.GrassmannDividedPowers
public import Bernoulli.GrassmannVolume

/-! The ordered-integral recursion and its divided-power solution.
No Gaussian moment or normalization assumption occurs in these identities. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology Matrix.Norms.Operator
namespace GaussianVandermonde

theorem norm_evenPrimitive_le {N : ℕ} {f : ℝ → Space N}
    (hf : Integrable f) (hc : Continuous f) (m : ℕ) (x : ℝ) :
    ‖evenPrimitive f m x‖ ≤ |(m.factorial : ℝ)⁻¹| *
      (∫ t, ‖primitive f t * curve f t‖) ^ m := by
  rw [evenPrimitive, norm_smul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _)
    (norm_leftPrimitive_le (primitive_curve_integrable hf hc) x) m)

theorem evenPrimitive_continuous {N : ℕ} {f : ℝ → Space N}
    (hf : Integrable f) (hc : Continuous f) (m : ℕ) : Continuous (evenPrimitive f m) := by
  have ha : Continuous (area f) := continuous_iff_continuousAt.mpr
    (fun x => (area_hasDerivAt hf hc x).continuousAt)
  exact (ha.pow m).const_smul ((m.factorial : ℝ)⁻¹)

theorem oddPrimitive_continuous {N : ℕ} {f : ℝ → Space N}
    (hf : Integrable f) (hc : Continuous f) (m : ℕ) : Continuous (oddPrimitive f m) :=
  (evenPrimitive_continuous hf hc m).mul
    (continuous_leftPrimitive (curve_integrable hf) (curve_continuous hc))

theorem integrable_mul_of_bounded_left {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {p q : ℝ → A} (hp : Continuous p) (hq : Continuous q) (hi : Integrable q)
    (C : ℝ) (hb : ∀ t, ‖p t‖ ≤ C) : Integrable (fun t => p t * q t) := by
  apply (hi.norm.const_mul C).mono' (hp.mul hq).aestronglyMeasurable
  filter_upwards with t
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _))

theorem evenPrimitive_curve_integrable {N : ℕ} {f : ℝ → Space N}
    (hf : Integrable f) (hc : Continuous f) (m : ℕ) :
    Integrable (fun t => evenPrimitive f m t * curve f t) :=
  integrable_mul_of_bounded_left (evenPrimitive_continuous hf hc m) (curve_continuous hc)
    (curve_integrable hf) _ (norm_evenPrimitive_le hf hc m)

theorem oddPrimitive_curve_integrable {N : ℕ} {f : ℝ → Space N}
    (hf : Integrable f) (hc : Continuous f) (m : ℕ) :
    Integrable (fun t => oddPrimitive f m t * curve f t) := by
  apply integrable_mul_of_bounded_left (oddPrimitive_continuous hf hc m) (curve_continuous hc)
    (curve_integrable hf)
    (|(m.factorial : ℝ)⁻¹| * (∫ t, ‖primitive f t * curve f t‖) ^ m * (∫ t, ‖curve f t‖))
  intro t
  exact (norm_mul_le _ _).trans (mul_le_mul (norm_evenPrimitive_le hf hc m t)
    (norm_leftPrimitive_le (curve_integrable hf) t) (norm_nonneg _) (by positivity))

theorem leftPrimitive_even_curve {N : ℕ} {f : ℝ → Space N}
    (hf : Integrable f) (hc : Continuous f) (m : ℕ) (x : ℝ) :
    leftPrimitive (fun t => evenPrimitive f m t * curve f t) x = oddPrimitive f m x := by
  simpa only [leftPrimitive, sub_zero] using
    integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ => oddPrimitive_hasDerivAt hf hc m t)
      (evenPrimitive_curve_integrable hf hc m).integrableOn (oddPrimitive_tendsto_bot f m)

theorem leftPrimitive_odd_curve {N : ℕ} {f : ℝ → Space N}
    (hf : Integrable f) (hc : Continuous f) (m : ℕ) (x : ℝ) :
    leftPrimitive (fun t => oddPrimitive f m t * curve f t) x = evenPrimitive f (m + 1) x := by
  simpa only [leftPrimitive, sub_zero] using
    integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ => evenPrimitive_hasDerivAt hf hc m t)
      (oddPrimitive_curve_integrable hf hc m).integrableOn (evenPrimitive_tendsto_bot f m)

noncomputable def orderedPrimitive {N : ℕ} (f : ℝ → Space N) : ℕ → ℝ → GrassmannMatrix N
  | 0 => fun _ => 1
  | n + 1 => leftPrimitive (fun t => orderedPrimitive f n t * curve f t)

theorem orderedPrimitive_even_odd {N : ℕ} {f : ℝ → Space N}
    (hf : Integrable f) (hc : Continuous f) (m : ℕ) :
    orderedPrimitive f (2 * m) = evenPrimitive f m ∧
    orderedPrimitive f (2 * m + 1) = oddPrimitive f m := by
  induction m with
  | zero =>
    constructor
    · funext x
      simp [orderedPrimitive, evenPrimitive]
    · funext x
      simp [orderedPrimitive, oddPrimitive, evenPrimitive, primitive]
  | succ m ih =>
    have heven : orderedPrimitive f (2 * (m + 1)) = evenPrimitive f (m + 1) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, orderedPrimitive, ih.2]
      funext x
      exact leftPrimitive_odd_curve hf hc m x
    refine ⟨heven, ?_⟩
    rw [orderedPrimitive, heven]
    funext x
    exact leftPrimitive_even_curve hf hc (m + 1) x

end GaussianVandermonde
