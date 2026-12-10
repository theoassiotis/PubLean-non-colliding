module

public import Bernoulli.MixedContour
public import Bernoulli.ContourSeries
public import Bernoulli.PureBirthSemigroup

/-! The continuous-time circle contour representation, obtained by Poissonization. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Complex Metric Inhomogeneous
open scoped NNReal

namespace PureBirth

noncomputable def discreteContour (E : Environment) (C : Contour.RateCircle E.rate) :
    Mixed.Contour (discrete E) where
  toRateCircle := C
  denominator_ne_zero := by intros; simp [discrete]

theorem discrete_spectralProduct (E : Environment) (r n : ℕ) (w : ℂ) :
    Mixed.spectralProduct (discrete E) r n w = (1 - (E.ceiling⁻¹ : ℂ) * w) ^ n := by
  simp [Mixed.spectralProduct, Mixed.multiplier, discrete]

/-- Proposition 2.1, continuous time, on every positively oriented circle strictly
containing all spatial rates. No distinctness or lower uniform rate bound is needed. -/
theorem proposition_2_1 (E : Environment) (C : Contour.RateCircle E.rate)
    (t : ℝ≥0) (x y : ℕ) :
    (kernel E t x y : ℂ) =
      Contour.kernel E.rate C (fun w => Complex.exp (-(t : ℂ) * w)) x y := by
  let a := clockRate E * t
  let q (w : ℂ) := rho E.rate x w / rho E.rate (y + 1) w
  let b (w : ℂ) := 1 - (E.ceiling⁻¹ : ℂ) * w
  have hq : ContinuousOn q (sphere C.center C.radius) :=
    (rho_differentiable E.rate x).continuous.continuousOn.div
      (rho_differentiable E.rate (y + 1)).continuous.continuousOn
      (fun _ hw => C.rho_ne_zero (fun k => (E.rate_pos k).ne') _ hw)
  obtain ⟨K, hK⟩ := (isCompact_sphere C.center C.radius).exists_bound_of_continuousOn hq
  let A := max K 0
  let D := 1 + E.ceiling⁻¹ * (‖C.center‖ + C.radius)
  have hc0 := E.ceiling_pos.le
  have hcInv : 0 ≤ E.ceiling⁻¹ := inv_nonneg.mpr hc0
  have hrad := C.radius_pos.le
  have hA : 0 ≤ A := le_max_right _ _
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hb (w : ℂ) (hw : w ∈ sphere C.center C.radius) : ‖b w‖ ≤ D := by
    have hn : ‖w‖ ≤ ‖C.center‖ + C.radius := by
      have h := norm_add_le (w - C.center) C.center
      rw [sub_add_cancel, mem_sphere_iff_norm.mp hw] at h
      linarith
    calc
      ‖b w‖ ≤ ‖(1 : ℂ)‖ + ‖(E.ceiling⁻¹ : ℂ) * w‖ := norm_sub_le _ _
      _ = 1 + E.ceiling⁻¹ * ‖w‖ := by
        simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]
      _ ≤ D := by
        dsimp [D]
        linarith [mul_le_mul_of_nonneg_left hn hcInv]
  let f (n : ℕ) (w : ℂ) := q w * ((poissonWeight a n : ℂ) * b w ^ n)
  have hf (n : ℕ) : ContinuousOn (f n) (sphere C.center C.radius) := by
    exact hq.mul (continuousOn_const.mul
      (((continuousOn_const.sub (continuousOn_const.mul continuousOn_id))).pow n))
  have hbound (n : ℕ) (w : ℂ) (hw : w ∈ sphere C.center C.radius) :
      ‖f n w‖ ≤ A * (poissonWeight a n * D ^ n) := by
    have hqA : ‖q w‖ ≤ A := (hK w hw).trans (le_max_left _ _)
    have hp := poissonWeight_nonneg a n
    dsimp only [f]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
    gcongr
    exact hb w hw
  have hpoint (w : ℂ) : HasSum (fun n => f n w)
      (q w * Complex.exp (-(t : ℂ) * w)) := by
    have he : (a : ℂ) * (b w - 1) = -(t : ℂ) * w := by
      have hc : (E.ceiling : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr E.ceiling_pos.ne'
      change ((E.ceiling * (t : ℝ) : ℝ) : ℂ) *
        (1 - (E.ceiling⁻¹ : ℂ) * w - 1) = -(t : ℂ) * w
      push_cast
      field_simp
      ring
    have h := (poisson_power_hasSum a (b w)).mul_left (q w)
    rw [he] at h
    exact h
  have hI := Contour.hasSum_circleIntegral C.radius_pos.le hf
    ((poisson_power_summable a D).mul_left A) hbound (fun w _ => hpoint w)
  let p : ℂ := -(E.rate y : ℂ)⁻¹ * (2 * Real.pi * I)⁻¹
  have hsum := hI.mul_left p
  have hterms (n : ℕ) : p * (∮ w in C(C.center, C.radius), f n w) =
      (poissonWeight a n : ℂ) * (Mixed.kernel (discrete E) 0 n x y : ℂ) := by
    rw [Mixed.proposition_2_1 (discrete E) (discreteContour E C)]
    have hs : Mixed.spectralProduct (discrete E) 0 n = fun w => b w ^ n :=
      funext (discrete_spectralProduct E 0 n)
    rw [hs]
    change p * (∮ w in C(C.center, C.radius), q w * ((poissonWeight a n : ℂ) * b w ^ n)) =
      (poissonWeight a n : ℂ) *
        (p * ∮ w in C(C.center, C.radius), q w * b w ^ n)
    have heq : (fun w => q w * ((poissonWeight a n : ℂ) * b w ^ n)) =
        fun w => (poissonWeight a n : ℂ) * (q w * b w ^ n) := by funext w; ring
    rw [heq, circleIntegral.integral_const_mul]
    ring
  simp only [hterms] at hsum
  have hk := Complex.ofRealCLM.hasSum (kernel_hasSum E t x y)
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul] at hk
  exact hk.unique hsum

/-- Poissonization also proves independence of the chosen enclosing circle. -/
theorem contour_independent (E : Environment) (C D : Contour.RateCircle E.rate)
    (t : ℝ≥0) (x y : ℕ) :
    Contour.kernel E.rate C (fun w => Complex.exp (-(t : ℂ) * w)) x y =
      Contour.kernel E.rate D (fun w => Complex.exp (-(t : ℂ) * w)) x y := by
  rw [← proposition_2_1 E C, ← proposition_2_1 E D]

end PureBirth
