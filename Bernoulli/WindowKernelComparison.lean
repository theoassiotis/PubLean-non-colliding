module
public import Bernoulli.KilledExpectation
public import Bernoulli.WindowPolynomialMoment

/-! Pointwise comparison of the ordered kernel-ratio observable with the
chamber Vandermonde, on the actual endpoint window. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Inhomogeneous Complex Set Filter
open scoped Topology NNReal
namespace CollisionTail

theorem vandermonde_ofReal {N : ℕ} (v : Fin N → ℝ) :
    (Matrix.vandermonde (fun i => (v i : ℂ))).det = ((Matrix.vandermonde v).det : ℂ) := by
  have hh := RingHom.map_det Complex.ofRealHom (Matrix.vandermonde v)
  convert! hh.symm using 1
  congr 1
  ext i j
  simp [Matrix.vandermonde]

namespace KarlinMcGregorModel
variable {T : Type} [SemilatticeSup T] [Nonempty T] (M : KarlinMcGregorModel T)

noncomputable def orderedRatioObservable {N : ℕ} (t : T) (x : Fin N → ℕ)
    (F : EuclideanSpace ℝ (Fin N) → ℝ) (y : Fin N → ℕ) : ℂ := by
  classical
  exact if StrictMono y then (Matrix.of fun i j => M.decoupling.kernelRatio t (x i) (y j)).det *
    (F (stationaryVector M.scales M.family.phase t y) : ℂ) else 0

noncomputable def leadingObservable {N : ℕ} (t : T)
    (F : EuclideanSpace ℝ (Fin N) → ℝ) (y : Fin N → ℕ) : ℂ :=
  chamberVandermonde (stationaryVector M.scales M.family.phase t y) *
    (F (stationaryVector M.scales M.family.phase t y) : ℂ)

noncomputable def leadingScale {N : ℕ} (t : T) (x : Fin N → ℕ) : ℝ :=
  h M.scales.spatial.rate x * (M.scales.sigma t)⁻¹ ^ collisionDegree N

theorem window_pointwise_comparison {N : ℕ} (x : Fin N → ℕ)
    (F : EuclideanSpace ℝ (Fin N) → ℝ) (B : ℝ) (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) :
    ∃ C : ℝ, ∃ p : ℕ, 0 < C ∧ ∀ᶠ t in atTop, ∀ y : Fin N → ℕ,
      (∀ i, M.scales.inWindow t (y i)) →
      ‖M.orderedRatioObservable t x F y - (M.leadingScale t x : ℂ) * M.leadingObservable t F y‖ ≤
        C * M.scales.psiG t * (M.scales.sigma t)⁻¹ ^ collisionDegree N *
          (1 + ‖stationaryVector M.scales M.family.phase t y‖) ^ p := by
  classical
  obtain ⟨C, p, hC, ht⟩ := M.decoupling.kernel_determinant_limit M.curvature x
  simp only [M.same_scales, M.same_phase] at ht
  refine ⟨C * (B + 1), p, by positivity, ?_⟩
  filter_upwards [ht, M.ordering, M.stationary.shift_real_eventually,
    M.scales.psiG_le_one M.mean_tendsto] with t ht hord hreal hψ y hy
  let v := stationaryVector M.scales M.family.phase t y
  have hcoord (i : Fin N) : stationaryShift M.scales M.family.phase t (y i) = (v i : ℂ) := by
    apply Complex.ext
    · rfl
    · exact hreal (y i) (hy i)
  have hnorm (i : Fin N) : ‖stationaryShift M.scales M.family.phase t (y i)‖ ≤ 1 + ‖v‖ := by
    rw [hcoord, Complex.norm_real, Real.norm_eq_abs]
    have hh : |v i| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
    linarith
  have horder : StrictMono (fun i => v i) ↔ StrictMono y := by
    constructor <;> intro h i j hij
    · exact (hord _ _ (hy i) (hy j)).mp (h hij)
    · exact (hord _ _ (hy i) (hy j)).mpr (h hij)
  have hnonneg : 0 ≤ M.scales.psiG t * (M.scales.sigma t)⁻¹ ^ collisionDegree N * (1 + ‖v‖) ^ p := by
    have hs : 0 ≤ M.scales.sigma t := Real.sqrt_nonneg _
    exact mul_nonneg (mul_nonneg hψ.1.le (pow_nonneg (inv_nonneg.mpr hs) _)) (by positivity)
  have hchamber : chamberVandermonde (stationaryVector M.scales M.family.phase t y) =
      if StrictMono y then (vandermonde v : ℂ) else 0 := by
    rw [chamberVandermonde_eq]
    change (if StrictMono (fun i => v i) then (vandermonde v : ℂ) else 0) = _
    simp only [horder]
  have hlead : M.leadingObservable t F y =
      (if StrictMono y then (vandermonde v : ℂ) else 0) * (F v : ℂ) := by
    unfold leadingObservable
    rw [hchamber]
  by_cases hmono : StrictMono y
  · have hb := ht y (1 + ‖v‖) hy (by linarith [norm_nonneg v]) hnorm
    have hmat : (Matrix.vandermonde (fun j => stationaryShift M.scales M.family.phase t (y j))).det =
        (vandermonde v : ℂ) := by
      simp_rw [hcoord]
      exact vandermonde_ofReal (fun j => v j)
    rw [hmat] at hb
    have hid : M.orderedRatioObservable t x F y - (M.leadingScale t x : ℂ) * M.leadingObservable t F y =
      ((Matrix.of fun i j => M.decoupling.kernelRatio t (x i) (y j)).det -
        (h M.scales.spatial.rate x : ℂ) * (vandermonde v : ℂ) *
          ((M.scales.sigma t)⁻¹ : ℂ) ^ collisionDegree N) * (F v : ℂ) := by
      rw [hlead]
      simp only [orderedRatioObservable, ite_eq_left hmono, leadingScale,
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv]
      ring
    rw [hid, norm_mul, Complex.norm_real]
    have hbase : 0 ≤ C * M.scales.psiG t * (M.scales.sigma t)⁻¹ ^ collisionDegree N *
        (1 + ‖v‖) ^ p := by nlinarith only [mul_nonneg hC.le hnonneg]
    have hh := mul_le_mul hb (hF v) (norm_nonneg _) hbase
    have hh' := mul_le_mul_of_nonneg_right (show B ≤ B + 1 by linarith)
      (mul_nonneg hC.le hnonneg)
    nlinarith only [hh, hh']
  · rw [hlead]
    simp only [orderedRatioObservable, ite_eq_right hmono, zero_mul, mul_zero, sub_self, norm_zero]
    have hh := mul_nonneg (show 0 ≤ C * (B + 1) by positivity) hnonneg
    convert! hh using 1
    ring

end KarlinMcGregorModel
end CollisionTail
