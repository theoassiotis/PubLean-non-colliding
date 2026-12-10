module
public import Bernoulli.Theorem120Paper

/-! The inclusive reciprocal-rate coordinates of Corollary 1.21 and their
polynomially weighted comparison with the stationary coordinates. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Inhomogeneous Complex Set Filter
open scoped Topology NNReal
namespace CollisionTail

noncomputable def reciprocalShift {T : Type} (S : ScaleData T) (t : T) (m : ℕ) : ℝ :=
  (PrefixBounds.sum (fun k => (S.spatial.rate k)⁻¹) m - S.cesaro.Λ * S.centre t) / S.sigma t

noncomputable def reciprocalVector {T : Type} {N : ℕ} (S : ScaleData T)
    (t : T) (y : Fin N → ℕ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i => reciprocalShift S t (y i))

theorem reciprocalShift_eq_slope {T : Type} (S : ScaleData T) (t : T) (m : ℕ) :
    reciprocalShift S t m = S.slope t m / S.sigma t +
      (S.mean t - S.cesaro.Λ * S.centre t) / S.sigma t := by
  unfold reciprocalShift ScaleData.slope
  ring

theorem ScaleData.rounding_mean_bound {T : Type} (S : ScaleData T) (t : T) :
    |S.mean t - S.cesaro.Λ * S.centre t| ≤ S.cesaro.Λ / 2 := by
  have h := mul_le_mul_of_nonneg_left (S.centre_rounding t) S.cesaro.Λ_pos.le
  have he : S.mean t - S.cesaro.Λ * S.centre t =
      -S.cesaro.Λ * ((S.centre t : ℝ) - S.centreReal t) := by
    unfold ScaleData.centreReal
    field_simp [S.cesaro.Λ_pos.ne']
    ring
  rw [he, abs_mul, abs_neg, abs_of_pos S.cesaro.Λ_pos]
  linarith

theorem euclidean_norm_le_sum_abs {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    ‖v‖ ≤ ∑ i, |v i| := by
  have hh := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |v i|)
    (fun _ _ => abs_nonneg _)
  simp only [sq_abs, ← EuclideanSpace.real_norm_sq_eq] at hh
  nlinarith [norm_nonneg v, Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (v i))]

namespace GaussianModel
variable {T : Type} [SemilatticeSup T] [Nonempty T] (M : GaussianModel T)

theorem reciprocal_error_pointwise : ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in atTop, ∀ m,
    M.scales.inWindow t m →
      |reciprocalShift M.scales t m - (stationaryShift M.scales M.family.phase t m).re| ≤
        K * Real.sqrt (M.scales.gamma t) * (1 + |M.scales.slope t m / M.scales.sigma t| ^ 2) := by
  obtain ⟨CA, A, hCA, hA, ht⟩ := M.stationary.shift_slope_error_eventually M.family M.properties M.mean_tendsto
  let K := M.scales.cesaro.Λ / 2 + 4 * CA + 4 * A + 1
  refine ⟨K, by dsimp [K]; have := M.scales.cesaro.Λ_pos; positivity, ?_⟩
  filter_upwards [ht, M.scales.sigma_pos_eventually M.mean_tendsto,
    M.scales.sigma_inv_le_sqrt_gamma_eventually M.mean_tendsto] with t ht hσ hi m hm
  let a := |M.scales.slope t m / M.scales.sigma t|
  let ε := Real.sqrt (M.scales.gamma t)
  have ha : 0 ≤ a := abs_nonneg _
  have hε : 0 ≤ ε := Real.sqrt_nonneg _
  have hr : |(M.scales.mean t - M.scales.cesaro.Λ * M.scales.centre t) / M.scales.sigma t| ≤
      M.scales.cesaro.Λ / 2 * ε := by
    rw [abs_div, abs_of_pos hσ, div_eq_mul_inv]
    exact mul_le_mul (M.scales.rounding_mean_bound t) hi (inv_nonneg.mpr hσ.le)
      (by have := M.scales.cesaro.Λ_pos; positivity)
  have hn := ht m hm
  have he : 4 * CA * |M.scales.slope t m| ^ 2 / M.scales.sigma t ^ 3 +
      2 * A * ε * |M.scales.slope t m| / M.scales.sigma t =
      (4 * CA * (M.scales.sigma t)⁻¹) * a ^ 2 + 2 * A * ε * a := by
    dsimp [a]
    rw [abs_div, abs_of_pos hσ]
    field_simp
  rw [he, abs_sub_comm] at hn
  have hn' := mul_le_mul_of_nonneg_left hi (show 0 ≤ 4 * CA * a ^ 2 by positivity)
  have hab : a ≤ 1 + a ^ 2 := by nlinarith [sq_nonneg (a - 1)]
  have hsum := abs_add_le (M.scales.slope t m / M.scales.sigma t -
    (stationaryShift M.scales M.family.phase t m).re)
    ((M.scales.mean t - M.scales.cesaro.Λ * M.scales.centre t) / M.scales.sigma t)
  have he' : reciprocalShift M.scales t m - (stationaryShift M.scales M.family.phase t m).re =
      (M.scales.slope t m / M.scales.sigma t - (stationaryShift M.scales M.family.phase t m).re) +
        (M.scales.mean t - M.scales.cesaro.Λ * M.scales.centre t) / M.scales.sigma t := by
    rw [reciprocalShift_eq_slope]; ring
  rw [he']
  apply hsum.trans
  have haa := mul_le_mul_of_nonneg_left hab (show 0 ≤ 2 * A * ε by positivity)
  change _ ≤ K * ε * (1 + a ^ 2)
  dsimp [K]
  have hCAε := mul_nonneg hCA.le hε
  have hAε := mul_nonneg hA.le hε
  nlinarith only [hn, hr, hn', haa, mul_nonneg hε (sq_nonneg a), hε,
    hCAε, hAε, mul_nonneg hAε (sq_nonneg a),
    mul_nonneg hCAε (sq_nonneg a), mul_nonneg hε ha, mul_nonneg M.scales.cesaro.Λ_pos.le (mul_nonneg hε (sq_nonneg a))]

/-- A polynomially weighted L1 comparison. The fourth slope moment absorbs
    the product by Young's inequality; no division by a survival probability
    is used here. -/
theorem reciprocal_error_weighted_moment {N : ℕ} (x : Fin N → ℕ) (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
      IntegrableOn (fun y => (1 + ‖stationaryVector M.scales M.family.phase t y‖) ^ p *
        ‖reciprocalVector M.scales t y - stationaryVector M.scales M.family.phase t y‖)
        (M.productWindow t) (M.productLaw t x) ∧
      (∫ y in M.productWindow t, (1 + ‖stationaryVector M.scales M.family.phase t y‖) ^ p *
        ‖reciprocalVector M.scales t y - stationaryVector M.scales M.family.phase t y‖
          ∂M.productLaw t x) ≤ C * Real.sqrt (M.scales.gamma t) := by
  obtain ⟨K, hK, hpoint⟩ := M.reciprocal_error_pointwise
  obtain ⟨CP, hCP, hpol⟩ := M.window_polynomial_moment x (p * 2)
  choose D hD ht using fun i : Fin N => M.normalized_slope_moments (x i) 4 (by norm_num)
  let C := K * (∑ i, (CP + 2 + 2 * D i)) + 1
  have hsum : 0 ≤ ∑ i, (CP + 2 + 2 * D i) := Finset.sum_nonneg fun i _ => by have := hD i; positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  filter_upwards [hpoint, hpol, Filter.eventually_all.mpr ht] with t hpoint hpol ht
  let μ := M.productLaw t x
  let W := M.productWindow (N := N) t
  let P := fun y : Fin N → ℕ => (1 + ‖stationaryVector M.scales M.family.phase t y‖) ^ p
  let a := fun (i : Fin N) (y : Fin N → ℕ) => |M.scales.slope t (y i) / M.scales.sigma t|
  let ε := Real.sqrt (M.scales.gamma t)
  have hε : 0 ≤ ε := Real.sqrt_nonneg _
  have (i : Fin N) := M.probability t (x i)
  have hlaw : HasCoordinateLaws μ id (fun i => M.law t (x i)) := HasCoordinateLaws.pi _
  have hi (i : Fin N) : Integrable (fun y => a i y ^ 4) μ := hlaw.integrable i _ (ht i).1
  have hb (i : Fin N) : (∫ y, a i y ^ 4 ∂μ) ≤ D i := by
    exact (hlaw.integral i (fun m => |M.scales.slope t m / M.scales.sigma t| ^ 4)).trans_le (ht i).2
  have hiP : IntegrableOn (fun y => P y ^ 2) W μ := by simpa only [P, pow_mul] using hpol.1
  have hbP : (∫ y in W, P y ^ 2 ∂μ) ≤ CP := by simpa only [P, pow_mul] using hpol.2
  let g := fun y => ∑ i, (P y ^ 2 + 2 + 2 * a i y ^ 4)
  have hiP2 : IntegrableOn (fun y => P y ^ 2 + 2) W μ := hiP.add (integrable_const 2)
  have hiTerm (i : Fin N) : IntegrableOn (fun y => P y ^ 2 + 2 + 2 * a i y ^ 4) W μ :=
    hiP2.add ((hi i).integrableOn.const_mul 2)
  have hiG : IntegrableOn g W μ := integrable_finsetSum _ (fun i _ => hiTerm i)
  have hbG : (∫ y in W, g y ∂μ) ≤ ∑ i, (CP + 2 + 2 * D i) := by
    dsimp only [g]
    rw [integral_finsetSum _ (fun i _ => hiTerm i)]
    apply Finset.sum_le_sum
    intro i _
    rw [integral_add hiP2 ((hi i).integrableOn.const_mul 2),
      integral_add hiP (integrable_const 2), integral_const_mul, setIntegral_const, smul_eq_mul]
    have hmass : μ.real W ≤ 1 := measureReal_le_one
    have hs := (setIntegral_le_integral (s := W) (hi i) (Eventually.of_forall fun y => pow_nonneg (abs_nonneg _) 4)).trans (hb i)
    linarith
  have hpointG (y : Fin N → ℕ) (hy : y ∈ W) :
      P y * ‖reciprocalVector M.scales t y - stationaryVector M.scales M.family.phase t y‖ ≤ K * ε * g y := by
    have hv := euclidean_norm_le_sum_abs
      (reciprocalVector M.scales t y - stationaryVector M.scales M.family.phase t y)
    have hPi : 0 ≤ P y := by dsimp [P]; positivity
    apply (mul_le_mul_of_nonneg_left hv hPi).trans
    dsimp only [g]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hc := hpoint (y i) (hy i)
    change |(reciprocalVector M.scales t y - stationaryVector M.scales M.family.phase t y) i| ≤
      K * ε * (1 + a i y ^ 2) at hc
    have hh := mul_le_mul_of_nonneg_left hc hPi
    have hyoung : P y * (1 + a i y ^ 2) ≤ P y ^ 2 + 2 + 2 * a i y ^ 4 := by
      nlinarith [sq_nonneg (P y - (1 + a i y ^ 2)), sq_nonneg (a i y ^ 2 - 1)]
    have hh' := mul_le_mul_of_nonneg_left hyoung (mul_nonneg hK.le hε)
    nlinarith only [hh, hh']
  have hiDom := hiG.const_mul (K * ε)
  have hiErr : IntegrableOn (fun y => P y *
      ‖reciprocalVector M.scales t y - stationaryVector M.scales M.family.phase t y‖) W μ := by
    apply hiDom.mono' (measurable_of_countable _).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (M.productWindow_measurable t)] with y hy
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by dsimp [P]; positivity : 0 ≤ P y *
      ‖reciprocalVector M.scales t y - stationaryVector M.scales M.family.phase t y‖)] using hpointG y hy
  refine ⟨hiErr, ?_⟩
  have hh := integral_mono_ae hiErr hiDom (by
    filter_upwards [ae_restrict_mem (M.productWindow_measurable t)] with y hy
    exact hpointG y hy)
  rw [integral_const_mul] at hh
  have hh' := mul_le_mul_of_nonneg_left hbG (mul_nonneg hK.le hε)
  dsimp [C]
  nlinarith only [hh, hh', hε]

end GaussianModel
end CollisionTail
