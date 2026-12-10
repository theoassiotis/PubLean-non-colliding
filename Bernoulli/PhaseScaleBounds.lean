module

public import Bernoulli.ScaleRegimes
public import Bernoulli.PrefixBounds

/-! Uniform endpoint and centering estimates for Proposition 2.3. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped Topology NNReal

namespace CollisionTail.ScaleData

noncomputable def slope {T : Type} (S : ScaleData T) (t : T) (m : ℕ) : ℝ :=
  PrefixBounds.sum (fun k => (S.spatial.rate k)⁻¹) m - S.mean t

noncomputable def curvature {T : Type} (S : ScaleData T) (t : T) (m : ℕ) : ℝ :=
  S.spatial.secondSum m - S.correction t

/-- The finite-time endpoint window C_t of the source. -/
def inWindow {T : Type} [Preorder T] (S : ScaleData T) (t : T) (m : ℕ) : Prop :=
  |(m : ℝ) - (S.centre t : ℝ)| ≤ Real.sqrt (S.gamma t) * S.sigma t ^ 2

/-- Definition 2.2 uses the real power gamma^(1/2), equal to sqrt gamma. -/
theorem inWindow_paper {T : Type} [Preorder T] (S : ScaleData T) (t : T) (m : ℕ) :
    S.inWindow t m ↔ |(m : ℝ) - (S.centre t : ℝ)| ≤ (S.gamma t) ^ (1 / 2 : ℝ) * S.sigma t ^ 2 := by
  rw [inWindow, Real.sqrt_eq_rpow]

noncomputable def lowerSlope {T : Type} (S : ScaleData T) (t : T) (m : ℕ) : ℝ :=
  if S.centre t ≤ m then S.spatial.bounds.B₁⁻¹ else S.spatial.bounds.L⁻¹

noncomputable def upperSlope {T : Type} (S : ScaleData T) (t : T) (m : ℕ) : ℝ :=
  if S.centre t ≤ m then S.spatial.bounds.L⁻¹ else S.spatial.bounds.B₁⁻¹

/-- The current empirical error is bounded by the actual tail supremum in gamma. -/
theorem empirical_le_gamma_eventually {T : Type} [SemilatticeSup T] [Nonempty T]
    (S : ScaleData T) (hm : Tendsto S.mean atTop atTop) :
    ∀ᶠ t in atTop, |reciprocalAverage S.spatial.rate (S.centre t) - S.cesaro.Λ| ≤ S.gamma t := by
  let f := fun t => |reciprocalAverage S.spatial.rate (S.centre t) - S.cesaro.Λ|
  have hf : Tendsto f atTop (𝓝 0) := by
    simpa only [f, Function.comp_apply, sub_self, abs_zero] using
      ((S.cesaro.limit.comp (S.centre_tendsto hm)).sub_const S.cesaro.Λ).abs
  obtain ⟨T₀, hT⟩ := eventually_atTop.mp
    (hf.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  filter_upwards [eventually_ge_atTop T₀] with t ht
  have hb : BddAbove (f '' Ici t) := ⟨1, by
    rintro _ ⟨s, hs, rfl⟩
    exact (hT s (ht.trans hs)).le⟩
  exact (le_csSup hb (show f t ∈ f '' Ici t from ⟨t, le_rfl, rfl⟩)).trans (le_max_left _ _)

theorem centre_error_bound {T : Type} [Preorder T] (S : ScaleData T) (t : T)
    (hγ : |reciprocalAverage S.spatial.rate (S.centre t) - S.cesaro.Λ| ≤ S.gamma t) :
    |S.slope t (S.centre t)| ≤ S.gamma t * ((S.centre t : ℝ) + 1) + 3 * S.cesaro.Λ / 2 := by
  have hr := S.centre_rounding t
  have hround : |(S.centre t : ℝ) + 1 - S.centreReal t| ≤ 3 / 2 := by
    rw [abs_le] at hr ⊢
    constructor <;> linarith
  have hn : (S.centre t : ℝ) + 1 ≠ 0 := by positivity
  have hsum : PrefixBounds.sum (fun k => (S.spatial.rate k)⁻¹) (S.centre t) =
      reciprocalAverage S.spatial.rate (S.centre t) * ((S.centre t : ℝ) + 1) := by
    unfold PrefixBounds.sum reciprocalAverage
    push_cast
    field_simp
  have hmean : S.mean t = S.cesaro.Λ * S.centreReal t := by
    dsimp [centreReal]
    field_simp [S.cesaro.Λ_pos.ne']
  have heq : S.slope t (S.centre t) =
      (reciprocalAverage S.spatial.rate (S.centre t) - S.cesaro.Λ) * ((S.centre t : ℝ) + 1) +
        S.cesaro.Λ * ((S.centre t : ℝ) + 1 - S.centreReal t) := by
    unfold slope
    rw [hsum, hmean]
    ring
  rw [heq]
  calc
    _ ≤ |reciprocalAverage S.spatial.rate (S.centre t) - S.cesaro.Λ| * ((S.centre t : ℝ) + 1) +
        S.cesaro.Λ * |(S.centre t : ℝ) + 1 - S.centreReal t| := by
      simpa only [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (S.centre t : ℝ) + 1),
        abs_of_pos S.cesaro.Λ_pos] using abs_add_le
        ((reciprocalAverage S.spatial.rate (S.centre t) - S.cesaro.Λ) * ((S.centre t : ℝ) + 1))
        (S.cesaro.Λ * ((S.centre t : ℝ) + 1 - S.centreReal t))
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hγ (show 0 ≤ (S.centre t : ℝ) + 1 by positivity),
      mul_le_mul_of_nonneg_left hround S.cesaro.Λ_pos.le]

/-- The first assertion of Proposition 2.3(ii), uniformly over all endpoints. -/
theorem slope_bounds_eventually {T : Type} [SemilatticeSup T] [Nonempty T]
    (S : ScaleData T) (hm : Tendsto S.mean atTop atTop) :
    ∀ᶠ t in atTop, ∀ m : ℕ,
      S.lowerSlope t m * ((m : ℝ) - S.centre t) -
        2 * S.gamma t * (S.centre t : ℝ) - 3 * S.cesaro.Λ / 2 ≤ S.slope t m ∧
      S.slope t m ≤ S.upperSlope t m * ((m : ℝ) - S.centre t) +
        2 * S.gamma t * (S.centre t : ℝ) + 3 * S.cesaro.Λ / 2 := by
  filter_upwards [S.empirical_le_gamma_eventually hm, S.gamma_pos_eventually hm,
    (S.centre_tendsto hm).eventually_ge_atTop 1] with t ht hγ hz m
  have herr := S.centre_error_bound t ht
  have hcast : (1 : ℝ) ≤ S.centre t := by exact_mod_cast hz
  have hd := PrefixBounds.difference (fun k => (S.spatial.rate k)⁻¹)
    S.spatial.bounds.B₁⁻¹ S.spatial.bounds.L⁻¹ S.spatial.reciprocal_bounds m (S.centre t)
  rw [abs_le] at herr
  dsimp [slope, lowerSlope, upperSlope] at *
  constructor <;> nlinarith [hd.1, hd.2]

/-- The curvature at zero changes only through the endpoint of the spatial sum. -/
theorem curvature_displacement {T : Type} (S : ScaleData T) (t : T) (m : ℕ) :
    |S.curvature t m - S.variance t| ≤ S.spatial.bounds.L⁻¹ ^ 2 * |(m : ℝ) - S.centre t| := by
  have hf (k : ℕ) : 0 ≤ ((S.spatial.rate k)⁻¹) ^ 2 ∧
      ((S.spatial.rate k)⁻¹) ^ 2 ≤ S.spatial.bounds.L⁻¹ ^ 2 :=
    ⟨sq_nonneg _, pow_le_pow_left₀ (inv_nonneg.mpr (S.spatial.rate_pos k).le)
      (S.spatial.reciprocal_bounds k).2 2⟩
  have h := PrefixBounds.abs_difference _ (S.spatial.bounds.L⁻¹ ^ 2) hf m (S.centre t)
  convert h using 1
  congr 1
  dsimp [curvature, variance, Spatial.secondSum, PrefixBounds.sum]
  ring

/-- Window version of (76), after sigma^2 has become the variance. -/
theorem curvature_window {T : Type} [Preorder T] (S : ScaleData T) (t : T) (m : ℕ)
    (hsq : S.sigma t ^ 2 = S.variance t) (hm : S.inWindow t m) :
    |S.curvature t m - S.sigma t ^ 2| ≤
      S.spatial.bounds.L⁻¹ ^ 2 * Real.sqrt (S.gamma t) * S.sigma t ^ 2 := by
  rw [hsq]
  calc
    _ ≤ S.spatial.bounds.L⁻¹ ^ 2 * |(m : ℝ) - S.centre t| := S.curvature_displacement t m
    _ ≤ _ := by simpa only [← hsq, mul_assoc] using mul_le_mul_of_nonneg_left hm (sq_nonneg _)

theorem sqrt_gamma_tendsto_zero {T : Type} [SemilatticeSup T] [Nonempty T]
    (S : ScaleData T) (hm : Tendsto S.mean atTop atTop) :
    Tendsto (fun t => Real.sqrt (S.gamma t)) atTop (𝓝 0) := by
  convert! Real.continuous_sqrt.continuousAt.tendsto.comp (S.gamma_tendsto_zero hm) using 1
  rw [Real.sqrt_zero]

theorem gamma_le_sqrt_eventually {T : Type} [SemilatticeSup T] [Nonempty T]
    (S : ScaleData T) (hm : Tendsto S.mean atTop atTop) :
    ∀ᶠ t in atTop, S.gamma t ≤ Real.sqrt (S.gamma t) := by
  filter_upwards [S.gamma_pos_eventually hm, S.gamma_lt_one_eventually hm] with t hpos hone
  have hs := Real.sq_sqrt hpos.le
  have hn := Real.sqrt_nonneg (S.gamma t)
  nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr hone.le)]

/-- Uniform counting bound on the source endpoint window. -/
theorem window_size_eventually {T : Type} [SemilatticeSup T] [Nonempty T]
    (S : ScaleData T) (hm : Tendsto S.mean atTop atTop) (clock : T → ℝ)
    (a : ℝ) (ha : 0 < a) (hclock : ∀ t, a * clock t ≤ S.mean t) :
    ∀ᶠ t in atTop, ∀ m : ℕ, S.inWindow t m →
      (m : ℝ) + 1 + clock t ≤ (3 + 2 * S.cesaro.Λ / a) * (S.centre t : ℝ) := by
  have hC1 : 0 < (2 * S.upperConstant)⁻¹ :=
    inv_pos.mpr (mul_pos (by norm_num) S.upperConstant_pos)
  have hsmall := (S.sqrt_gamma_tendsto_zero hm).eventually (gt_mem_nhds hC1)
  filter_upwards [hsmall, S.centre_sigma_comparison hm,
    (S.centre_tendsto hm).eventually_ge_atTop 1] with t hsmall hcomp hz m hmwin
  have hcast : (1 : ℝ) ≤ S.centre t := by exact_mod_cast hz
  have hwidth : Real.sqrt (S.gamma t) * S.sigma t ^ 2 ≤ (S.centre t : ℝ) :=
    (mul_le_mul_of_nonneg_right hsmall.le (sq_nonneg _)).trans hcomp.1
  have hmupper : (m : ℝ) + 1 ≤ 3 * (S.centre t : ℝ) := by
    have h := (abs_le.mp hmwin).2
    linarith
  have ht : clock t ≤ (2 * S.cesaro.Λ / a) * (S.centre t : ℝ) := by
    have hmean := S.mean_le_centre t
    have h := hclock t
    have hh : clock t ≤ (2 * S.cesaro.Λ * (S.centre t : ℝ)) / a := by
      apply (le_div_iff₀ ha).mpr
      nlinarith [S.cesaro.Λ_pos]
    convert hh using 1
    ring
  nlinarith

/-- The strengthened first-derivative bound in Proposition 2.3(ii).
The constant C1 is (2*upperConstant)^-1 from the shared scale comparison. -/
theorem slope_window_eventually {T : Type} [SemilatticeSup T] [Nonempty T]
    (S : ScaleData T) (hm : Tendsto S.mean atTop atTop) :
    ∀ᶠ t in atTop, ∀ m : ℕ, S.inWindow t m →
      |S.slope t m| ≤ (S.spatial.bounds.L⁻¹ * (2 * S.upperConstant) + 2) *
        Real.sqrt (S.gamma t) * (S.centre t : ℝ) + 3 * S.cesaro.Λ / 2 := by
  filter_upwards [S.empirical_le_gamma_eventually hm, S.gamma_pos_eventually hm,
    S.gamma_le_sqrt_eventually hm, S.sigma_sq_eventually hm,
    (S.centre_tendsto hm).eventually_ge_atTop 1] with t ht hγ hγsqrt hsq hz m hmwin
  have hz' : (1 : ℝ) ≤ S.centre t := by exact_mod_cast hz
  have herr := S.centre_error_bound t ht
  have hd := PrefixBounds.abs_difference (fun k => (S.spatial.rate k)⁻¹)
    S.spatial.bounds.L⁻¹ (fun k => ⟨inv_nonneg.mpr (S.spatial.rate_pos k).le,
      (S.spatial.reciprocal_bounds k).2⟩) m (S.centre t)
  have hsigma : S.sigma t ^ 2 ≤ 2 * S.upperConstant * (S.centre t : ℝ) := by
    have h := S.variance_upper t
    nlinarith [S.upperConstant_pos]
  have hlinv : 0 ≤ S.spatial.bounds.L⁻¹ := inv_nonneg.mpr S.spatial.bounds.L_pos.le
  have hsqrt := Real.sqrt_nonneg (S.gamma t)
  have habs : |S.slope t m| ≤ S.spatial.bounds.L⁻¹ *
      |(m : ℝ) - S.centre t| + |S.slope t (S.centre t)| := by
    have heq : S.slope t m =
        (PrefixBounds.sum (fun k => (S.spatial.rate k)⁻¹) m -
          PrefixBounds.sum (fun k => (S.spatial.rate k)⁻¹) (S.centre t)) + S.slope t (S.centre t) := by
      dsimp [slope]; ring
    rw [heq]
    exact (abs_add_le _ _).trans (add_le_add hd le_rfl)
  have hw := mul_le_mul_of_nonneg_left hmwin hlinv
  have hs := mul_le_mul_of_nonneg_left hsigma (mul_nonneg hlinv hsqrt)
  have hg := mul_le_mul_of_nonneg_right hγsqrt (show 0 ≤ (S.centre t : ℝ) by positivity)
  nlinarith

end CollisionTail.ScaleData
