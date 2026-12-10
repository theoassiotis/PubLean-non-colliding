module
public import Bernoulli.Proposition32
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Summability of the one-time stretched-exponential bounds and the first
Borel--Cantelli lemma, without independence assumptions. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory
open scoped Topology
namespace CollisionTail

theorem summable_exp_of_sigma_sq_linear (σ : ℕ → ℝ) (hσ : ∀ n, 0 ≤ σ n)
    (d c : ℝ) (hd : 0 < d) (hc : 0 < c)
    (hlinear : ∀ᶠ n : ℕ in atTop, d * (n : ℝ) ≤ σ n ^ 2) :
    Summable (fun n => Real.exp (-c * σ n)) := by
  have hsqrt : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hlim := (Saddle.tendsto_power_exp 2 (1 / 2) (c * Real.sqrt d) (by norm_num) (mul_pos hc hsqrt)).comp
    tendsto_natCast_atTop_atTop
  have hsmall := hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  apply Summable.of_norm_bounded_eventually ((Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hlinear, hsmall, eventually_ge_atTop (1 : ℕ)] with n hn he hn₁
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hbound : Real.sqrt d * (n : ℝ) ^ (1 / 2 : ℝ) ≤ σ n := by
    rw [← Real.sqrt_eq_rpow]
    have hsq := Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity)
    have hdq := Real.sq_sqrt hd.le
    have hnon : 0 ≤ Real.sqrt d * Real.sqrt (n : ℝ) := by positivity
    have heprod : (Real.sqrt d * Real.sqrt (n : ℝ)) ^ 2 = d * (n : ℝ) := by rw [mul_pow, hdq, hsq]
    nlinarith [heprod, hσ n]
  have hexp : Real.exp (-c * σ n) ≤ Real.exp (-(c * Real.sqrt d) * (n : ℝ) ^ (1 / 2 : ℝ)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hprod : (n : ℝ) ^ 2 * Real.exp (-c * σ n) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hexp (sq_nonneg (n : ℝ))
    simp only [Real.rpow_two, Function.comp_apply] at he
    exact hh.trans he.le
  rw [Real.rpow_neg hnpos.le, Real.rpow_two]
  rw [← one_div]
  exact (le_div_iff₀ (sq_pos_of_pos hnpos)).mpr (by nlinarith [hprod])

theorem ae_eventually_of_summable_real {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (bad : ℕ → Set Ω)
    (hs : Summable (fun n => μ.real (bad n))) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ bad n := by
  apply ae_eventually_notMem
  have he (n : ℕ) : ENNReal.ofReal (μ.real (bad n)) = μ (bad n) :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  simpa only [he] using hs.tsum_ofReal_ne_top

theorem ae_eventually_of_exp_bound {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (bad : ℕ → Set Ω)
    (σ : ℕ → ℝ) (hσ : ∀ n, 0 ≤ σ n) (d c M : ℝ) (hd : 0 < d) (hc : 0 < c)
    (hlinear : ∀ᶠ n : ℕ in atTop, d * (n : ℝ) ≤ σ n ^ 2)
    (hbound : ∀ᶠ n in atTop, μ.real (bad n) ≤ M * Real.exp (-c * σ n)) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ bad n := by
  apply ae_eventually_of_summable_real
  apply Summable.of_norm_bounded_eventually
    ((summable_exp_of_sigma_sq_linear σ hσ d c hd hc hlinear).mul_left M)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hbound] with n hn
  simpa only [Real.norm_eq_abs, abs_of_nonneg (measureReal_nonneg)] using hn

end CollisionTail
