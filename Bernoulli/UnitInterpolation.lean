module
public import Bernoulli.UnitBirthTail

/-! Continuous-time localization between integer sampling times. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter
open scoped Topology NNReal
namespace CollisionTail

structure UnitLocalizationCertificate (E : Spatial) (C : Cesaro E.rate) (κ : ℝ) (n : ℕ) : Prop where
  gamma_nonneg : ∀ s ∈ Icc (n : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0), 0 ≤ (E.scales C).gamma s
  gamma_order : ∀ s ∈ Icc (n : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0),
    (E.scales C).gamma ((n + 1 : ℕ) : ℝ≥0) ≤ (E.scales C).gamma s
  variance_order : ∀ s ∈ Icc (n : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0),
    (E.scales C).sigma ((n + 1 : ℕ) : ℝ≥0) ^ 2 / 2 ≤ (E.scales C).sigma s ^ 2
  margin : (⌈(E.scales C).sigma (n : ℝ≥0)⌉₊ : ℝ) + E.unitCentreBound C ≤
    κ * (E.scales C).gamma ((n + 1 : ℕ) : ℝ≥0) * (E.scales C).sigma ((n + 1 : ℕ) : ℝ≥0) ^ 2
  wider : ∀ s ∈ Icc (n : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0),
    (8 * κ) * (E.scales C).gamma s ≤ Real.sqrt ((E.scales C).gamma s)

theorem Spatial.unit_localization_eventually (E : Spatial) (C : Cesaro E.rate) (κ : ℝ) (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, UnitLocalizationCertificate E C κ n := by
  let S := E.scales C
  have hm := E.mean_tendsto C
  have hΛ := C.Λ_pos
  have hD : 0 < E.unitCentreBound C := by dsimp [unitCentreBound]; positivity
  have hpos := S.gamma_pos_eventually hm
  have hroot := (S.sqrt_gamma_tendsto_zero hm).eventually
    (gt_mem_nhds (inv_pos.mpr (show 0 < 8 * κ by positivity)))
  have hmargin := (S.gamma_mul_sigma_tendsto hm).eventually (eventually_ge_atTop ((E.unitCentreBound C + 2) / κ))
  have hsigma := (S.sigma_tendsto hm).eventually (eventually_ge_atTop (1 : ℝ))
  have hvar : ∀ᶠ s in atTop, E.unitVarianceBound C ≤ S.sigma s ^ 2 :=
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (S.sigma_tendsto hm)).eventually
      (eventually_ge_atTop (E.unitVarianceBound C))
  obtain ⟨Tγ, hTγ⟩ := S.gamma_antitone_eventually hm
  obtain ⟨T₀, hT⟩ := eventually_atTop.mp (hpos.and (hroot.and (hmargin.and (hsigma.and hvar))))
  filter_upwards [nnreal_nat_tendsto.eventually (eventually_ge_atTop (T₀ ⊔ Tγ))] with n hn
  let q : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0)
  have hnq : (n : ℝ≥0) ≤ q := by dsimp [q]; exact_mod_cast Nat.le_succ n
  have hqn : q ≤ (n : ℝ≥0) + 1 := by simp [q, Nat.cast_add, Nat.cast_one]
  have hns : T₀ ≤ (n : ℝ≥0) := le_sup_left.trans hn
  have hq := hT q (hns.trans hnq)
  have hnon : 0 ≤ S.sigma (n : ℝ≥0) := Real.sqrt_nonneg _
  have hceil := (Nat.ceil_lt_add_one hnon).le
  have hsig := E.sigma_monotone C hnq
  have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hκ).mp hq.2.2.1) (show 0 ≤ S.sigma q from Real.sqrt_nonneg _)
  have hmargin' : (⌈S.sigma (n : ℝ≥0)⌉₊ : ℝ) + E.unitCentreBound C ≤ κ * S.gamma q * S.sigma q ^ 2 := by
    nlinarith [hq.2.2.2.1]
  refine ⟨?_, ?_, ?_, hmargin', ?_⟩
  · intro s hs
    exact (hT s (hns.trans hs.1)).1.le
  · intro s hs
    exact hTγ s ((le_sup_right.trans hn).trans hs.1) q hs.2
  · intro s hs
    have hunit : q ≤ s + 1 := hqn.trans (add_le_add hs.1 le_rfl)
    have hv := E.unit_variance_bound C s q hs.2 hunit
    have hsvar := (hT s (hns.trans hs.1)).2.2.2.2
    nlinarith
  · intro s hs
    have hh := hT s (hns.trans hs.1)
    have hm := mul_le_mul_of_nonneg_left hh.2.1.le (show 0 ≤ 8 * κ by positivity)
    rw [mul_inv_cancel₀ (show 8 * κ ≠ 0 by positivity)] at hm
    have ht := mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg (S.gamma s))
    nlinarith [Real.sq_sqrt hh.1.le]

theorem UnitLocalizationCertificate.interpolate (E : Spatial) (C : Cesaro E.rate) (κ : ℝ) (hκ : 0 < κ)
    (n : ℕ) (D : UnitLocalizationCertificate E C κ n) (X : ℝ≥0 → ℕ) (hX : Monotone X)
    (hendpoint : |(X ((n + 1 : ℕ) : ℝ≥0) : ℝ) - ((E.scales C).centre ((n + 1 : ℕ) : ℝ≥0) : ℝ)| <
      κ * (E.scales C).gamma ((n + 1 : ℕ) : ℝ≥0) * (E.scales C).sigma ((n + 1 : ℕ) : ℝ≥0) ^ 2)
    (hjump : ¬X (n : ℝ≥0) + ⌈(E.scales C).sigma (n : ℝ≥0)⌉₊ ≤ X ((n + 1 : ℕ) : ℝ≥0)) :
    ∀ s ∈ Icc (n : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0), (E.scales C).inWindow s (X s) := by
  let S := E.scales C
  let q : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0)
  intro s hs
  have hmono₁ : (X (n : ℝ≥0) : ℝ) ≤ (X s : ℝ) := by exact_mod_cast hX hs.1
  have hmono₂ : (X s : ℝ) ≤ (X q : ℝ) := by exact_mod_cast hX hs.2
  have hj : (X q : ℝ) < (X (n : ℝ≥0) : ℝ) + (⌈S.sigma (n : ℝ≥0)⌉₊ : ℝ) := by
    exact_mod_cast (lt_of_not_ge hjump)
  have hunit : q ≤ s + 1 := by
    have hn : ((n + 1 : ℕ) : ℝ≥0) = (n : ℝ≥0) + 1 := by simp
    dsimp [q]
    rw [hn]
    exact add_le_add hs.1 le_rfl
  have hc := E.unit_centre_bound C s q hs.2 hunit
  have htri : |(X s : ℝ) - (S.centre s : ℝ)| ≤
      |(X s : ℝ) - (X q : ℝ)| + |(X q : ℝ) - (S.centre q : ℝ)| +
        |(S.centre q : ℝ) - (S.centre s : ℝ)| := by
    have h₁ := abs_add_le ((X s : ℝ) - (X q : ℝ)) ((X q : ℝ) - (S.centre q : ℝ))
    have h₂ := abs_add_le ((X s : ℝ) - (S.centre q : ℝ)) ((S.centre q : ℝ) - (S.centre s : ℝ))
    simp only [sub_add_sub_cancel] at h₁ h₂
    linarith
  rw [abs_of_nonpos (sub_nonpos.mpr hmono₂), abs_of_nonneg hc.1] at htri
  have hg := D.gamma_order s hs
  have hv := D.variance_order s hs
  have hγ := D.gamma_nonneg s hs
  have hqγ : 0 ≤ S.gamma q := D.gamma_nonneg q ⟨by dsimp [q]; exact_mod_cast Nat.le_succ n, le_rfl⟩
  have hwidth : 4 * κ * S.gamma q * S.sigma q ^ 2 ≤ 8 * κ * S.gamma s * S.sigma s ^ 2 := by
    have h₁ := mul_le_mul_of_nonneg_left hg (sq_nonneg (S.sigma q))
    have h₂ := mul_le_mul_of_nonneg_left hv hγ
    nlinarith [mul_le_mul_of_nonneg_left h₁ hκ.le, mul_le_mul_of_nonneg_left h₂ hκ.le]
  have hwide := mul_le_mul_of_nonneg_right (D.wider s hs) (sq_nonneg (S.sigma s))
  have hqwidth : 0 ≤ κ * S.gamma q * S.sigma q ^ 2 := by positivity
  dsimp [ScaleData.inWindow]
  have hm := D.margin
  change (⌈S.sigma (n : ℝ≥0)⌉₊ : ℝ) + E.unitCentreBound C ≤ κ * S.gamma q * S.sigma q ^ 2 at hm
  nlinarith

end CollisionTail
