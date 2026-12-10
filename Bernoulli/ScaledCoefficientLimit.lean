module
public import Bernoulli.Proposition211
public import Bernoulli.GaussianCutoffScales

/-! Normalized contour coefficients and a single uniform error scale,
equations (247)--(248) of Proposition 3.10. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter
open scoped Topology
namespace CollisionTail

noncomputable def gaussianCoefficient (n : ℕ) : ℂ :=
  if Even n then (-1 : ℂ) ^ (n / 2) * ((n - 1).doubleFactorial : ℂ) else 0

theorem gaussianCoefficient_zero : gaussianCoefficient 0 = 1 := by
  norm_num [gaussianCoefficient]

theorem gaussianCoefficient_even (k : ℕ) :
    gaussianCoefficient (2 * k) = (-1 : ℂ) ^ k * ((2 * k - 1).doubleFactorial : ℂ) := by
  simp [gaussianCoefficient]

theorem gaussianCoefficient_odd (n : ℕ) (hn : Odd n) : gaussianCoefficient n = 0 := by
  simp only [gaussianCoefficient, ite_eq_right (Nat.not_even_iff_odd.mpr hn)]

theorem ScaleData.sqrt_gamma_le_psi {T : Type} [SemilatticeSup T] [Nonempty T]
    (S : ScaleData T) (hm : Tendsto S.mean atTop atTop) :
    ∀ᶠ t in atTop, Real.sqrt (S.gamma t) ≤ S.psiG t := by
  simpa only [Real.rpow_zero, one_mul, zero_mul, Real.exp_zero, mul_one, Real.sqrt_eq_rpow] using
    S.log_exp_gamma_le_psi hm 0 (1 / 2) 0 0 (by norm_num) le_rfl (by norm_num)

noncomputable def DecouplingModel.scaledEta {T : Type} [SemilatticeSup T] [Nonempty T]
    (M : DecouplingModel T) (t : T) (m n : ℕ) : ℂ :=
  (M.scales.sigma t : ℂ) ^ n * M.eta t m n

theorem scale_inverse_power (s : ℝ) (hs : 0 < s) (n : ℕ) :
    (s : ℂ) ^ n * ((s ^ (-(n : ℝ)) : ℝ) : ℂ) = 1 := by
  rw [Real.rpow_neg hs.le, Real.rpow_natCast, Complex.ofReal_inv, Complex.ofReal_pow]
  exact mul_inv_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs.ne'))

theorem DecouplingModel.scaledEta_error {T : Type} [SemilatticeSup T] [Nonempty T]
    (M : DecouplingModel T) (R : CurvatureReplacementProperties M.scales M.phase) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, ∀ m, M.scales.inWindow t m →
      ‖M.scaledEta t m n - gaussianCoefficient n‖ ≤ C * M.scales.psiG t := by
  obtain ⟨heven, hodd⟩ := M.coefficient_estimates R
  by_cases hn : Even n
  · obtain ⟨k, hk⟩ := hn
    have hnk : n = 2 * k := by omega
    subst n
    simp only [← two_mul k]
    obtain ⟨C, hC, ht⟩ := heven k
    refine ⟨C, hC, ?_⟩
    filter_upwards [ht, M.scales.sigma_pos_eventually M.mean_tendsto,
      M.scales.sqrt_gamma_le_psi M.mean_tendsto] with t ht hσ hψ m hm
    have hinv := scale_inverse_power (M.scales.sigma t) hσ (2 * k)
    have hid : M.scaledEta t m (2 * k) - gaussianCoefficient (2 * k) =
      (M.scales.sigma t : ℂ) ^ (2 * k) *
        (M.eta t m (2 * k) - gaussianCoefficient (2 * k) *
          ((M.scales.sigma t ^ (-((2 * k : ℕ) : ℝ)) : ℝ) : ℂ)) := by
      unfold scaledEta
      linear_combination gaussianCoefficient (2 * k) * hinv
    rw [hid, norm_mul]
    have hbound := mul_le_mul_of_nonneg_left (ht m hm) (norm_nonneg ((M.scales.sigma t : ℂ) ^ (2 * k)))
    rw [← gaussianCoefficient_even] at hbound
    have he : ‖(M.scales.sigma t : ℂ) ^ (2 * k)‖ *
        (C * Real.sqrt (M.scales.gamma t) * M.scales.sigma t ^ (-((2 * k : ℕ) : ℝ))) =
        C * Real.sqrt (M.scales.gamma t) := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ,
        Real.rpow_neg hσ.le, Real.rpow_natCast]
      field_simp
    rw [he] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_left hψ hC.le)
  · have ho := Nat.not_even_iff_odd.mp hn
    obtain ⟨C, hC, ht⟩ := hodd n ho
    refine ⟨C, hC, ?_⟩
    filter_upwards [ht, M.scales.sigma_pos_eventually M.mean_tendsto,
      M.scales.sigma_inv_le_sqrt_gamma_eventually M.mean_tendsto,
      M.scales.sqrt_gamma_le_psi M.mean_tendsto] with t ht hσ ha hψ m hm
    rw [gaussianCoefficient_odd n ho, sub_zero, scaledEta, norm_mul]
    have hh := mul_le_mul_of_nonneg_left (ht m hm) (norm_nonneg ((M.scales.sigma t : ℂ) ^ n))
    have he : ‖(M.scales.sigma t : ℂ) ^ n‖ * (C * M.scales.sigma t ^ (-((n : ℝ) + 1))) =
        C * (M.scales.sigma t)⁻¹ := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ,
        neg_add, Real.rpow_add hσ, Real.rpow_neg_one,
        Real.rpow_neg hσ.le, Real.rpow_natCast]
      field_simp
    rw [he] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (ha.trans hψ) hC.le)

theorem ScaleData.psiG_le_one {T : Type} [SemilatticeSup T] [Nonempty T]
    (S : ScaleData T) (hm : Tendsto S.mean atTop atTop) :
    ∀ᶠ t in atTop, 0 < S.psiG t ∧ S.psiG t ≤ 1 := by
  filter_upwards [S.gaussianLogScale_pos_eventually hm] with t ht
  have hp : 0 < S.gaussianLogScale t := by linarith
  exact ⟨Real.rpow_pos_of_pos hp _, Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num)⟩

theorem DecouplingModel.scaledEta_uniform {T : Type} [SemilatticeSup T] [Nonempty T]
    (M : DecouplingModel T) (R : CurvatureReplacementProperties M.scales M.phase) (K : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ (∀ n ≤ K, ‖gaussianCoefficient n‖ ≤ B) ∧
      ∀ᶠ t in atTop, ∀ n ≤ K, ∀ m, M.scales.inWindow t m →
        ‖M.scaledEta t m n‖ ≤ B ∧
        ‖M.scaledEta t m n - gaussianCoefficient n‖ ≤ B * M.scales.psiG t := by
  classical
  choose C hC hE using fun n : Fin (K + 1) => M.scaledEta_error R n.val
  let B := 1 + ∑ n : Fin (K + 1), (C n + ‖gaussianCoefficient n.val‖)
  have hterm (n : Fin (K + 1)) : C n + ‖gaussianCoefficient n.val‖ ≤ B := by
    have hh := Finset.single_le_sum
      (fun i (_ : i ∈ Finset.univ) => add_nonneg (hC i).le (norm_nonneg (gaussianCoefficient i.val))) (Finset.mem_univ n)
    dsimp [B]
    linarith
  have hB : 1 ≤ B := by
    dsimp [B]
    have hh := Finset.sum_nonneg
      (fun i (_ : i ∈ Finset.univ) => add_nonneg (hC i).le (norm_nonneg (gaussianCoefficient i.val)))
    linarith
  refine ⟨B, hB, ?_, ?_⟩
  · intro n hn
    have hh := hterm ⟨n, Nat.lt_succ_of_le hn⟩
    have hp := hC ⟨n, Nat.lt_succ_of_le hn⟩
    linarith
  · filter_upwards [Filter.eventually_all.mpr hE, M.scales.psiG_le_one M.mean_tendsto]
      with t ht hψ n hn m hm
    let i : Fin (K + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
    have he := ht i m hm
    have hc := hC i
    have hb := hterm i
    have hCi : C i ≤ B := by linarith [norm_nonneg (gaussianCoefficient n)]
    have hnrm : ‖M.scaledEta t m n‖ ≤
        ‖M.scaledEta t m n - gaussianCoefficient n‖ + ‖gaussianCoefficient n‖ := by
      simpa only [sub_add_cancel] using norm_add_le
        (M.scaledEta t m n - gaussianCoefficient n) (gaussianCoefficient n)
    have he' : ‖M.scaledEta t m n - gaussianCoefficient n‖ ≤ C i * M.scales.psiG t := he
    have hb' : C i + ‖gaussianCoefficient n‖ ≤ B := hb
    refine ⟨hnrm.trans ?_, he'.trans (mul_le_mul_of_nonneg_right hCi hψ.1.le)⟩
    have hp := mul_le_mul_of_nonneg_left hψ.2 hc.le
    linarith

end CollisionTail
