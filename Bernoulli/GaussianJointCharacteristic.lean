module
public import Bernoulli.GaussianGrowingCharacteristic

/-! Independence and finite-product estimates for all particle numbers. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail

 theorem norm_prod_sub_prod_le_sum {ι : Type} (s : Finset ι) (f g : ι → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i - g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hfs (i : ι) (hi : i ∈ s) := hf i (Finset.mem_insert_of_mem hi)
    have hgs (i : ι) (hi : i ∈ s) := hg i (Finset.mem_insert_of_mem hi)
    have hpg : ‖∏ i ∈ s, g i‖ ≤ 1 := by
      rw [norm_prod]
      have hh := Finset.prod_le_prod₀ (fun i (_ : i ∈ s) => norm_nonneg (g i)) hgs
      simpa only [Finset.prod_const_one] using hh
    have he : f a * (∏ i ∈ s, f i) - g a * (∏ i ∈ s, g i) =
        f a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) + (f a - g a) * ∏ i ∈ s, g i := by ring
    rw [he]
    have hh := norm_add_le (f a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i)) ((f a - g a) * ∏ i ∈ s, g i)
    rw [norm_mul, norm_mul] at hh
    have h₁ := mul_le_mul (hf a (Finset.mem_insert_self _ _)) (ih hfs hgs) (norm_nonneg _) zero_le_one
    have h₂ := mul_le_mul_of_nonneg_left hpg (norm_nonneg (f a - g a))
    simp only [one_mul, mul_one] at h₁ h₂
    exact hh.trans (by linarith)

namespace GaussianModel
variable {T : Type} [SemilatticeSup T] [Nonempty T] (M : GaussianModel T)

noncomputable def jointCharacteristic {N : ℕ} (t : T) (x : Fin N → ℕ)
    (u : EuclideanSpace ℝ (Fin N)) : ℂ :=
  ∫ y : Fin N → ℕ, Complex.exp (I * ((∑ i, u i * (stationaryShift M.scales M.family.phase t (y i)).re : ℝ) : ℂ))
    ∂Measure.pi (fun i => M.law t (x i))

 theorem jointCharacteristic_eq_prod {N : ℕ} (t : T) (x : Fin N → ℕ)
    (u : EuclideanSpace ℝ (Fin N)) : M.jointCharacteristic t x u = ∏ i, M.characteristic t (x i) (u i) := by
  have (i : Fin N) := M.probability t (x i)
  have he (y : Fin N → ℕ) : Complex.exp (I * ((∑ i, u i * (stationaryShift M.scales M.family.phase t (y i)).re : ℝ) : ℂ)) =
      ∏ i, M.oscillation t (u i) (y i) := by
    rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    rw [oscillation, Complex.ofReal_mul]
    congr 1
    ring
  unfold jointCharacteristic
  simp_rw [he]
  exact integral_fintype_prod_eq_prod (fun i m => M.oscillation t (u i) m)

 theorem gaussian_prod {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) :
    (∏ i, ((Real.exp (-(u i) ^ 2 / 2) : ℝ) : ℂ)) = ((Real.exp (-‖u‖ ^ 2 / 2) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_prod, ← Real.exp_sum, EuclideanSpace.real_norm_sq_eq]
  congr 2
  simp_rw [neg_div]
  rw [Finset.sum_neg_distrib, Finset.sum_div]

 theorem joint_characteristic_growing {N : ℕ} (x : Fin N → ℕ) :
    ∀ᶠ t in atTop, ∀ u : EuclideanSpace ℝ (Fin N), (∀ i, |u i| ≤ M.scales.gaussianFrequency t) →
      ‖M.jointCharacteristic t x u - ((Real.exp (-‖u‖ ^ 2 / 2) : ℝ) : ℂ)‖ ≤
        (N : ℝ) * M.scales.gamma t ^ (1 / 4 : ℝ) := by
  have ht : ∀ᶠ t in atTop, ∀ i : Fin N, ∀ u : ℝ, |u| ≤ M.scales.gaussianFrequency t →
      ‖M.characteristic t (x i) u - ((Real.exp (-u ^ 2 / 2) : ℝ) : ℂ)‖ ≤ M.scales.gamma t ^ (1 / 4 : ℝ) :=
    Filter.eventually_all.mpr (fun i => M.characteristic_growing (x i))
  filter_upwards [ht] with t ht u hu
  rw [M.jointCharacteristic_eq_prod, ← gaussian_prod u]
  have hh := norm_prod_sub_prod_le_sum Finset.univ
    (fun i : Fin N => M.characteristic t (x i) (u i))
    (fun i : Fin N => ((Real.exp (-(u i) ^ 2 / 2) : ℝ) : ℂ))
    (fun i _ => M.characteristic_norm_le_one t (x i) (u i))
    (fun i _ => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (u i)]))
  apply hh.trans
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => ht i (u i) (hu i))
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hs

 theorem joint_characteristic_growing_ball {N : ℕ} (x : Fin N → ℕ) :
    ∀ᶠ t in atTop, ∀ u : EuclideanSpace ℝ (Fin N), ‖u‖ ≤ M.scales.gaussianFrequency t →
      ‖M.jointCharacteristic t x u - ((Real.exp (-‖u‖ ^ 2 / 2) : ℝ) : ℂ)‖ ≤
        (N : ℝ) * M.scales.gamma t ^ (1 / 4 : ℝ) := by
  filter_upwards [M.joint_characteristic_growing x] with t ht u hu
  apply ht u
  intro i
  have hi : |u i| ≤ ‖u‖ := by simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le u i)
  exact hi.trans hu

end GaussianModel
end CollisionTail
