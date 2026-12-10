module

public import Bernoulli.DiscreteDoobLaw
public import Mathlib.Analysis.Normed.Group.Tannery

/-! Scheffe convergence for discrete probability masses and every bounded
functional. Pointwise atom convergence is strengthened to an L1 statement. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Topology

namespace CollisionTail

theorem pmf_toReal_hasSum {S : Type} (p : PMF S) : HasSum (fun x => (p x).toReal) 1 := by
  simpa using WeightedPaths.hasSum_toReal_of_sum_eq _ _ p.tsum_coe (by simp)

theorem probability_mass_scheffe {I S : Type} {l : Filter I}
    (p : I → S → ℝ) (q : S → ℝ)
    (hp : ∀ n x, 0 ≤ p n x) (hq : ∀ x, 0 ≤ q x)
    (hpsum : ∀ n, HasSum (p n) 1) (hqsum : HasSum q 1)
    (hpoint : ∀ x, Tendsto (fun n => p n x) l (𝓝 (q x))) :
    Tendsto (fun n => ∑' x, |p n x - q x|) l (𝓝 0) := by
  have hmin (n : I) : Summable (fun x => min (p n x) (q x)) :=
    Summable.of_nonneg_of_le (fun x => le_min (hp n x) (hq x))
      (fun x => min_le_right _ _) hqsum.summable
  have hm : Tendsto (fun n => ∑' x, min (p n x) (q x)) l (𝓝 1) := by
    convert tendsto_tsum_of_dominated_convergence hqsum.summable
      (fun x => (hpoint x).min tendsto_const_nhds)
      (Eventually.of_forall fun n x => ?_) using 1
    · simp [hqsum.tsum_eq]
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hp n x) (hq x))]
      exact min_le_right _ _
  have he (n : I) : (∑' x, |p n x - q x|) = 2 - 2 * ∑' x, min (p n x) (q x) := by
    have ha (x : S) : |p n x - q x| = p n x + q x - 2 * min (p n x) (q x) := by
      rcases le_total (p n x) (q x) with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    simp_rw [ha]
    rw [((hpsum n).summable.add hqsum.summable).tsum_sub ((hmin n).mul_left 2),
      (hpsum n).summable.tsum_add hqsum.summable, tsum_mul_left,
      (hpsum n).tsum_eq, hqsum.tsum_eq]
    norm_num
  simp_rw [he]
  convert tendsto_const_nhds.sub (hm.const_mul 2) using 1
  norm_num

theorem mass_mul_bounded_summable {S : Type} (p F : S → ℝ) (B : ℝ)
    (hp : ∀ x, 0 ≤ p x) (hs : Summable p) (hF : ∀ x, |F x| ≤ B) :
    Summable (fun x => p x * F x) := by
  apply (hs.mul_right B).of_norm_bounded
  intro x
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hp x), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hF x) (hp x)

theorem probability_mass_bounded_functional {I S : Type} {l : Filter I}
    (p : I → S → ℝ) (q F : S → ℝ) (B : ℝ)
    (hp : ∀ n x, 0 ≤ p n x) (hq : ∀ x, 0 ≤ q x)
    (hpsum : ∀ n, HasSum (p n) 1) (hqsum : HasSum q 1)
    (hpoint : ∀ x, Tendsto (fun n => p n x) l (𝓝 (q x)))
    (hF : ∀ x, |F x| ≤ B) :
    Tendsto (fun n => ∑' x, p n x * F x) l (𝓝 (∑' x, q x * F x)) := by
  have hL := (probability_mass_scheffe p q hp hq hpsum hqsum hpoint).const_mul B
  simp only [mul_zero] at hL
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hL
  have hs₁ := mass_mul_bounded_summable (p n) F B (hp n) (hpsum n).summable hF
  have hs₂ := mass_mul_bounded_summable q F B hq hqsum.summable hF
  rw [← hs₁.tsum_sub hs₂]
  have hsabs : Summable (fun x => |p n x - q x|) := ((hpsum n).summable.sub hqsum.summable).abs
  calc
    _ ≤ ∑' x, B * |p n x - q x| := by
      apply (norm_tsum_le_tsum_norm (hs₁.sub hs₂).norm).trans
      apply Summable.tsum_le_tsum
      · intro x
        rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (hF x) (abs_nonneg _)).trans_eq (mul_comm _ _)
      · exact (hs₁.sub hs₂).norm
      · exact hsabs.mul_left B
    _ = B * ∑' x, |p n x - q x| := tsum_mul_left

end CollisionTail
