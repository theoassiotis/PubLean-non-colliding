module
public import Bernoulli.GaussianLimitStatement
public import Mathlib.Topology.MetricSpace.Lipschitz

/-! Polynomial norm and Lipschitz bounds on balls, with product closure.
This supplies the full test class needed for the chamber Vandermonde. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set
open scoped NNReal
namespace CollisionTail

structure PolynomialGaussianTest {E : Type*} [NormedAddCommGroup E]
    (f : E → ℂ) (q : ℕ) where
  continuous : Continuous f
  C : ℝ
  positive : 0 < C
  bound : ∀ R, 1 ≤ R → ∀ v, ‖v‖ ≤ R → ‖f v‖ ≤ C * R ^ q
  lipschitz : ∀ R, 1 ≤ R → ∀ v w, ‖v‖ ≤ R → ‖w‖ ≤ R →
    ‖f v - f w‖ ≤ C * R ^ q * ‖v - w‖

namespace PolynomialGaussianTest
variable {E : Type*} [NormedAddCommGroup E]

def one : PolynomialGaussianTest (fun _ : E => (1 : ℂ)) 0 where
  continuous := continuous_const
  C := 1
  positive := zero_lt_one
  bound := by intros; simp
  lipschitz := by intros; simp

def mul {f g : E → ℂ} {p q : ℕ} (hf : PolynomialGaussianTest f p)
    (hg : PolynomialGaussianTest g q) : PolynomialGaussianTest (fun v => f v * g v) (p + q) where
  continuous := hf.continuous.mul hg.continuous
  C := 2 * hf.C * hg.C
  positive := by have := hf.positive; have := hg.positive; positivity
  bound := by
    intro R hR v hv
    rw [norm_mul, pow_add]
    have hb := mul_le_mul (hf.bound R hR v hv) (hg.bound R hR v hv)
      (norm_nonneg _) (mul_nonneg hf.positive.le (pow_nonneg (by linarith) _))
    have hnn : 0 ≤ hf.C * hg.C * (R ^ p * R ^ q) := by
      have := hf.positive; have := hg.positive; positivity
    nlinarith
  lipschitz := by
    intro R hR v w hv hw
    have hid : f v * g v - f w * g w = f v * (g v - g w) + (f v - f w) * g w := by ring
    rw [hid]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, pow_add]
    have h₁ := mul_le_mul (hf.bound R hR v hv) (hg.lipschitz R hR v w hv hw)
      (norm_nonneg _) (mul_nonneg hf.positive.le (pow_nonneg (by linarith) _))
    have h₂ := mul_le_mul (hf.lipschitz R hR v w hv hw) (hg.bound R hR w hw)
      (norm_nonneg _) (by have := hf.positive; positivity)
    nlinarith

noncomputable def prod {ι : Type*} (s : Finset ι) (f : ι → E → ℂ) (q : ι → ℕ)
    (hf : ∀ i ∈ s, PolynomialGaussianTest (f i) (q i)) :
    PolynomialGaussianTest (fun v => ∏ i ∈ s, f i v) (∑ i ∈ s, q i) := by
  classical
  have hex : Nonempty (PolynomialGaussianTest (fun v => ∏ i ∈ s, f i v) (∑ i ∈ s, q i)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨by simpa only [Finset.prod_empty, Finset.sum_empty] using (one (E := E))⟩
    | @insert i s hi ih =>
      apply Nonempty.intro
      have hs := Classical.choice (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
      simpa only [Finset.prod_insert hi, Finset.sum_insert hi] using
        ((hf i (Finset.mem_insert_self _ _)).mul hs)
  exact Classical.choice hex

def of_bounded_lipschitz (f : E → ℝ) (B : ℝ) (L : ℝ≥0)
    (hb : ∀ v, ‖f v‖ ≤ B) (hl : LipschitzWith L f) :
    PolynomialGaussianTest (fun v => (f v : ℂ)) 0 where
  continuous := Complex.continuous_ofReal.comp hl.continuous
  C := |B| + L + 1
  positive := by have := L.coe_nonneg; positivity
  bound := by
    intro R _ v _
    simpa only [pow_zero, mul_one, Complex.norm_real, Real.norm_eq_abs] using
      (hb v).trans (show B ≤ |B| + L + 1 by linarith [le_abs_self B, L.coe_nonneg])
  lipschitz := by
    intro R _ v w _ _
    rw [pow_zero, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hh := hl.dist_le_mul v w
    rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg B]) (norm_nonneg _))

def gaussianTest {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℂ} {q : ℕ}
    (hf : PolynomialGaussianTest f q) : GaussianTest f where
  continuous := hf.continuous
  C := hf.C
  C_pos := hf.positive
  q := q
  q_nonneg := Nat.cast_nonneg q
  growth := by
    intro v
    rw [Real.rpow_natCast]
    by_cases h : ‖v‖ ≤ 1
    · have hh := hf.bound 1 le_rfl v h
      simp only [one_pow, mul_one] at hh
      exact hh.trans (by have := hf.positive; nlinarith [pow_nonneg (norm_nonneg v) q])
    · have hh := hf.bound ‖v‖ (le_of_not_ge h) v le_rfl
      exact hh.trans (by have := hf.positive; nlinarith)
  local_lipschitz := by
    intro R hR v w hvw
    rw [Real.rpow_natCast]
    exact (hf.lipschitz R hR v w ((le_max_left _ _).trans hvw) ((le_max_right _ _).trans hvw)).trans
      (by have := hf.positive; nlinarith [norm_nonneg (v - w)])

end PolynomialGaussianTest
end CollisionTail
