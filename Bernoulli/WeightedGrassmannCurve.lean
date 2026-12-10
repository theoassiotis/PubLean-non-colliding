module
public import Bernoulli.GaussianSkewPairing

/-! Finite linear combinations of scalar curves and their exterior areas. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology Matrix.Norms.Operator
namespace GaussianVandermonde

noncomputable def weightedCurve {ι : Type*} [Fintype ι] {N : ℕ}
    (w : ι → ℝ → ℝ) (u : ι → Space N) (t : ℝ) : Space N := ∑ i, w i t • u i

theorem weightedCurve_integrable {ι : Type*} [Fintype ι] {N : ℕ}
    {w : ι → ℝ → ℝ} (u : ι → Space N) (hi : ∀ i, Integrable (w i)) :
    Integrable (weightedCurve w u) :=
  integrable_finsetSum _ (fun i _ => (hi i).smul_const (u i))

theorem weightedCurve_continuous {ι : Type*} [Fintype ι] {N : ℕ}
    {w : ι → ℝ → ℝ} (u : ι → Space N) (hc : ∀ i, Continuous (w i)) :
    Continuous (weightedCurve w u) :=
  continuous_finsetSum _ (fun i _ => (hc i).smul continuous_const)

theorem curve_weightedCurve {ι : Type*} [Fintype ι] {N : ℕ}
    (w : ι → ℝ → ℝ) (u : ι → Space N) (t : ℝ) :
    curve (weightedCurve w u) t = ∑ i, w i t • creation N (u i) := by
  simp only [curve, weightedCurve, map_sum, map_smul]
  rfl

theorem primitive_weightedCurve {ι : Type*} [Fintype ι] {N : ℕ}
    {w : ι → ℝ → ℝ} (u : ι → Space N) (hi : ∀ i, Integrable (w i)) (t : ℝ) :
    primitive (weightedCurve w u) t = ∑ i, leftPrimitive (w i) t • creation N (u i) := by
  rw [primitive_eq_creation (weightedCurve_integrable u hi)]
  unfold leftPrimitive weightedCurve
  rw [integral_finsetSum _ (fun i _ => (hi i).integrableOn.smul_const (u i))]
  simp only [integral_smul_const, map_sum, map_smul]

theorem total_curve_weightedCurve {ι : Type*} [Fintype ι] {N : ℕ}
    {w : ι → ℝ → ℝ} (u : ι → Space N) (hi : ∀ i, Integrable (w i)) :
    (∫ t, curve (weightedCurve w u) t) = ∑ i, (∫ t, w i t) • creation N (u i) := by
  simp_rw [curve_weightedCurve]
  rw [integral_finsetSum _ (fun i _ => (hi i).smul_const _)]
  simp only [integral_smul_const]

theorem total_area_weightedCurve {ι : Type*} [Fintype ι] {N : ℕ}
    {w : ι → ℝ → ℝ} (u : ι → Space N) (hi : ∀ i, Integrable (w i)) (hc : ∀ i, Continuous (w i)) :
    (∫ t, primitive (weightedCurve w u) t * curve (weightedCurve w u) t) =
      ∑ i, ∑ j, scalarPair (w i) (w j) • (creation N (u i) * creation N (u j)) := by
  have hI : ∀ i j, Integrable (fun t => (leftPrimitive (w i) t * w j t) •
      (creation N (u i) * creation N (u j))) := fun i j =>
    (primitive_product_integrable (hi i) (hc i) (hi j) (hc j)).smul_const _
  have hpoint : ∀ t, primitive (weightedCurve w u) t * curve (weightedCurve w u) t =
      ∑ i, ∑ j, (leftPrimitive (w i) t * w j t) • (creation N (u i) * creation N (u j)) := by
    intro t
    rw [primitive_weightedCurve u hi, curve_weightedCurve, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]
  simp_rw [hpoint]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hI i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hI i j)]
  simp only [integral_smul_const, scalarPair]

theorem sum_creation_product {ι κ : Type*} [Fintype ι] [Fintype κ] {N : ℕ}
    (a : ι → ℝ) (u : ι → Space N) (b : κ → ℝ) (v : κ → Space N) :
    creation N (∑ i, a i • u i) * creation N (∑ j, b j • v j) =
      ∑ i, ∑ j, (a i * b j) • (creation N (u i) * creation N (v j)) := by
  simp only [map_sum, map_smul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]

end GaussianVandermonde
