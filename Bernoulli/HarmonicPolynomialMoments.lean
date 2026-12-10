module
public import Bernoulli.Corollary213Paper

/-! Polynomial moments needed for harmonicity of the killed transition. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous Polynomial
open scoped Topology NNReal
namespace CollisionTail

noncomputable def harmonicPolynomial (rate : ℕ → ℝ) (j m : ℕ) : ℝ :=
  (positivePolynomial rate m).coeff j

theorem harmonicPolynomial_nonneg (rate : ℕ → ℝ) (hr : ∀ k, 0 < rate k) (j m : ℕ) :
    0 ≤ harmonicPolynomial rate j m := by
  induction m generalizing j with
  | zero => cases j <;> simp [harmonicPolynomial, Polynomial.coeff_one]
  | succ m ih =>
    cases j with
    | zero => simp [harmonicPolynomial]
    | succ j =>
      change 0 ≤ (positivePolynomial rate (m + 1)).coeff (j + 1)
      rw [positivePolynomial_coeff_succ]
      exact add_nonneg (ih (j + 1)) (mul_nonneg (inv_nonneg.mpr (hr m).le) (ih j))

theorem positivePolynomial_eval_realRho (rate : ℕ → ℝ) (m : ℕ) (δ : ℝ) :
    (positivePolynomial rate m).eval δ = realRho rate m (-δ) := by
  simp only [positivePolynomial, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, realRho]
  apply Finset.prod_congr rfl
  intro k _
  ring

theorem harmonicPolynomial_exponential_bound (rate : ℕ → ℝ) (hr : ∀ k, 0 < rate k)
    (j m : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    harmonicPolynomial rate j m * δ ^ j ≤ realRho rate m (-δ) := by
  rw [← positivePolynomial_eval_realRho]
  by_cases hj : j ≤ (positivePolynomial rate m).natDegree
  · rw [Polynomial.eval_eq_sum_range]
    exact Finset.single_le_sum (s := Finset.range ((positivePolynomial rate m).natDegree + 1))
      (f := fun k => (positivePolynomial rate m).coeff k * δ ^ k) (a := j)
      (fun k _ => mul_nonneg (harmonicPolynomial_nonneg rate hr k m) (pow_nonneg hδ.le _))
      (Finset.mem_range.mpr (by omega))
  · have hz : harmonicPolynomial rate j m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hz, zero_mul, Polynomial.eval_eq_sum_range]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (harmonicPolynomial_nonneg rate hr k m) (pow_nonneg hδ.le _)

theorem Discrete.geometric_harmonicPolynomial_summable (E : Discrete) (t x j : ℕ) :
    Summable (fun m => Geometric.step E.toMixed.toGeometric t x m * harmonicPolynomial E.rate j m) := by
  let δ := E.bounds.U⁻¹ / 2
  have hδ : 0 < δ := by dsimp [δ]; exact half_pos (inv_pos.mpr E.bounds.U_pos)
  have hw : ‖((-(δ : ℝ) : ℝ) : ℂ) - (E.bounds.L : ℂ)‖ < E.bounds.L + E.bounds.U⁻¹ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith [E.bounds.L_pos])]
    dsimp [δ]
    linarith [inv_pos.mpr E.bounds.U_pos]
  have hs := Geometric.step_eigenfunction_summable_norm E.toMixed.toGeometric t x ((-δ : ℝ) : ℂ)
    E.bounds.L E.bounds.B₁ E.bounds.U E.bounds.U_pos
    (fun k => (E.rate_lower k).le) (fun k => (E.rate_upper k).le) (E.beta_upper t).le hw
  have hrhopos (m) : 0 < realRho E.rate m (-δ) := realRho_pos E.toSpatial m (-δ) (by linarith [E.bounds.L_pos])
  change Summable (fun m => ‖(Geometric.step E.toMixed.toGeometric t x m : ℂ) * rho E.rate m ((-δ : ℝ) : ℂ)‖) at hs
  have hs' : Summable (fun m => Geometric.step E.toMixed.toGeometric t x m * realRho E.rate m (-δ)) := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, rho_ofReal,
      abs_of_nonneg (Geometric.step_nonneg E.toMixed.toGeometric t x _), abs_of_pos (hrhopos _)] using hs
  apply Summable.of_nonneg_of_le
    (fun m => mul_nonneg (Geometric.step_nonneg E.toMixed.toGeometric t x m) (harmonicPolynomial_nonneg E.rate E.toSpatial.rate_pos j m))
    (fun m => ?_) (hs'.div_const (δ ^ j))
  have hb := harmonicPolynomial_exponential_bound E.rate E.toSpatial.rate_pos j m δ hδ
  have hb' := (le_div_iff₀ (pow_pos hδ j)).mpr hb
  have hh := mul_le_mul_of_nonneg_left hb' (Geometric.step_nonneg E.toMixed.toGeometric t x m)
  simpa only [mul_div_assoc] using hh

theorem Discrete.geometric_polynomial_telescope (E : Discrete) (t x j n : ℕ) :
    Geometric.tail E.toMixed.toGeometric t x n * harmonicPolynomial E.rate (j + 1) (x + n) -
      Geometric.tail E.toMixed.toGeometric t x (n + 1) * harmonicPolynomial E.rate (j + 1) (x + (n + 1)) =
      Geometric.jumpWeight E.toMixed.toGeometric t x n *
        (harmonicPolynomial E.rate (j + 1) (x + n) - E.beta t * harmonicPolynomial E.rate j (x + n)) := by
  rw [Geometric.tail_succ, show x + (n + 1) = (x + n) + 1 by omega]
  unfold harmonicPolynomial
  rw [positivePolynomial_coeff_succ]
  unfold Geometric.jumpWeight Geometric.jumpFactor
  have hd := Geometric.denominator_pos E.toMixed.toGeometric t (x + n)
  have hr := E.toSpatial.rate_pos (x + n)
  field_simp
  have hβ : E.toMixed.toGeometric.beta = E.beta := rfl
  have hrate : E.toMixed.toGeometric.rate = E.rate := rfl
  rw [hβ, hrate]
  ring

theorem Discrete.geometric_polynomial_partial_sum (E : Discrete) (t x j n : ℕ) :
    (∑ k ∈ Finset.range n, Geometric.jumpWeight E.toMixed.toGeometric t x k *
      (harmonicPolynomial E.rate (j + 1) (x + k) - E.beta t * harmonicPolynomial E.rate j (x + k))) =
      harmonicPolynomial E.rate (j + 1) x -
        Geometric.tail E.toMixed.toGeometric t x n * harmonicPolynomial E.rate (j + 1) (x + n) := by
  induction n with
  | zero => simp [Geometric.tail]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, ← E.geometric_polynomial_telescope t x j n]
    ring

theorem Discrete.geometric_jump_harmonicPolynomial_summable (E : Discrete) (t x j : ℕ) :
    Summable (fun n => Geometric.jumpWeight E.toMixed.toGeometric t x n * harmonicPolynomial E.rate j (x + n)) := by
  have hs := (summable_nat_add_iff x).mpr (E.geometric_harmonicPolynomial_summable t x j)
  simpa [Geometric.step, Nat.add_comm] using hs

theorem Discrete.geometric_polynomial_boundary_tendsto_zero (E : Discrete) (t x j : ℕ) :
    Tendsto (fun n => Geometric.tail E.toMixed.toGeometric t x n * harmonicPolynomial E.rate j (x + n))
      atTop (𝓝 0) := by
  have hs := E.geometric_jump_harmonicPolynomial_summable t x j
  have hl := hs.tendsto_atTop_zero.const_mul (1 + E.beta t * E.bounds.B₁)
  simp only [mul_zero] at hl
  apply squeeze_zero (fun n => mul_nonneg (Geometric.tail_nonneg E.toMixed.toGeometric t x n)
    (harmonicPolynomial_nonneg E.rate E.toSpatial.rate_pos j (x + n))) (fun n => ?_) hl
  have he : Geometric.tail E.toMixed.toGeometric t x n =
      (1 + E.beta t * E.rate (x + n)) * Geometric.jumpWeight E.toMixed.toGeometric t x n := by
    unfold Geometric.jumpWeight
    have hd := Geometric.denominator_pos E.toMixed.toGeometric t (x + n)
    change _ = (1 + E.beta t * E.rate (x + n)) * (_ / (1 + E.beta t * E.rate (x + n)))
    exact (mul_div_cancel₀ _ hd.ne').symm
  rw [he]
  have hh := mul_le_mul_of_nonneg_left (E.rate_upper (x + n)).le (E.beta_pos t).le
  have hp : 0 ≤ Geometric.jumpWeight E.toMixed.toGeometric t x n * harmonicPolynomial E.rate j (x + n) :=
    mul_nonneg (Geometric.jumpWeight_nonneg E.toMixed.toGeometric t x n)
      (harmonicPolynomial_nonneg E.rate E.toSpatial.rate_pos j (x + n))
  have hh' := mul_le_mul_of_nonneg_right (add_le_add_left hh 1) hp
  nlinarith only [hh']

noncomputable def geometricPolynomialMoment (E : Discrete) (t x j : ℕ) : ℝ :=
  ∑' n, Geometric.jumpWeight E.toMixed.toGeometric t x n * harmonicPolynomial E.rate j (x + n)

theorem Discrete.geometricPolynomialMoment_succ (E : Discrete) (t x j : ℕ) :
    geometricPolynomialMoment E t x (j + 1) = harmonicPolynomial E.rate (j + 1) x +
      E.beta t * geometricPolynomialMoment E t x j := by
  have hs := (E.geometric_jump_harmonicPolynomial_summable t x (j + 1)).hasSum.sub
    ((E.geometric_jump_harmonicPolynomial_summable t x j).hasSum.mul_left (E.beta t))
  have he (n : ℕ) : (∑ k ∈ Finset.range n,
      (Geometric.jumpWeight E.toMixed.toGeometric t x k * harmonicPolynomial E.rate (j + 1) (x + k) -
        E.beta t * (Geometric.jumpWeight E.toMixed.toGeometric t x k * harmonicPolynomial E.rate j (x + k)))) =
      harmonicPolynomial E.rate (j + 1) x - Geometric.tail E.toMixed.toGeometric t x n *
        harmonicPolynomial E.rate (j + 1) (x + n) := by
    rw [← E.geometric_polynomial_partial_sum t x j n]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hl := (tendsto_const_nhds (x := harmonicPolynomial E.rate (j + 1) x)).sub
    (E.geometric_polynomial_boundary_tendsto_zero t x (j + 1))
  simp only [sub_zero] at hl
  have hlim := hs.tendsto_sum_nat
  simp only [he] at hlim
  have hv := tendsto_nhds_unique hlim hl
  change geometricPolynomialMoment E t x (j + 1) - E.beta t * geometricPolynomialMoment E t x j = _ at hv
  linarith

theorem Discrete.geometricPolynomialMoment_zero (E : Discrete) (t x : ℕ) :
    geometricPolynomialMoment E t x 0 = 1 := by
  unfold geometricPolynomialMoment
  simp only [harmonicPolynomial, positivePolynomial_coeff_zero, mul_one]
  exact Geometric.jumpWeight_total E.toMixed.toGeometric t x E.bounds.B₁ (fun m => (E.rate_upper m).le)

theorem Discrete.geometricPolynomialMoment_hasSum (E : Discrete) (t x j : ℕ) :
    HasSum (fun m => Geometric.step E.toMixed.toGeometric t x m * harmonicPolynomial E.rate j m)
      (geometricPolynomialMoment E t x j) := by
  have hz : ∑ m ∈ Finset.range x, Geometric.step E.toMixed.toGeometric t x m * harmonicPolynomial E.rate j m = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    rw [Geometric.step_eq_zero_of_lt E.toMixed.toGeometric t x m (Finset.mem_range.mp hm), zero_mul]
  have h : HasSum (fun k => Geometric.step E.toMixed.toGeometric t x (k + x) * harmonicPolynomial E.rate j (k + x))
      (geometricPolynomialMoment E t x j) := by
    have he : (fun k => Geometric.step E.toMixed.toGeometric t x (k + x) * harmonicPolynomial E.rate j (k + x)) =
        (fun k => Geometric.jumpWeight E.toMixed.toGeometric t x k * harmonicPolynomial E.rate j (x + k)) := by
      funext k
      rw [Geometric.step, ite_eq_left (by omega)]
      rw [show k + x - x = k by omega, Nat.add_comm k x]
    rw [he]
    exact (E.geometric_jump_harmonicPolynomial_summable t x j).hasSum
  simpa only [hz, add_zero] using
    (hasSum_nat_add_iff (f := fun m => Geometric.step E.toMixed.toGeometric t x m * harmonicPolynomial E.rate j m) x).mp h

theorem bernoulli_harmonicPolynomial_hasSum (E : Bernoulli.Environment) (t x j : ℕ) :
    HasSum (fun m => Bernoulli.step E t x m * harmonicPolynomial E.rate (j + 1) m)
      (harmonicPolynomial E.rate (j + 1) x + E.alpha t * harmonicPolynomial E.rate j x) := by
  have hatom (m : ℕ) : Bernoulli.step E t x m * harmonicPolynomial E.rate (j + 1) m =
      (if m = x then (1 - E.rate x * E.alpha t) * harmonicPolynomial E.rate (j + 1) x else 0) +
      (if m = x + 1 then (E.rate x * E.alpha t) * harmonicPolynomial E.rate (j + 1) (x + 1) else 0) := by
    by_cases hm : m = x
    · subst m; simp [Bernoulli.step]
    · by_cases hm' : m = x + 1
      · subst m; simp [Bernoulli.step]
      · simp [Bernoulli.step, hm, hm']
  have hs := (hasSum_ite_eq x ((1 - E.rate x * E.alpha t) * harmonicPolynomial E.rate (j + 1) x)).add
    (hasSum_ite_eq (x + 1) ((E.rate x * E.alpha t) * harmonicPolynomial E.rate (j + 1) (x + 1)))
  simp only [← hatom] at hs
  convert! hs using 1
  unfold harmonicPolynomial
  rw [positivePolynomial_coeff_succ]
  have hr := E.rate_pos x
  field_simp
  ring

end CollisionTail
