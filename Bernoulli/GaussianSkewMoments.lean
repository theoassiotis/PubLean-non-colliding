module
public import Bernoulli.DeBruijnIntegral
public import Bernoulli.GaussianHankelDeterminant
public import Bernoulli.GaussianMoments

/-! Gaussian skew moments in a monic polynomial basis. Odd functions are
derivatives of even Gaussian monomials, so only ordinary Gamma moments remain. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology
namespace GaussianVandermonde

noncomputable def evenWeight (j : ℕ) (x : ℝ) : ℝ :=
  x ^ (2 * j) * Real.exp (-x ^ 2 / 2)

noncomputable def oddWeight (j : ℕ) (x : ℝ) : ℝ :=
  (x ^ (2 * j + 1) - (2 * j : ℝ) * x ^ (2 * j - 1)) * Real.exp (-x ^ 2 / 2)

theorem evenWeight_continuous (j : ℕ) : Continuous (evenWeight j) := by unfold evenWeight; fun_prop

theorem oddWeight_continuous (j : ℕ) : Continuous (oddWeight j) := by unfold oddWeight; fun_prop

theorem gaussian_monomial_integrable (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n * Real.exp (-x ^ 2 / 2)) := by
  convert! Saddle.gaussian_pow_integrable n (1 / 2) (by norm_num) using 1
  funext x
  congr 2
  ring

theorem evenWeight_integrable (j : ℕ) : Integrable (evenWeight j) := gaussian_monomial_integrable _

theorem oddWeight_integrable (j : ℕ) : Integrable (oddWeight j) := by
  convert! (gaussian_monomial_integrable (2 * j + 1)).sub
    ((gaussian_monomial_integrable (2 * j - 1)).const_mul (2 * j : ℝ)) using 1
  funext x
  dsimp [oddWeight]
  ring

theorem evenWeight_neg (j : ℕ) (x : ℝ) : evenWeight j (-x) = evenWeight j x := by
  simp [evenWeight, even_two_mul j]

theorem oddWeight_neg (j : ℕ) (x : ℝ) : oddWeight j (-x) = -oddWeight j x := by
  cases j with
  | zero => simp [oddWeight]
  | succ j =>
    have he : Odd (2 * (j + 1) - 1) := ⟨j, by omega⟩
    simp only [oddWeight, (odd_two_mul_add_one _).neg_pow, he.neg_pow, neg_sq]
    ring

theorem evenWeight_hasDerivAt (j : ℕ) (x : ℝ) :
    HasDerivAt (evenWeight j) (-oddWeight j x) x := by
  have hg : HasDerivAt (fun y : ℝ => Real.exp (-y ^ 2 / 2))
      (-x * Real.exp (-x ^ 2 / 2)) x := by
    convert! (Real.hasDerivAt_exp (-x ^ 2 / 2)).comp x
      (((hasDerivAt_id x).pow 2).neg.div_const 2) using 1
    simp only [id_eq]
    ring
  convert! ((hasDerivAt_pow (2 * j) x).mul hg) using 1
  dsimp [oddWeight]
  rw [pow_succ]
  push_cast
  ring

theorem evenWeight_tendsto_top (j : ℕ) : Tendsto (evenWeight j) atTop (𝓝 0) := by
  have hh := Saddle.tendsto_power_exp ((2 * j : ℕ) : ℝ) 2 (1 / 2) (by norm_num) (by norm_num)
  convert! hh using 1
  funext x
  rw [Real.rpow_natCast, Real.rpow_two]
  unfold evenWeight
  congr 2
  ring

theorem evenWeight_tendsto_bot (j : ℕ) : Tendsto (evenWeight j) atBot (𝓝 0) := by
  have hh := (evenWeight_tendsto_top j).comp tendsto_neg_atBot_atTop
  simpa only [Function.comp_def, evenWeight_neg] using hh

theorem leftPrimitive_oddWeight (j : ℕ) (x : ℝ) :
    leftPrimitive (oddWeight j) x = -evenWeight j x := by
  have hd : ∀ x : ℝ, HasDerivAt (fun t => -evenWeight j t) (oddWeight j x) x := by
    intro x
    simpa only [neg_neg, Pi.neg_apply] using! (evenWeight_hasDerivAt j x).neg
  simpa only [leftPrimitive, neg_zero, sub_zero] using
    integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ => hd t) (oddWeight_integrable j).integrableOn
      (evenWeight_tendsto_bot j).neg

theorem integral_oddWeight (j : ℕ) : (∫ x, oddWeight j x) = 0 := by
  have hh := integral_of_hasDerivAt_of_tendsto (fun x => (evenWeight_hasDerivAt j x).neg)
    (oddWeight_integrable j).neg.neg (evenWeight_tendsto_bot j).neg (evenWeight_tendsto_top j).neg
  simpa only [neg_neg, neg_zero, sub_zero] using hh

theorem evenWeight_mul (i j : ℕ) (x : ℝ) :
    evenWeight i x * evenWeight j x = x ^ (2 * (i + j)) * Real.exp (-x ^ 2) := by
  unfold evenWeight
  have he : Real.exp (-x ^ 2) = Real.exp (-x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [show 2 * (i + j) = 2 * i + 2 * j by omega, pow_add, he]
  ring

theorem integral_evenWeight_mul (i j : ℕ) :
    (∫ x, evenWeight i x * evenWeight j x) = Real.Gamma ((i : ℝ) + j + 1 / 2) := by
  simp_rw [evenWeight_mul]
  have hh := Saddle.absMoment_eq (2 * (i + j)) 1 (by norm_num)
  have he : ((2 * (i + j) : ℕ) : ℝ) = 2 * ((i : ℝ) + j) := by push_cast; ring
  have hp : (((2 * (i + j) : ℕ) : ℝ) + 1) / 2 = (i : ℝ) + j + 1 / 2 := by rw [he]; ring
  simp only [Saddle.absMoment, (even_two_mul (i + j)).pow_abs, Real.one_rpow, one_mul, hp] at hh
  simpa only [neg_one_mul] using hh

theorem integral_evenWeight (i : ℕ) :
    (∫ x, evenWeight i x) = Real.sqrt 2 * (2 : ℝ) ^ i * Real.Gamma ((i : ℝ) + 1 / 2) := by
  have hh := Saddle.gaussian_even_moment i 1 (by norm_num)
  simp only [neg_one_mul, Real.one_rpow, mul_one] at hh
  change (∫ x, x ^ (2 * i) * Real.exp (-x ^ 2 / 2)) = _
  rw [hh, Real.Gamma_nat_add_half, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp


end GaussianVandermonde
