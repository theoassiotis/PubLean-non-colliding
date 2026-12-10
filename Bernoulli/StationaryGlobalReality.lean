module
public import Bernoulli.StationaryRegimes
public import Bernoulli.StationaryMomentBound

/-! The unique minimum-modulus selection for a phase with real poles is
real at every time, not only on the eventual endpoint window. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex
open scoped NNReal
namespace LogPhase

theorem argument_slitPlane_nonreal (a : ℝ) (ha : a ≠ 0) (w : ℂ) (hw : w.im ≠ 0) :
    1 - w / (a : ℂ) ∈ Complex.slitPlane := by
  apply Or.inr
  simp only [Complex.sub_im, Complex.one_im, div_eq_mul_inv, ← Complex.ofReal_inv,
    Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add, zero_sub]
  exact neg_ne_zero.mpr (mul_ne_zero hw (inv_ne_zero ha))

theorem atom_hasDerivAt_nonreal (a : ℝ) (ha : a ≠ 0) (w : ℂ) (hw : w.im ≠ 0) :
    HasDerivAt (atom a) (-(a - w)⁻¹) w := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hd : (a : ℂ) - w ≠ 0 := by
    intro h
    have he := congrArg Complex.im (sub_eq_zero.mp h)
    exact hw (by simpa only [Complex.ofReal_im] using he.symm)
  have hs := argument_slitPlane_nonreal a ha w hw
  have hg := Complex.slitPlane_ne_zero hs
  change HasDerivAt (fun z => Complex.log (1 - z / (a : ℂ))) (-(a - w)⁻¹) w
  convert! (Complex.hasDerivAt_log hs).comp w
    (((hasDerivAt_id w).div_const (a : ℂ)).const_sub 1) using 1
  field_simp

theorem phase_hasDerivAt_nonreal {ι : Type} [Fintype ι]
    (linear : ℝ) (pole weight : ι → ℝ) (hp : ∀ i, pole i ≠ 0) (w : ℂ) (hw : w.im ≠ 0) :
    HasDerivAt (phase linear pole weight) (jet linear pole weight 0 w) w := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (atom_hasDerivAt_nonreal (pole i) (hp i) w hw).const_mul (weight i : ℂ))
  change HasDerivAt (fun z => (linear : ℂ) * z + ∑ i, (weight i : ℂ) * atom (pole i) z) _ w
  convert! (((hasDerivAt_id w).const_mul (linear : ℂ)).add hsum) using 1
  simp [jet, mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]

theorem jet_conjugate {ι : Type} [Fintype ι] (linear : ℝ) (pole weight : ι → ℝ)
    (n : ℕ) (w : ℂ) : jet linear pole weight n (star w) = star (jet linear pole weight n w) := by
  by_cases hn : n = 0 <;> simp [jet, hn]

end LogPhase
namespace Stationary

theorem selectedZero_real_of_conjugate (f : ℂ → ℂ)
    (hf : ∀ u : ℂ, u.im ≠ 0 → f u = 0 → f (star u) = 0) : (selectedZero f).im = 0 := by
  classical
  by_cases h : ∃! u : ℂ, IsLeastZero f u
  · let u := Classical.choose h.exists
    have hu : IsLeastZero f u := Classical.choose_spec h.exists
    have hs : selectedZero f = u := selectedZero_eq f u hu (fun v hv => h.unique hv hu)
    rw [hs]
    by_contra him
    have hstar : IsLeastZero f (star u) := ⟨hf u him hu.1, by
      intro v hv
      simpa only [norm_star] using hu.2 v hv⟩
    have he := congrArg Complex.im (h.unique hstar hu)
    change -u.im = u.im at he
    exact him (by linarith)
  · simp only [selectedZero, dite_eq_right h, Complex.zero_im]

theorem selectedPhaseZero_real {ι : Type} [Fintype ι] (linear : ℝ) (pole weight : ι → ℝ)
    (hp : ∀ i, pole i ≠ 0) :
    (selectedZero (iteratedDeriv 1 (LogPhase.phase linear pole weight))).im = 0 := by
  apply selectedZero_real_of_conjugate
  intro u hu hzero
  rw [iteratedDeriv_one] at hzero ⊢
  have hs : (star u).im ≠ 0 := by change -u.im ≠ 0; exact neg_ne_zero.mpr hu
  rw [(LogPhase.phase_hasDerivAt_nonreal linear pole weight hp u hu).deriv] at hzero
  rw [(LogPhase.phase_hasDerivAt_nonreal linear pole weight hp (star u) hs).deriv,
    LogPhase.jet_conjugate, hzero, star_zero]

end Stationary
namespace CollisionTail

theorem Spatial.stationaryPoint_real (E : Spatial) (t : ℝ≥0) (m : ℕ) :
    (E.stationaryPoint t m).im = 0 :=
  Stationary.selectedPhaseZero_real (-(t : ℝ)) (fun k : Fin (m + 1) => E.rate k)
    (fun _ => -1) (fun k => (E.rate_pos k).ne')

theorem Discrete.stationaryPoint_real (E : Discrete) (t m : ℕ) :
    (E.stationaryPoint t m).im = 0 := by
  apply Stationary.selectedPhaseZero_real
  intro i
  cases i with
  | inl k =>
    change E.rate k ≠ 0
    exact (E.toSpatial.rate_pos k).ne'
  | inr k =>
    change E.temporalPole k ≠ 0
    cases h : E.geometric k <;> simp only [temporalPole, h, Bool.false_eq_true, ite_false, ite_true]
    · exact inv_ne_zero (E.alpha_pos k).ne'
    · exact neg_ne_zero.mpr (inv_ne_zero (E.beta_pos k).ne')

theorem stationaryVector_complex_eq {T : Type} {N : ℕ} (S : ScaleData T)
    (phase : T → ℕ → ℂ → ℂ) (t : T) (y : Fin N → ℕ)
    (hr : ∀ i, (Stationary.selectedZero (iteratedDeriv 1 (phase t (y i)))).im = 0) (i : Fin N) :
    (stationaryVector S phase t y i : ℂ) = stationaryShift S phase t (y i) := by
  apply Complex.ext
  · rfl
  · change 0 = (-(S.sigma t : ℂ) * Stationary.selectedZero (iteratedDeriv 1 (phase t (y i)))).im
    simp only [Complex.mul_im, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, hr i, mul_zero, neg_zero, zero_mul, add_zero]

theorem Spatial.stationaryVector_complex_eq (E : Spatial) (C : Cesaro E.rate)
    {N : ℕ} (t : ℝ≥0) (y : Fin N → ℕ) (i : Fin N) :
    (stationaryVector (E.scales C) E.phase t y i : ℂ) = E.stationaryShift C t (y i) :=
  CollisionTail.stationaryVector_complex_eq _ _ _ _ (fun j => E.stationaryPoint_real t (y j)) i

theorem Discrete.stationaryVector_complex_eq (E : Discrete) (C : Cesaro E.rate)
    {N : ℕ} (t : ℕ) (y : Fin N → ℕ) (i : Fin N) :
    (stationaryVector (E.scales C) E.phase t y i : ℂ) = E.stationaryShift C t (y i) :=
  CollisionTail.stationaryVector_complex_eq _ _ _ _ (fun j => E.stationaryPoint_real t (y j)) i

end CollisionTail
