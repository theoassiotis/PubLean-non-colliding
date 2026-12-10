module

public import Bernoulli.DescentCircleGeometry
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The real part of each logarithmic term along the descent circle. All
identities and smoothness assertions avoid only zeros, not logarithmic cuts. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Complex Metric Filter
open scoped Topology ContDiff

namespace Descent

/-- The real logarithm is branch independent along the circle. -/
theorem atom_real_circle (a u R θ : ℝ) (ha : a ≠ 0) (h : circle u R θ ≠ (a : ℂ)) :
    (LogPhase.atom a (circle u R θ)).re =
      (1 / 2 : ℝ) * Real.log (distanceSq a u R θ) - Real.log |a| := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hdiff : (a : ℂ) - circle u R θ ≠ 0 := sub_ne_zero.mpr h.symm
  rw [LogPhase.atom, Complex.log_re]
  have heq : 1 - circle u R θ / (a : ℂ) = ((a : ℂ) - circle u R θ) / (a : ℂ) := by
    field_simp
  rw [heq, norm_div, Complex.norm_real, Real.norm_eq_abs,
    Real.log_div (norm_ne_zero_iff.mpr hdiff) (abs_ne_zero.mpr ha),
    Complex.norm_def, Real.log_sqrt (Complex.normSq_nonneg _), ← distanceSq_eq_normSq]
  ring

theorem atom_real_hasDerivAt (a u R θ : ℝ) (ha : a ≠ 0) (h : circle u R θ ≠ (a : ℂ)) :
    HasDerivAt (fun η => (LogPhase.atom a (circle u R η)).re)
      (R * Real.sin θ * (u + R - a) / distanceSq a u R θ) θ := by
  have hD := distanceSq_pos a u R θ h
  have heq : (fun η => (LogPhase.atom a (circle u R η)).re) =ᶠ[𝓝 θ]
      (fun η => (1 / 2 : ℝ) * Real.log (distanceSq a u R η) - Real.log |a|) :=
    ((circle_contDiff u R).continuous.continuousAt.eventually_ne h).mono
      (fun η hη => atom_real_circle a u R η ha hη)
  convert! ((((distanceSq_hasDerivAt a u R θ).log hD.ne').const_mul (1 / 2 : ℝ)).sub_const
    (Real.log |a|)).congr_of_eventuallyEq heq using 1
  ring

theorem atom_real_contDiffAt (a u R θ : ℝ) (ha : a ≠ 0) (h : circle u R θ ≠ (a : ℂ)) :
    ContDiffAt ℝ 1 (fun η => (LogPhase.atom a (circle u R η)).re) θ := by
  have hD := distanceSq_pos a u R θ h
  have heq : (fun η => (LogPhase.atom a (circle u R η)).re) =ᶠ[𝓝 θ]
      (fun η => (1 / 2 : ℝ) * Real.log (distanceSq a u R η) - Real.log |a|) :=
    ((circle_contDiff u R).continuous.continuousAt.eventually_ne h).mono
      (fun η hη => atom_real_circle a u R η ha hη)
  have hc : ContDiff ℝ 1 (distanceSq a u R) := by unfold distanceSq; fun_prop
  exact ((contDiffAt_const.mul (hc.contDiffAt.log hD.ne')).sub contDiffAt_const).congr_of_eventuallyEq heq

theorem phase_real_circle {ι : Type} [Fintype ι] (c : ℝ) (pole weight : ι → ℝ) (u R θ : ℝ) :
    (LogPhase.phase c pole weight (circle u R θ)).re =
      c * (u + R * (1 - Real.cos θ)) + ∑ i, weight i * (LogPhase.atom (pole i) (circle u R θ)).re := by
  simp only [LogPhase.phase, Complex.add_re, Complex.mul_re, Complex.re_sum,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, circle_re]

theorem phase_real_hasDerivAt {ι : Type} [Fintype ι] (c : ℝ) (pole weight : ι → ℝ)
    (u R θ : ℝ) (ha : ∀ i, pole i ≠ 0) (h : ∀ i, circle u R θ ≠ (pole i : ℂ)) :
    HasDerivAt (fun η => (LogPhase.phase c pole weight (circle u R η)).re)
      (R * Real.sin θ * (c + ∑ i, weight i * (u + R - pole i) / distanceSq (pole i) u R θ)) θ := by
  have hfun : (fun η => (LogPhase.phase c pole weight (circle u R η)).re) =
      (fun η => c * (u + R * (1 - Real.cos η)) +
        ∑ i, weight i * (LogPhase.atom (pole i) (circle u R η)).re) :=
    funext (phase_real_circle c pole weight u R)
  rw [hfun]
  have hs := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (atom_real_hasDerivAt (pole i) u R θ (ha i) (h i)).const_mul (weight i))
  have hl : HasDerivAt (fun η => c * (u + R * (1 - Real.cos η))) (c * (R * Real.sin θ)) θ := by
    convert! ((((Real.hasDerivAt_cos θ).const_sub 1).const_mul R).const_add u).const_mul c using 1
    ring
  convert! hl.add hs using 1
  simp only [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i _
    ring

theorem phase_real_contDiffAt {ι : Type} [Fintype ι] (c : ℝ) (pole weight : ι → ℝ)
    (u R θ : ℝ) (ha : ∀ i, pole i ≠ 0) (h : ∀ i, circle u R θ ≠ (pole i : ℂ)) :
    ContDiffAt ℝ 1 (fun η => (LogPhase.phase c pole weight (circle u R η)).re) θ := by
  have hfun : (fun η => (LogPhase.phase c pole weight (circle u R η)).re) =
      (fun η => c * (u + R * (1 - Real.cos η)) +
        ∑ i, weight i * (LogPhase.atom (pole i) (circle u R η)).re) :=
    funext (phase_real_circle c pole weight u R)
  rw [hfun]
  have hl : ContDiffAt ℝ 1 (fun η => c * (u + R * (1 - Real.cos η))) θ := by fun_prop
  have hterm (i : ι) : ContDiffAt ℝ 1
      (fun η => weight i * (LogPhase.atom (pole i) (circle u R η)).re) θ :=
    contDiffAt_const.mul (atom_real_contDiffAt (pole i) u R θ (ha i) (h i))
  have hs := ContDiffAt.sum (s := Finset.univ) (fun i _ => hterm i)
  convert! hl.add hs using 1

end Descent
