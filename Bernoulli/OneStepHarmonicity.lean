module

public import Bernoulli.HarmonicPolynomialMoments
public import Bernoulli.CountableCauchyBinet

/-! Harmonicity of the independently killed mixed one-step transition. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Inhomogeneous

namespace CollisionTail

noncomputable def bernoulliPolynomialMoment (E : Bernoulli.Environment) (t x j : ℕ) : ℝ :=
  harmonicPolynomial E.rate j x + if j = 0 then 0 else E.alpha t * harmonicPolynomial E.rate (j - 1) x

theorem bernoulliPolynomialMoment_zero (E : Bernoulli.Environment) (t x : ℕ) :
    bernoulliPolynomialMoment E t x 0 = 1 := by
  simp [bernoulliPolynomialMoment, harmonicPolynomial]

theorem bernoulliPolynomialMoment_succ (E : Bernoulli.Environment) (t x j : ℕ) :
    bernoulliPolynomialMoment E t x (j + 1) =
      harmonicPolynomial E.rate (j + 1) x + E.alpha t * harmonicPolynomial E.rate j x := by
  simp [bernoulliPolynomialMoment]

theorem bernoulliPolynomialMoment_hasSum (E : Bernoulli.Environment) (t x j : ℕ) :
    HasSum (fun m => Bernoulli.step E t x m * harmonicPolynomial E.rate j m)
      (bernoulliPolynomialMoment E t x j) := by
  cases j with
  | succ j =>
    rw [bernoulliPolynomialMoment_succ]
    exact bernoulli_harmonicPolynomial_hasSum E t x j
  | zero =>
    rw [bernoulliPolynomialMoment_zero]
    have hterm (m : ℕ) : Bernoulli.step E t x m * harmonicPolynomial E.rate 0 m =
        (if m = x then 1 - E.rate x * E.alpha t else 0) +
        (if m = x + 1 then E.rate x * E.alpha t else 0) := by
      by_cases hm : m = x
      · subst m; simp [Bernoulli.step, harmonicPolynomial]
      · simp [Bernoulli.step, harmonicPolynomial, hm]
    simpa only [← hterm, sub_add_cancel] using
      (hasSum_ite_eq x (1 - E.rate x * E.alpha t)).add
        (hasSum_ite_eq (x + 1) (E.rate x * E.alpha t))

theorem bernoulliPolynomialMoment_det (E : Bernoulli.Environment) {N : ℕ} (t : ℕ)
    (x : Fin N → ℕ) :
    (Matrix.of fun i j : Fin N => bernoulliPolynomialMoment E t (x i) j.val).det = h E.rate x := by
  cases N with
  | zero => simp [h]
  | succ n =>
    symm
    apply Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ => -E.alpha t)
    · intro i
      simp [bernoulliPolynomialMoment_zero]
    · intro i j
      change harmonicPolynomial E.rate (j.val + 1) (x i) =
        bernoulliPolynomialMoment E t (x i) (j.val + 1) +
          -E.alpha t * harmonicPolynomial E.rate j.val (x i)
      rw [bernoulliPolynomialMoment_succ]
      ring

theorem Discrete.geometricPolynomialMoment_det (E : Discrete) {N : ℕ} (t : ℕ)
    (x : Fin N → ℕ) :
    (Matrix.of fun i j : Fin N => geometricPolynomialMoment E t (x i) j.val).det = h E.rate x := by
  cases N with
  | zero => simp [h]
  | succ n =>
    apply Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ => E.beta t)
    · intro i
      simp [E.geometricPolynomialMoment_zero]
    · intro i j
      exact E.geometricPolynomialMoment_succ t (x i) j.val

noncomputable def mixedPolynomialMoment (E : Discrete) (t x j : ℕ) : ℝ :=
  if E.geometric t then geometricPolynomialMoment E t x j
    else bernoulliPolynomialMoment E.toMixed.toEnvironment t x j

theorem Discrete.mixedPolynomialMoment_hasSum (E : Discrete) (t x j : ℕ) :
    HasSum (fun m => Mixed.step E.toMixed t x m * harmonicPolynomial E.rate j m)
      (mixedPolynomialMoment E t x j) := by
  have hg : E.toMixed.geometric = E.geometric := rfl
  cases ht : E.geometric t with
  | true =>
    simpa only [Mixed.step, mixedPolynomialMoment, hg, ht, Bool.coe_true, ite_true] using!
      E.geometricPolynomialMoment_hasSum t x j
  | false =>
    simpa only [Mixed.step, mixedPolynomialMoment, hg, ht, Bool.coe_false, ite_false] using!
      bernoulliPolynomialMoment_hasSum E.toMixed.toEnvironment t x j

theorem Discrete.mixedPolynomialMoment_det (E : Discrete) {N : ℕ} (t : ℕ)
    (x : Fin N → ℕ) :
    (Matrix.of fun i j : Fin N => mixedPolynomialMoment E t (x i) j.val).det = h E.rate x := by
  cases ht : E.geometric t with
  | true =>
    simpa only [mixedPolynomialMoment, ht, Bool.coe_true, ite_true] using E.geometricPolynomialMoment_det t x
  | false =>
    simpa only [mixedPolynomialMoment, ht, Bool.coe_false, ite_false] using!
      bernoulliPolynomialMoment_det E.toMixed.toEnvironment t x

theorem Discrete.killedStep_h_hasSum_ordered (E : Discrete) {N : ℕ} (t : ℕ)
    (x : Fin N → ℕ) (hx : StrictMono x) :
    HasSum (fun y : CountableCauchyBinet.Ordered N =>
      Mixed.killedStep E.toMixed t x y.val * h E.rate y.val) (h E.rate x) := by
  have he (y : CountableCauchyBinet.Ordered N) :
      (Matrix.of fun i j => Mixed.step E.toMixed t (x i) (y.val j)).det *
        (Matrix.of fun i j => harmonicPolynomial E.rate j.val (y.val i)).det =
          Mixed.killedStep E.toMixed t x y.val * h E.rate y.val := by
    rw [← Mixed.one_step_karlin_mcgregor E.toMixed t x y.val hx y.property]
    rfl
  have hn (y : CountableCauchyBinet.Ordered N) :
      0 ≤ Mixed.killedStep E.toMixed t x y.val := by
    unfold Mixed.killedStep Mixed.independentStep
    split_ifs
    · exact Finset.prod_nonneg fun i _ => Mixed.step_nonneg E.toMixed t (x i) (y.val i)
    · exact le_refl 0
  have hs := CountableCauchyBinet.determinant_comp
    (Matrix.of fun i k => Mixed.step E.toMixed t (x i) k)
    (Matrix.of fun (k : ℕ) (j : Fin N) => harmonicPolynomial E.rate j.val k)
    (Matrix.of fun i j : Fin N => mixedPolynomialMoment E t (x i) j.val)
    (fun i j => E.mixedPolynomialMoment_hasSum t (x i) j.val)
    (fun y => by
      simp only [Matrix.of_apply]
      rw [he]
      exact mul_nonneg (hn y) (h_pos E.rate E.toSpatial.rate_pos y.val y.property).le)
  simpa only [Matrix.of_apply, he, E.mixedPolynomialMoment_det] using hs

/-- The one-step killed kernel preserves the paper's h_N, for either update,
with its absolute time index retained. The killed weights are defined by the
collision rule, independently of their determinant representation. -/
theorem Discrete.killedStep_h_hasSum (E : Discrete) {N : ℕ} (t : ℕ)
    (x : Fin N → ℕ) (hx : StrictMono x) :
    HasSum (fun y : Fin N → ℕ => Mixed.killedStep E.toMixed t x y * h E.rate y)
      (h E.rate x) := by
  apply (hasSum_subtype_iff_of_support_subset
    (f := fun y : Fin N → ℕ => Mixed.killedStep E.toMixed t x y * h E.rate y)
    (s := {y : Fin N → ℕ | StrictMono y}) ?_).mp
    (E.killedStep_h_hasSum_ordered t x hx)
  intro y hy
  by_contra hn
  have hsurv : ¬ Mixed.SurvivesStep E.toMixed t x y := by
    intro h
    exact hn (Mixed.survivesStep_strictMono E.toMixed t x y h).2
  simp [Mixed.killedStep, hsurv] at hy

end CollisionTail
