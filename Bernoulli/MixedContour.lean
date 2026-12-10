module

public import Bernoulli.ContourRows

/-! Proposition 2.1 for arbitrary finite mixed update schedules on admissible circles. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Complex Metric Inhomogeneous

namespace Mixed

/-- The geometric denominators are holomorphic and nonzero throughout the closed disk. -/
structure Contour (E : Environment) extends Contour.RateCircle E.rate where
  denominator_ne_zero : ∀ r w, w ∈ closedBall center radius → 1 + (E.beta r : ℂ) * w ≠ 0

theorem multiplier_differentiableOn (E : Environment) (C : Contour E) (r : ℕ) :
    DifferentiableOn ℂ (multiplier E r) (closedBall C.center C.radius) := by
  change DifferentiableOn ℂ (fun w => if E.geometric r then
    (1 + (E.beta r : ℂ) * w)⁻¹ else 1 - (E.alpha r : ℂ) * w) _
  cases h : E.geometric r
  · simp only [Bool.false_eq_true, ite_false]
    exact (differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id)
  · simp only [ite_true]
    exact ((differentiableOn_const 1).add
      ((differentiableOn_const _).mul differentiableOn_id)).inv (C.denominator_ne_zero r)

noncomputable def spectralProduct (E : Environment) (r n : ℕ) (w : ℂ) : ℂ :=
  ∏ k ∈ Finset.range n, multiplier E (r + k) w

@[simp] theorem spectralProduct_zero (E : Environment) (r : ℕ) (w : ℂ) :
    spectralProduct E r 0 w = 1 := by simp [spectralProduct]

theorem spectralProduct_succ (E : Environment) (r n : ℕ) (w : ℂ) :
    spectralProduct E r (n + 1) w = multiplier E r w * spectralProduct E (r + 1) n w := by
  simp only [spectralProduct, Finset.prod_range_succ', Nat.add_zero, Nat.add_assoc,
    Nat.add_comm 1, mul_comm]

theorem spectralProduct_differentiableOn (E : Environment) (C : Contour E) (r n : ℕ) :
    DifferentiableOn ℂ (spectralProduct E r n) (closedBall C.center C.radius) :=
  DifferentiableOn.fun_finsetProd fun k _ => multiplier_differentiableOn E C (r + k)

private theorem integrand_continuousOn (E : Environment) (C : Contour E)
    (f : ℂ → ℂ) (y z : ℕ) (hf : DifferentiableOn ℂ f (closedBall C.center C.radius)) :
    ContinuousOn (fun w => rho E.rate z w / rho E.rate (y + 1) w * f w)
      (sphere C.center C.radius) :=
  ((rho_differentiable E.rate z).continuous.continuousOn.div
    (rho_differentiable E.rate (y + 1)).continuous.continuousOn
    (fun _ hw => C.toRateCircle.rho_ne_zero (fun k => (E.rate_pos k).ne') _ hw)).mul
      (hf.continuousOn.mono sphere_subset_closedBall)

/-- The contour transform obeys the path kernel's finite first-step composition law. -/
theorem contour_step (E : Environment) (C : Contour E) (r x y : ℕ) (hxy : x ≤ y)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (closedBall C.center C.radius)) :
    _root_.Contour.kernel E.rate C.toRateCircle (fun w => multiplier E r w * f w) x y =
      ∑ z : Fin (y + 2), (step E r x z.val : ℂ) *
        _root_.Contour.kernel E.rate C.toRateCircle f z.val y := by
  classical
  obtain ⟨a, ha⟩ := finite_rho_row E r x y hxy
  let g (z : Fin (y + 2)) (w : ℂ) :=
    (step E r x z.val : ℂ) * (rho E.rate z.val w / rho E.rate (y + 1) w * f w)
  let rem (w : ℂ) := (a : ℂ) * (1 - w / (E.rate (y + 1) : ℂ)) * multiplier E r w * f w
  have hg (z : Fin (y + 2)) : CircleIntegrable (g z) C.center C.radius :=
    (continuousOn_const.mul (integrand_continuousOn E C f y z.val hf)).circleIntegrable C.radius_pos.le
  have hd : DifferentiableOn ℂ rem (closedBall C.center C.radius) :=
    (((differentiableOn_const _).mul ((differentiableOn_const 1).sub
      (differentiableOn_id.div_const _))).mul (multiplier_differentiableOn E C r)).mul hf
  have hrem : CircleIntegrable rem C.center C.radius :=
    (hd.continuousOn.mono sphere_subset_closedBall).circleIntegrable C.radius_pos.le
  have hremzero : (∮ w in C(C.center, C.radius), rem w) = 0 :=
    (hd.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero C.radius_pos.le
  have heq : (∮ w in C(C.center, C.radius),
      rho E.rate x w / rho E.rate (y + 1) w * (multiplier E r w * f w)) =
      ∮ w in C(C.center, C.radius), (∑ z, g z w) + rem w := by
    apply circleIntegral.integral_congr C.radius_pos.le
    intro w hw
    dsimp only [g, rem]
    have hden := C.toRateCircle.rho_ne_zero (fun k => (E.rate_pos k).ne') (y + 1) hw
    have hrow := ha w (C.denominator_ne_zero r w (sphere_subset_closedBall hw))
    rw [rho_succ] at hrow
    have hs : (∑ z : Fin (y + 2),
        (step E r x z.val : ℂ) * (rho E.rate z.val w / rho E.rate (y + 1) w * f w)) =
        (∑ z : Fin (y + 2), (step E r x z.val : ℂ) * rho E.rate z.val w) /
          rho E.rate (y + 1) w * f w := by
      simp only [Finset.sum_div, Finset.sum_mul, mul_div_assoc, mul_assoc]
    rw [hs, hrow]
    field_simp
    ring
  unfold _root_.Contour.kernel
  rw [heq, circleIntegral.integral_add (CircleIntegrable.fun_sum _ (fun z _ => hg z)) hrem,
    hremzero, add_zero, circleIntegral.integral_fun_sum (fun z _ => hg z), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  dsimp only [g]
  rw [circleIntegral.integral_const_mul]
  ring

/-- The path-defined kernel is upper triangular for every finite horizon. -/
theorem kernel_eq_zero_of_lt (E : Environment) (r n x y : ℕ) (hyx : y < x) :
    kernel E r n x y = 0 := by
  induction n generalizing r x with
  | zero => simp [kernel_zero, ne_of_gt hyx]
  | succ n ih =>
    rw [kernel_succ]
    apply Finset.sum_eq_zero
    intro z _
    rw [step_eq_zero_of_lt E r x z.val (by omega), zero_mul]

/-- Branch-free Proposition 2.1, discrete time, with arbitrary absolute start time.
The contour is any positively oriented circle enclosing all rates and avoiding the
geometric poles throughout its closed disk. -/
theorem proposition_2_1 (E : Environment) (C : Contour E) (r n x y : ℕ) :
    (kernel E r n x y : ℂ) =
      _root_.Contour.kernel E.rate C.toRateCircle (spectralProduct E r n) x y := by
  classical
  induction n generalizing r x with
  | zero =>
    have hs : spectralProduct E r 0 = fun _ => 1 := funext (spectralProduct_zero E r)
    rw [hs, kernel_zero, _root_.Contour.kernel_one E.rate C.toRateCircle (fun k => (E.rate_pos k).ne')]
    split_ifs <;> rfl
  | succ n ih =>
    by_cases hxy : x ≤ y
    · have hs : spectralProduct E r (n + 1) =
          fun w => multiplier E r w * spectralProduct E (r + 1) n w :=
        funext (spectralProduct_succ E r n)
      rw [hs, contour_step E C r x y hxy _ (spectralProduct_differentiableOn E C (r + 1) n),
        kernel_succ]
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, ih]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [_root_.Contour.kernel_eq_zero_of_lt E.rate C.toRateCircle
        (fun k => (E.rate_pos k).ne') _ (y + 1) y (by omega)
        (spectralProduct_differentiableOn E C (r + 1) n), mul_zero, add_zero]
    · rw [kernel_eq_zero_of_lt E r (n + 1) x y (by omega), Complex.ofReal_zero,
        _root_.Contour.kernel_eq_zero_of_lt E.rate C.toRateCircle
          (fun k => (E.rate_pos k).ne') _ x y (by omega)
          (spectralProduct_differentiableOn E C r (n + 1))]

/-- The formula applies to the actual normalized endpoint probability, rather than
only to a formal transition weight. -/
theorem proposition_2_1_probability (E : Environment) (C : Contour E) (r n x y : ℕ) :
    (((endpointLaw E r n x).toMeasure.real {y}) : ℂ) =
      _root_.Contour.kernel E.rate C.toRateCircle (spectralProduct E r n) x y := by
  rw [MeasureTheory.Measure.real,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), endpointLaw_apply,
    ENNReal.toReal_ofReal (kernel_nonneg E r n x y)]
  exact proposition_2_1 E C r n x y

/-- All admissible circles give the same transition probability. -/
theorem contour_independent (E : Environment) (C D : Contour E) (r n x y : ℕ) :
    _root_.Contour.kernel E.rate C.toRateCircle (spectralProduct E r n) x y =
      _root_.Contour.kernel E.rate D.toRateCircle (spectralProduct E r n) x y := by
  rw [← proposition_2_1 E C, ← proposition_2_1 E D]

end Mixed
