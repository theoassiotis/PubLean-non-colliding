module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Algebra.BigOperators.Fin

/-! Actual line integrals of finite piecewise C1 closed curves. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Complex Metric Set MeasureTheory

namespace Contour

/-- Finite piecewise C1 parametrization of a closed contour. Each segment is
parametrized on [0,duration]; corner points between segments are allowed. -/
structure ClosedCurve where
  segments : ℕ
  duration : ℝ
  duration_pos : 0 < duration
  vertex : Fin (segments + 1) → ℂ
  path : Fin segments → ℝ → ℂ
  velocity : Fin segments → ℝ → ℂ
  derivative : ∀ i t, t ∈ Icc (0 : ℝ) duration → HasDerivAt (path i) (velocity i t) t
  velocity_continuous : ∀ i, ContinuousOn (velocity i) (Icc 0 duration)
  start : ∀ i, path i 0 = vertex i.castSucc
  finish : ∀ i, path i duration = vertex i.succ
  closed : vertex 0 = vertex (Fin.last segments)

def ClosedCurve.trace (Γ : ClosedCurve) : Set ℂ := ⋃ i, Γ.path i '' Icc 0 Γ.duration

theorem ClosedCurve.mem_trace (Γ : ClosedCurve) (i : Fin Γ.segments) {t : ℝ}
    (ht : t ∈ Icc 0 Γ.duration) : Γ.path i t ∈ Γ.trace :=
  mem_iUnion.mpr ⟨i, mem_image_of_mem _ ht⟩

theorem ClosedCurve.path_continuous (Γ : ClosedCurve) (i : Fin Γ.segments) :
    ContinuousOn (Γ.path i) (Icc 0 Γ.duration) :=
  fun t ht => (Γ.derivative i t ht).continuousAt.continuousWithinAt

theorem ClosedCurve.trace_compact (Γ : ClosedCurve) : IsCompact Γ.trace :=
  isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn (Γ.path_continuous i)

noncomputable def ClosedCurve.integral (Γ : ClosedCurve) (f : ℂ → ℂ) : ℂ :=
  ∑ i, ∫ t in (0 : ℝ)..Γ.duration, Γ.velocity i t * f (Γ.path i t)

theorem ClosedCurve.integrable (Γ : ClosedCurve) (f : ℂ → ℂ)
    (hf : ContinuousOn f Γ.trace) (i : Fin Γ.segments) :
    IntervalIntegrable (fun t => Γ.velocity i t * f (Γ.path i t)) volume 0 Γ.duration := by
  have hc := (Γ.velocity_continuous i).mul
    (hf.comp (Γ.path_continuous i) (fun t ht => Γ.mem_trace i ht))
  rw [← uIcc_of_le Γ.duration_pos.le] at hc
  convert! hc.intervalIntegrable using 1
  infer_instance

theorem ClosedCurve.integral_congr (Γ : ClosedCurve) {f g : ℂ → ℂ}
    (h : EqOn f g Γ.trace) : Γ.integral f = Γ.integral g := by
  unfold integral
  apply Finset.sum_congr rfl
  intro i _
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le Γ.duration_pos.le] at ht
  dsimp only
  rw [h (Γ.mem_trace i ht)]

theorem ClosedCurve.integral_add (Γ : ClosedCurve) (f g : ℂ → ℂ)
    (hf : ContinuousOn f Γ.trace) (hg : ContinuousOn g Γ.trace) :
    Γ.integral (fun z => f z + g z) = Γ.integral f + Γ.integral g := by
  simp only [integral, mul_add, intervalIntegral.integral_add (Γ.integrable f hf _)
    (Γ.integrable g hg _), Finset.sum_add_distrib]

theorem ClosedCurve.integral_sub (Γ : ClosedCurve) (f g : ℂ → ℂ)
    (hf : ContinuousOn f Γ.trace) (hg : ContinuousOn g Γ.trace) :
    Γ.integral (fun z => f z - g z) = Γ.integral f - Γ.integral g := by
  simp only [integral, mul_sub, intervalIntegral.integral_sub (Γ.integrable f hf _)
    (Γ.integrable g hg _), Finset.sum_sub_distrib]

theorem ClosedCurve.integral_const_mul (Γ : ClosedCurve) (a : ℂ) (f : ℂ → ℂ) :
    Γ.integral (fun z => a * f z) = a * Γ.integral f := by
  unfold integral
  simp only [mul_left_comm _ a, intervalIntegral.integral_const_mul, Finset.mul_sum]

/-- The fundamental theorem of calculus around a closed finite chain of segments. -/
theorem ClosedCurve.integral_eq_zero_of_primitive (Γ : ClosedCurve) (f F : ℂ → ℂ)
    (hf : ContinuousOn f Γ.trace) (hF : ∀ z ∈ Γ.trace, HasDerivAt F (f z) z) :
    Γ.integral f = 0 := by
  have hsegment (i : Fin Γ.segments) :
      (∫ t in (0 : ℝ)..Γ.duration, Γ.velocity i t * f (Γ.path i t)) =
        F (Γ.vertex i.succ) - F (Γ.vertex i.castSucc) := by
    rw [← Γ.finish i, ← Γ.start i]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => F (Γ.path i t))
    · intro t ht
      have ht' : t ∈ Icc (0 : ℝ) Γ.duration := by
        simpa only [uIcc_of_le Γ.duration_pos.le] using ht
      exact (hF _ (Γ.mem_trace i ht')).scomp t (Γ.derivative i t ht')
    · exact Γ.integrable f hf i
  unfold integral
  simp only [hsegment, Finset.sum_sub_distrib]
  have hs := Fin.sum_univ_succ (fun j => F (Γ.vertex j))
  have he := Fin.sum_univ_castSucc (fun j => F (Γ.vertex j))
  rw [← Γ.closed] at he
  linear_combination he - hs

/-- Cauchy's theorem for a closed piecewise C1 curve inside a disk. -/
theorem ClosedCurve.integral_eq_zero_of_differentiableOn (Γ : ClosedCurve)
    (c : ℂ) (R : ℝ) (hΓ : Γ.trace ⊆ ball c R) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball c R)) : Γ.integral f = 0 := by
  obtain ⟨F, hF⟩ := hf.isExactOn_ball
  exact Γ.integral_eq_zero_of_primitive f F (hf.continuousOn.mono hΓ)
    (fun z hz => hF z (hΓ hz))

end Contour
