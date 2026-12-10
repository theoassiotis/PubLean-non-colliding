module
public import Bernoulli.EndpointEnvelope

/-! The full open splice lies in its logarithmic domain and in the connected
parameter segment. Endpoint reduction then covers the closed contour envelope. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Complex Metric Set Filter
open scoped Topology ContDiff NNReal
namespace CollisionTail

variable {E : Spatial} {Ω : Set ℂ} {f : ℂ → ℂ} {u θ : ℝ}

theorem SpliceCertificate.interior_in_domain (C : SpliceCertificate E Ω f u θ)
    (hθ : 0 < θ) (hπ : θ < Real.pi)
    (hnonreal : ∀ z : ℂ, z.im ≠ 0 → z ∈ Ω) :
    ∀ x ∈ Ioo (-Splice.extent E.bounds.Rcircle θ) (Splice.extent E.bounds.Rcircle θ),
      Splice.curve f u E.bounds.Rcircle θ x ∈ Ω := by
  intro x hx
  by_cases hzero : x = 0
  · subst x
    exact C.descent.base.2
  · apply hnonreal
    by_cases hb : x ∈ Icc (-Splice.phi E.bounds.Rcircle θ) (Splice.phi E.bounds.Rcircle θ)
    · simpa only [Splice.curve, ite_eq_left hb, LocalDescent.curve_im] using hzero
    · rw [Splice.curve, ite_eq_right hb, Splice.red, Descent.circle_im]
      have hq := Splice.speed_pos E.bounds.Rcircle_pos hθ hπ
      have he := Splice.speed_extent hθ.ne' C.phi_pos.ne'
      have hl := mul_lt_mul_of_pos_left hx.1 hq
      have hh := mul_lt_mul_of_pos_left hx.2 hq
      have hangle : -Real.pi < Splice.speed E.bounds.Rcircle θ * x ∧
          Splice.speed E.bounds.Rcircle θ * x < Real.pi := by constructor <;> nlinarith
      apply mul_ne_zero E.bounds.Rcircle_pos.ne'
      exact (Real.sin_eq_zero_iff_of_lt_of_lt hangle.1 hangle.2).not.mpr (mul_ne_zero hq.ne' hzero)

theorem SpliceCertificate.interior_in_segment (C : SpliceCertificate E Ω f u θ)
    (hθ : 0 < θ) (hπ : θ < Real.pi)
    (hnonreal : ∀ z : ℂ, z.im ≠ 0 → z ∈ Ω) :
    Ioo (-Splice.extent E.bounds.Rcircle θ) (Splice.extent E.bounds.Rcircle θ) ⊆
      Descent.segment (Ico (-Splice.extent E.bounds.Rcircle θ) (Splice.extent E.bounds.Rcircle θ))
        Ω (Splice.curve f u E.bounds.Rcircle θ) 0 := by
  have hU : 0 < Splice.extent E.bounds.Rcircle θ :=
    C.phi_pos.trans (Splice.phi_lt_extent E.bounds.Rcircle_pos hθ hπ)
  apply isPreconnected_Ioo.subset_connectedComponentIn ⟨neg_neg_of_pos hU, hU⟩
  intro x hx
  exact ⟨⟨hx.1.le, hx.2⟩, C.interior_in_domain hθ hπ hnonreal x hx⟩

/-- The complete endpoint reduction from a certified splice and a continuous
branch-free phase weight, without requiring nonvanishing at the real endpoint. -/
theorem SpliceCertificate.endpoint_reduction (C : SpliceCertificate E Ω f u θ)
    (W : ℂ → ℂ) (hθ : 0 < θ) (hπ : θ < Real.pi)
    (hnonreal : ∀ z : ℂ, z.im ≠ 0 → z ∈ Ω)
    (hc : ContinuousOn W C.admissibleCurve.curve.trace)
    (heq : ∀ z ∈ Ω, Complex.exp (f z) = W z)
    (v : ℝ) (hv : 0 < v) (hvφ : v < Splice.phi E.bounds.Rcircle θ) :
    EndpointReduction.Certificate Ω f W (Splice.curve f u E.bounds.Rcircle θ)
      (Splice.extent E.bounds.Rcircle θ) v := by
  have hvU := hvφ.trans (Splice.phi_lt_extent E.bounds.Rcircle_pos hθ hπ)
  apply EndpointReduction.certificate C.descent (C.interior_in_segment hθ hπ hnonreal)
    (C.interior_in_domain hθ hπ hnonreal) hv hvU
  · have hcurve : ContinuousOn (Splice.curve f u E.bounds.Rcircle θ)
        (Icc (-Splice.extent E.bounds.Rcircle θ) (Splice.extent E.bounds.Rcircle θ)) :=
      (Splice.curve_continuous f u E.bounds.Rcircle θ C.phi_pos).continuousOn
    apply hc.norm.comp hcurve
    intro x hx
    change Splice.curve f u E.bounds.Rcircle θ x ∈
      (Splice.closedCurve f u E.bounds.Rcircle θ C.phi_pos.ne').trace
    rw [C.trace_eq_source]
    exact mem_image_of_mem _ hx
  · exact heq

end CollisionTail
