module
public import Bernoulli.SpliceEndpointReduction

/-! Lemma 2.10 (107), both regimes. The discrete-time full closed-contour
statement uses the natural extended logarithm at a zero Bernoulli factor. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter
open scoped Topology NNReal
namespace CollisionTail

variable {E : Spatial} {Ω : Set ℂ} {f : ℂ → ℂ} {u θ : ℝ}

theorem SpliceCertificate.longTrace_in_trace (C : SpliceCertificate E Ω f u θ) (v : ℝ) :
    EndpointReduction.longTrace (Splice.curve f u E.bounds.Rcircle θ)
      (Splice.extent E.bounds.Rcircle θ) v ⊆ C.admissibleCurve.curve.trace := by
  rintro z ⟨x, hx, rfl⟩
  change Splice.curve f u E.bounds.Rcircle θ x ∈ (Splice.closedCurve f u E.bounds.Rcircle θ C.phi_pos.ne').trace
  rw [C.trace_eq_source]
  exact ⟨x, abs_le.mp hx.2, rfl⟩

theorem SpliceCertificate.closed_in_domain_of_endpoint (C : SpliceCertificate E Ω f u θ)
    (hθ : 0 < θ) (hπ : θ < Real.pi) (hnonreal : ∀ z : ℂ, z.im ≠ 0 → z ∈ Ω)
    (hend : Splice.curve f u E.bounds.Rcircle θ (Splice.extent E.bounds.Rcircle θ) ∈ Ω) :
    ∀ x ∈ Icc (-Splice.extent E.bounds.Rcircle θ) (Splice.extent E.bounds.Rcircle θ),
      Splice.curve f u E.bounds.Rcircle θ x ∈ Ω := by
  intro x hx
  by_cases hp : x = Splice.extent E.bounds.Rcircle θ
  · simpa only [hp] using hend
  · by_cases hn : x = -Splice.extent E.bounds.Rcircle θ
    · rw [hn]
      rwa [C.closed] at hend
    · exact C.interior_in_domain hθ hπ hnonreal x
        ⟨lt_of_le_of_ne hx.1 (Ne.symm hn), lt_of_le_of_ne hx.2 hp⟩

theorem Spatial.lemma_2_10_certificate (E : Spatial) (t : ℝ≥0) (m : ℕ) (u θ v : ℝ)
    (C : SpliceCertificate E E.descentDomain (E.phase t m) u θ)
    (hθ : 0 < θ) (hπ : θ < Real.pi) (hv : 0 < v) (hvφ : v < Splice.phi E.bounds.Rcircle θ) :
    EndpointReduction.Certificate E.descentDomain (E.phase t m) (E.phaseWeight t m)
      (Splice.curve (E.phase t m) u E.bounds.Rcircle θ) (Splice.extent E.bounds.Rcircle θ) v :=
  C.endpoint_reduction _ hθ hπ (E.spliceAnalyticData t m).contains_nonreal
    (E.phaseWeight_continuousOn t m C) (E.exp_phase_on_domain t m) v hv hvφ

/-- Lemma 2.10 in continuous time: the full real-phase maximum is attained at
one of the two cutoff points. Equality strengthens the paper's inequality (107). -/
theorem Spatial.lemma_2_10 (E : Spatial) (t : ℝ≥0) (m : ℕ) (u θ v : ℝ)
    (C : SpliceCertificate E E.descentDomain (E.phase t m) u θ)
    (hθ : 0 < θ) (hπ : θ < Real.pi) (hv : 0 < v) (hvφ : v < Splice.phi E.bounds.Rcircle θ) :
    IsGreatest ((fun z => (E.phase t m z).re) '' EndpointReduction.longTrace
      (Splice.curve (E.phase t m) u E.bounds.Rcircle θ) (Splice.extent E.bounds.Rcircle θ) v)
      (EndpointReduction.endpointMax (E.phase t m) (Splice.curve (E.phase t m) u E.bounds.Rcircle θ) v) := by
  apply (E.lemma_2_10_certificate t m u θ v C hθ hπ hv hvφ).real_max
  intro z hz k heq
  apply C.admissibleCurve.avoids_rate k
  have hh := C.longTrace_in_trace v hz
  rwa [heq] at hh

/-- Lemma 2.10 in mixed discrete time: both full closed-contour maxima and
ordinary phase maximum on its logarithmic domain, with no endpoint-avoidance
hypothesis. The extended logarithm assigns minus infinity to Bernoulli zeros. -/
theorem Discrete.lemma_2_10 (E : Discrete) (t m : ℕ) (u θ v : ℝ)
    (C : SpliceCertificate E.toSpatial E.descentDomain (E.phase t m) u θ)
    (hθ : 0 < θ) (hπ : θ < Real.pi) (hv : 0 < v) (hvφ : v < Splice.phi E.bounds.Rcircle θ) :
    EndpointReduction.Certificate E.descentDomain (E.phase t m) (E.phaseWeight t m)
      (Splice.curve (E.phase t m) u E.bounds.Rcircle θ) (Splice.extent E.bounds.Rcircle θ) v :=
  C.endpoint_reduction _ hθ hπ (E.spliceAnalyticData t m).contains_nonreal
    (E.phaseWeight_continuousOn t m C) (E.exp_phase_on_domain t m) v hv hvφ

/-- The ordinary real-valued reading of (107) on the entire compact contour,
when its identified endpoint belongs to the paper's logarithmic domain. -/
theorem Discrete.lemma_2_10_regular (E : Discrete) (t m : ℕ) (u θ v : ℝ)
    (C : SpliceCertificate E.toSpatial E.descentDomain (E.phase t m) u θ)
    (hθ : 0 < θ) (hπ : θ < Real.pi) (hv : 0 < v) (hvφ : v < Splice.phi E.bounds.Rcircle θ)
    (hend : Splice.curve (E.phase t m) u E.bounds.Rcircle θ (Splice.extent E.bounds.Rcircle θ) ∈ E.descentDomain) :
    IsGreatest ((fun z => (E.phase t m z).re) '' EndpointReduction.longTrace
      (Splice.curve (E.phase t m) u E.bounds.Rcircle θ) (Splice.extent E.bounds.Rcircle θ) v)
      (EndpointReduction.endpointMax (E.phase t m) (Splice.curve (E.phase t m) u E.bounds.Rcircle θ) v) := by
  apply (E.lemma_2_10 t m u θ v C hθ hπ hv hvφ).real_max
  rintro z ⟨x, hx, rfl⟩
  exact C.closed_in_domain_of_endpoint hθ hπ (E.spliceAnalyticData t m).contains_nonreal hend x (abs_le.mp hx.2)

end CollisionTail

namespace CollisionTail

/-- The paper's compact complementary contour, using the selected saddle. -/
noncomputable def Spatial.complementaryContour (E : Spatial) (t : ℝ≥0) (m : ℕ) (θ v : ℝ) : Set ℂ :=
  EndpointReduction.longTrace (Splice.curve (E.phase t m) (E.stationaryPoint t m).re E.bounds.Rcircle θ)
    (Splice.extent E.bounds.Rcircle θ) v
noncomputable def Discrete.complementaryContour (E : Discrete) (t m : ℕ) (θ v : ℝ) : Set ℂ :=
  EndpointReduction.longTrace (Splice.curve (E.phase t m) (E.stationaryPoint t m).re E.bounds.Rcircle θ)
    (Splice.extent E.bounds.Rcircle θ) v

/-- Lemma 2.10 for all sufficiently large times and all window endpoints,
with a single angle bound inherited from Corollary 2.9. -/
theorem Spatial.lemma_2_10_eventually (E : Spatial) (C : Cesaro E.rate) :
    ∃ θC : ℝ, 0 < θC ∧ ∀ᶠ t in atTop, ∀ m : ℕ, (E.scales C).inWindow t m →
      ∀ θ : ℝ, 0 < θ → θ < θC → ∀ v : ℝ, 0 < v → v < Splice.phi E.bounds.Rcircle θ →
        IsGreatest ((fun z => (E.phase t m z).re) '' E.complementaryContour t m θ v)
          (EndpointReduction.endpointMax (E.phase t m)
            (Splice.curve (E.phase t m) (E.stationaryPoint t m).re E.bounds.Rcircle θ) v) := by
  obtain ⟨θC, hθC, ht⟩ := E.corollary_2_9 C
  refine ⟨min θC Real.pi, lt_min hθC Real.pi_pos, ?_⟩
  filter_upwards [ht] with t ht m hm θ hθ hbound v hv hvφ
  have hh := ht m hm θ hθ (hbound.trans_le (min_le_left _ _))
  exact E.lemma_2_10 t m _ θ v hh.2 hθ (hbound.trans_le (min_le_right _ _)) hv hvφ

/-- The unconditional full-contour endpoint reduction in discrete time,
including zero Bernoulli factors at the compact endpoint. -/
theorem Discrete.lemma_2_10_eventually (E : Discrete) (C : Cesaro E.rate) :
    ∃ θC : ℝ, 0 < θC ∧ ∀ᶠ t in atTop, ∀ m : ℕ, (E.scales C).inWindow t m →
      ∀ θ : ℝ, 0 < θ → θ < θC → ∀ v : ℝ, 0 < v → v < Splice.phi E.bounds.Rcircle θ →
        EndpointReduction.Certificate E.descentDomain (E.phase t m) (E.phaseWeight t m)
          (Splice.curve (E.phase t m) (E.stationaryPoint t m).re E.bounds.Rcircle θ)
          (Splice.extent E.bounds.Rcircle θ) v := by
  obtain ⟨θC, hθC, ht⟩ := E.corollary_2_9 C
  refine ⟨min θC Real.pi, lt_min hθC Real.pi_pos, ?_⟩
  filter_upwards [ht] with t ht m hm θ hθ hbound v hv hvφ
  have hh := ht m hm θ hθ (hbound.trans_le (min_le_left _ _))
  exact E.lemma_2_10 t m _ θ v hh.2 hθ (hbound.trans_le (min_le_right _ _)) hv hvφ

end CollisionTail
