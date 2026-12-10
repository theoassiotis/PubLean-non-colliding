module
public import Bernoulli.SpliceCertificate

/-! Corollary 2.9, with a uniform angle and time threshold in both regimes. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Filter Set
open scoped Topology NNReal
namespace CollisionTail

def SpliceProperties {T : Type} [Preorder T] (S : ScaleData T)
    (phase : T → ℕ → ℂ → ℂ) (Ω : Set ℂ) : Prop :=
  ∃ θC : ℝ, 0 < θC ∧ ∀ᶠ t in atTop, ∀ m : ℕ, S.inWindow t m →
    ∀ θ : ℝ, 0 < θ → θ < θC →
      Stationary.selectedZero (iteratedDeriv 1 (phase t m)) =
        ((Stationary.selectedZero (iteratedDeriv 1 (phase t m))).re : ℂ) ∧
      SpliceCertificate S.spatial Ω (phase t m)
        (Stationary.selectedZero (iteratedDeriv 1 (phase t m))).re θ

theorem corollary_2_9 {T : Type} [SemilatticeSup T] [Nonempty T]
    {S : ScaleData T} {phase : T → ℕ → ℂ → ℂ} {Ω : Set ℂ}
    (L : LocalDescentProperties S phase) (P : StationaryProperties S phase)
    (hm : Tendsto S.mean atTop atTop)
    (A : ∀ t m, SpliceAnalyticData S.spatial Ω (phase t m)) :
    SpliceProperties S phase Ω := by
  obtain ⟨M₁, M₂, ε, hM₁, hM₂, hε, hlocal⟩ := L
  have hsmall := P.selected_small_eventually hm S.spatial.bounds.spliceGap S.spatial.bounds.spliceGap_pos
  refine ⟨S.spatial.bounds.spliceAngle M₁ M₂ ε,
    S.spatial.bounds.spliceAngle_pos M₁ M₂ ε hM₁ hM₂ hε, ?_⟩
  filter_upwards [hlocal, hsmall] with t hl hs m hmwin θ hθ hθC
  obtain ⟨C, _⟩ := hl m hmwin
  let z := Stationary.selectedZero (iteratedDeriv 1 (phase t m))
  have hu : |z.re| < S.spatial.bounds.spliceGap :=
    (Complex.abs_re_le_norm z).trans_lt (hs m hmwin)
  have C' : LocalCurveCertificate (phase t m) (z.re : ℂ) M₁ M₂ ε := by
    change LocalCurveCertificate (phase t m)
      ((Stationary.selectedZero (iteratedDeriv 1 (phase t m))).re : ℂ) M₁ M₂ ε
    rw [← C.real]
    exact C
  have D := Splice.smallAngleData S.spatial.bounds (phase t m) z.re M₁ M₂ ε θ
    hM₁ hM₂ hε hu hθ hθC C'
  exact ⟨C.real, (A t m).certificate S.spatial Ω (phase t m) z.re M₁ M₂ ε θ C' D⟩

theorem Spatial.corollary_2_9 (E : Spatial) (C : Cesaro E.rate) :
    SpliceProperties (E.scales C) E.phase E.descentDomain :=
  CollisionTail.corollary_2_9 (E.proposition_2_8 C) (E.proposition_2_4 C)
    (E.mean_tendsto C) E.spliceAnalyticData

theorem Discrete.corollary_2_9 (E : Discrete) (C : Cesaro E.rate) :
    SpliceProperties (E.scales C) E.phase E.descentDomain :=
  CollisionTail.corollary_2_9 (E.proposition_2_8 C) (E.proposition_2_4 C)
    E.meanSum_tendsto E.spliceAnalyticData

/-- The explicit threshold form, stronger than the source's strict lower time. -/
theorem SpliceProperties.threshold {T : Type} [SemilatticeSup T] [Nonempty T]
    {S : ScaleData T} {phase : T → ℕ → ℂ → ℂ} {Ω : Set ℂ} (P : SpliceProperties S phase Ω) :
    ∃ θC : ℝ, 0 < θC ∧ ∃ TC : T, ∀ t ≥ TC, ∀ m : ℕ, S.inWindow t m →
      ∀ θ : ℝ, 0 < θ → θ < θC →
        SpliceCertificate S.spatial Ω (phase t m)
          (Stationary.selectedZero (iteratedDeriv 1 (phase t m))).re θ := by
  obtain ⟨θC, hθC, ht⟩ := P
  obtain ⟨TC, hT⟩ := eventually_atTop.mp ht
  exact ⟨θC, hθC, TC, fun t ht m hm θ hp hh => (hT t ht m hm θ hp hh).2⟩

/-- The resulting positive contour is directly usable by Proposition 2.1. -/
noncomputable def SpliceCertificate.admissibleCurve {E : Spatial} {Ω : Set ℂ} {f : ℂ → ℂ}
    {u θ : ℝ} (C : SpliceCertificate E Ω f u θ) : AdmissibleCurve E where
  curve := Splice.closedCurve f u E.bounds.Rcircle θ C.phi_pos.ne'
  halfplane := C.halfplane
  avoids_interval := C.avoids_interval
  encloses_interval := C.winding_interval

end CollisionTail
