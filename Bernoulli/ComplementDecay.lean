module
public import Bernoulli.SaddleRegimes

/-! Step 5 of Proposition 2.11: uniform pointwise exponential decay of the
actual branch-free phase weight on the full complementary contour. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Complex Metric Set Filter
open scoped Topology NNReal
namespace CollisionTail

noncomputable def complementaryAtCutoff {T : Type} (S : ScaleData T)
    (phase : T → ℕ → ℂ → ℂ) (t : T) (m : ℕ) (θ : ℝ) : Set ℂ :=
  EndpointReduction.longTrace (Splice.curve (phase t m) (saddle (phase t m)) S.spatial.bounds.Rcircle θ)
    (Splice.extent S.spatial.bounds.Rcircle θ) (phaseCutoff (phase t m))

def ComplementDecayProperties {T : Type} [Preorder T] (S : ScaleData T)
    (phase weight : T → ℕ → ℂ → ℂ) : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ θ < Real.pi ∧ ∀ᶠ t in atTop, ∀ m : ℕ, S.inWindow t m →
    (0 < phaseCutoff (phase t m) ∧ phaseCutoff (phase t m) < Splice.phi S.spatial.bounds.Rcircle θ) ∧
    ∀ z ∈ complementaryAtCutoff S phase t m θ,
      ‖weight t m z‖ ≤ Real.exp ((phase t m (saddle (phase t m) : ℂ)).re -
        Saddle.decayConstant * S.sigma t ^ (2 / 3 : ℝ))

theorem complementDecay {T : Type} [SemilatticeSup T] [Nonempty T]
    {S : ScaleData T} {phase weight : T → ℕ → ℂ → ℂ} {Ω : Set ℂ}
    (P : SaddleProperties S phase) (V : SpliceProperties S phase Ω)
    (hm : Tendsto S.mean atTop atTop)
    (hΩ : ∀ z : ℂ, z.im ≠ 0 → z ∈ Ω)
    (hW : ∀ t m u θ (C : SpliceCertificate S.spatial Ω (phase t m) u θ),
      ContinuousOn (weight t m) C.admissibleCurve.curve.trace)
    (hexp : ∀ t m z, z ∈ Ω → Complex.exp (phase t m z) = weight t m z) :
    ComplementDecayProperties S phase weight := by
  have Psmall := P
  obtain ⟨K, Q, r, hK, hQ, hr, _, hcert⟩ := P
  obtain ⟨θC, hθC, hv⟩ := V
  let θ := min θC Real.pi / 2
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθC' : θ < θC := by have hh := min_le_left θC Real.pi; dsimp [θ]; linarith
  have hθπ : θ < Real.pi := by have hh := min_le_right θC Real.pi; dsimp [θ]; linarith [Real.pi_pos]
  have hφ := Splice.phi_pos S.spatial.bounds.Rcircle_pos hθ hθπ
  let ε := min (Splice.phi S.spatial.bounds.Rcircle θ) (min r (4 * Q)⁻¹)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall := Psmall.cutoff_small_eventually hm ε hε
  refine ⟨θ, hθ, hθπ, ?_⟩
  filter_upwards [hcert, hv, hsmall, S.sigma_pos_eventually hm] with t hc hv hδ hσ m hmwin
  let f := phase t m
  let u := saddle f
  let b := saddleCurvature f
  let δ := phaseCutoff f
  have C := hc m hmwin
  have D := (hv m hmwin θ hθ hθC').2
  have hδeq : δ = Saddle.cutoff b := C.cutoff_eq
  have hδpos : 0 < δ := by rw [hδeq]; exact Saddle.cutoff_pos b C.curvature_pos
  have hδφ : δ < Splice.phi S.spatial.bounds.Rcircle θ :=
    (hδ m hmwin).trans_le (min_le_left _ _)
  have hδr : δ ≤ r := (hδ m hmwin).le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδQ : Q * δ ≤ 1 / 4 := by
    have hbound := (hδ m hmwin).le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hh := mul_le_mul_of_nonneg_left hbound hQ.le
    have heq : Q * (4 * Q)⁻¹ = 1 / 4 := by field_simp
    rwa [heq] at hh
  have hlocal (x : ℝ) (hx : |x| = δ) :
      (f (LocalDescent.curve f u x)).re ≤ (f (u : ℂ)).re - b ^ (1 / 3 : ℝ) / 4 :=
    Saddle.endpoint_decay f u b Q r C.curvature_pos hQ.le (by rwa [← hδeq])
      (by rwa [← hδeq]) C.remainder x (hx.trans hδeq)
  have hminus : -δ ∈ Icc (-Splice.phi S.spatial.bounds.Rcircle θ) (Splice.phi S.spatial.bounds.Rcircle θ) :=
    ⟨by linarith, by linarith [hφ]⟩
  have hplus : δ ∈ Icc (-Splice.phi S.spatial.bounds.Rcircle θ) (Splice.phi S.spatial.bounds.Rcircle θ) :=
    ⟨by linarith [hφ], hδφ.le⟩
  have hmax : EndpointReduction.endpointMax f (Splice.curve f u S.spatial.bounds.Rcircle θ) δ ≤
      (f (u : ℂ)).re - Saddle.decayConstant * S.sigma t ^ (2 / 3 : ℝ) := by
    have hn := hlocal (-δ) (by rw [abs_neg, abs_of_pos hδpos])
    have hp := hlocal δ (abs_of_pos hδpos)
    have hh := Saddle.curvature_decay b (S.sigma t) hσ C.curvature_lower
    simp only [EndpointReduction.endpointMax, Descent.height, Splice.curve,
      ite_eq_left hminus, ite_eq_left hplus]
    exact max_le (by linarith) (by linarith)
  have E := D.endpoint_reduction (weight t m) hθ hθπ hΩ (hW t m u θ D) (hexp t m)
    δ hδpos hδφ
  refine ⟨⟨hδpos, hδφ⟩, ?_⟩
  intro z hz
  exact (E.modulus_max.2 ⟨z, hz, rfl⟩).trans (Real.exp_le_exp.mpr hmax)

theorem Spatial.complementDecay (E : Spatial) (C : Cesaro E.rate) :
    ComplementDecayProperties (E.scales C) E.phase E.phaseWeight :=
  CollisionTail.complementDecay (E.saddleProperties C) (E.corollary_2_9 C) (E.mean_tendsto C)
    (E.spliceAnalyticData 0 0).contains_nonreal
    (fun t m _ _ C => E.phaseWeight_continuousOn t m C) E.exp_phase_on_domain

theorem Discrete.complementDecay (E : Discrete) (C : Cesaro E.rate) :
    ComplementDecayProperties (E.scales C) E.phase E.phaseWeight :=
  CollisionTail.complementDecay (E.saddleProperties C) (E.corollary_2_9 C) E.meanSum_tendsto
    (E.spliceAnalyticData 0 0).contains_nonreal
    (fun t m _ _ C => E.phaseWeight_continuousOn t m C) E.exp_phase_on_domain

end CollisionTail
