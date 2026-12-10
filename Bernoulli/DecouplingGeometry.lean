module
public import Bernoulli.SpliceComplementParameters

/-! A single deterministic angle and eventual regime for the local and
complementary estimates of Proposition 2.11. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Complex Metric Set Filter
open scoped Topology
namespace CollisionTail

theorem decoupling_geometry {T : Type} [SemilatticeSup T] [Nonempty T]
    {S : ScaleData T} {phase : T → ℕ → ℂ → ℂ} {Ω : Set ℂ}
    (P : SaddleProperties S phase) (V : SpliceProperties S phase Ω)
    (hm : Tendsto S.mean atTop atTop) :
    ∃ K Q r θ : ℝ, 0 < K ∧ 0 < Q ∧ 0 < r ∧ r ≤ 1 ∧ 0 < θ ∧ θ < Real.pi ∧
      Splice.phi S.spatial.bounds.Rcircle θ ≤ r ∧
      ∀ᶠ t in atTop, ∀ m : ℕ, S.inWindow t m →
        SaddleCertificate S phase t m K Q r ∧
        SpliceCertificate S.spatial Ω (phase t m) (saddle (phase t m)) θ ∧
        0 < phaseCutoff (phase t m) ∧
        phaseCutoff (phase t m) < Splice.phi S.spatial.bounds.Rcircle θ ∧
        Q * phaseCutoff (phase t m) ≤ 1 / 4 := by
  have Ps := P
  obtain ⟨K, Q, r, hK, hQ, hr, hr₁, hcert⟩ := P
  obtain ⟨θC, hθC, hv⟩ := V
  let R := S.spatial.bounds.Rcircle
  have hR : 0 < R := S.spatial.bounds.Rcircle_pos
  let θ := min (min θC Real.pi) (r / R) / 2
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθC' : θ < θC := by
    have h₁ := min_le_left (min θC Real.pi) (r / R)
    have h₂ := min_le_left θC Real.pi
    dsimp [θ]; linarith
  have hθπ : θ < Real.pi := by
    have h₁ := min_le_left (min θC Real.pi) (r / R)
    have h₂ := min_le_right θC Real.pi
    dsimp [θ]; linarith [Real.pi_pos]
  have hθr : θ ≤ r / R := by have hh := min_le_right (min θC Real.pi) (r / R); dsimp [θ]; linarith [div_pos hr hR]
  have hφr : Splice.phi R θ ≤ r := by
    have hh := mul_le_mul_of_nonneg_left (Real.sin_le hθ.le) hR.le
    have hj := (le_div_iff₀ hR).mp hθr
    dsimp [Splice.phi]
    nlinarith
  let ε := min (Splice.phi R θ) (4 * Q)⁻¹
  have hε : 0 < ε := by dsimp [ε]; exact lt_min (Splice.phi_pos hR hθ hθπ) (by positivity)
  have hsmall := Ps.cutoff_small_eventually hm ε hε
  refine ⟨K, Q, r, θ, hK, hQ, hr, hr₁, hθ, hθπ, hφr, ?_⟩
  filter_upwards [hcert, hv, hsmall] with t hc hv hd m hmwin
  have C := hc m hmwin
  have hδpos : 0 < phaseCutoff (phase t m) := by rw [C.cutoff_eq]; exact Saddle.cutoff_pos _ C.curvature_pos
  have hδφ := (hd m hmwin).trans_le (min_le_left _ _)
  have hδQ : Q * phaseCutoff (phase t m) ≤ 1 / 4 := by
    have hh := mul_le_mul_of_nonneg_left ((hd m hmwin).le.trans (min_le_right _ _)) hQ.le
    have he : Q * (4 * Q)⁻¹ = 1 / 4 := by field_simp
    rwa [he] at hh
  exact ⟨C, (hv m hmwin θ hθ hθC').2, hδpos, hδφ, hδQ⟩

theorem SaddleCertificate.complement_decay {T : Type} {S : ScaleData T}
    {phase weight : T → ℕ → ℂ → ℂ} {Ω : Set ℂ}
    {t : T} {m : ℕ} {K Q r θ : ℝ} (C : SaddleCertificate S phase t m K Q r)
    (D : SpliceCertificate S.spatial Ω (phase t m) (saddle (phase t m)) θ)
    (hθ : 0 < θ) (hπ : θ < Real.pi) (hQ : 0 ≤ Q)
    (hδ : 0 < phaseCutoff (phase t m))
    (hδφ : phaseCutoff (phase t m) < Splice.phi S.spatial.bounds.Rcircle θ)
    (hδr : phaseCutoff (phase t m) ≤ r) (hδQ : Q * phaseCutoff (phase t m) ≤ 1 / 4)
    (hΩ : ∀ z : ℂ, z.im ≠ 0 → z ∈ Ω)
    (hW : ContinuousOn (weight t m) D.admissibleCurve.curve.trace)
    (hexp : ∀ z, z ∈ Ω → Complex.exp (phase t m z) = weight t m z) :
    ∀ z ∈ complementaryAtCutoff S phase t m θ,
      ‖weight t m z‖ ≤ Real.exp ((phase t m (saddle (phase t m) : ℂ)).re -
        (saddleCurvature (phase t m)) ^ (1 / 3 : ℝ) / 4) := by
  let f := phase t m
  let u := saddle f
  let δ := phaseCutoff f
  have hlocal (x : ℝ) (hx : |x| = δ) :
      (f (LocalDescent.curve f u x)).re ≤ (f (u : ℂ)).re - (saddleCurvature f) ^ (1 / 3 : ℝ) / 4 :=
    Saddle.endpoint_decay f u _ Q r C.curvature_pos hQ (by rwa [← C.cutoff_eq])
      (by rwa [← C.cutoff_eq]) C.remainder x (hx.trans C.cutoff_eq)
  have hminus : -δ ∈ Icc (-Splice.phi S.spatial.bounds.Rcircle θ) (Splice.phi S.spatial.bounds.Rcircle θ) :=
    ⟨by linarith, by linarith [D.phi_pos]⟩
  have hplus : δ ∈ Icc (-Splice.phi S.spatial.bounds.Rcircle θ) (Splice.phi S.spatial.bounds.Rcircle θ) :=
    ⟨by linarith [D.phi_pos], hδφ.le⟩
  have hmax : EndpointReduction.endpointMax f (Splice.curve f u S.spatial.bounds.Rcircle θ) δ ≤
      (f (u : ℂ)).re - (saddleCurvature f) ^ (1 / 3 : ℝ) / 4 := by
    have hn := hlocal (-δ) (by rw [abs_neg, abs_of_pos hδ])
    have hp := hlocal δ (abs_of_pos hδ)
    simp only [EndpointReduction.endpointMax, Descent.height, Splice.curve,
      ite_eq_left hminus, ite_eq_left hplus]
    exact max_le hn hp
  have E := D.endpoint_reduction (weight t m) hθ hπ hΩ hW hexp δ hδ hδφ
  intro z hz
  exact (E.modulus_max.2 ⟨z, hz, rfl⟩).trans (Real.exp_le_exp.mpr hmax)

end CollisionTail
