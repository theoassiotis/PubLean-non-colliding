module
public import Bernoulli.DecouplingModel

/-! The exact probability decomposition and the coefficient definition (112)
for the previously defined single-particle transition probabilities. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology
namespace CollisionTail

variable {T : Type} [SemilatticeSup T] [Nonempty T] (M : DecouplingModel T)

noncomputable def DecouplingModel.eta (t : T) (m n : ℕ) : ℂ :=
  Saddle.eta M.scales.spatial.rate m (M.phase t m) (saddle (M.phase t m)) (phaseCutoff (M.phase t m))
    (M.probability t 0 m : ℂ) n

noncomputable def DecouplingModel.tail (θ : ℝ) (t : T) (x m : ℕ) : ℂ :=
  Saddle.tailIntegral M.scales.spatial.rate m (M.phase t m) (saddle (M.phase t m))
    M.scales.spatial.bounds.Rcircle θ (phaseCutoff (M.phase t m)) (M.weight t m) (rho M.scales.spatial.rate x)

theorem DecouplingModel.decomposition (t : T) (m : ℕ) (K Q r θ : ℝ)
    (C : SaddleCertificate M.scales M.phase t m K Q r)
    (D : SpliceCertificate M.scales.spatial M.domain (M.phase t m) (saddle (M.phase t m)) θ)
    (hθ : 0 < θ) (hπ : θ < Real.pi) (hδ : 0 ≤ phaseCutoff (M.phase t m))
    (hδφ : phaseCutoff (M.phase t m) ≤ Splice.phi M.scales.spatial.bounds.Rcircle θ)
    (hδr : phaseCutoff (M.phase t m) ≤ r) (x : ℕ) :
    (M.probability t x m : ℂ) =
      Saddle.localIntegral M.scales.spatial.rate m (M.phase t m) (saddle (M.phase t m))
        (phaseCutoff (M.phase t m)) (rho M.scales.spatial.rate x) + M.tail θ t x m := by
  rw [M.contour t m _ θ D x]
  apply Saddle.spliced_decomposition _ _ _ _ _ _ _ _ _ D.phi_pos.ne' hδ hδφ
  · let φ := Splice.phi M.scales.spatial.bounds.Rcircle θ
    have hmem : ∀ y ∈ uIcc (-φ) φ, LocalDescent.curve (M.phase t m) (saddle (M.phase t m)) y ∈
        D.admissibleCurve.curve.trace := by
      intro y hy
      rw [uIcc_of_le (by linarith [D.phi_pos])] at hy
      change LocalDescent.curve _ _ y ∈ (Splice.closedCurve _ _ _ _ D.phi_pos.ne').trace
      rw [Splice.closedCurve_trace _ _ _ θ M.scales.spatial.bounds.Rcircle_pos hθ hπ]
      exact Or.inl ⟨y, hy, rfl⟩
    have hw := (M.weight_continuous t m _ θ D).comp
      (LocalDescent.curve_contDiff _ _).continuous.continuousOn hmem
    have hp := (rho_differentiable M.scales.spatial.rate x).continuous.comp
      (LocalDescent.curve_contDiff (M.phase t m) (saddle (M.phase t m))).continuous
    exact ((hp.continuousOn.mul (Saddle.velocity_continuous _ _).continuousOn).mul hw).intervalIntegrable
  · intro y hy
    exact (M.exp_phase t m _ ((M.analytic t m).small_mem_domain
      (C.image_small y ((abs_le.mpr hy).trans hδr)))).symm

theorem DecouplingModel.expansion_identity (t : T) (m : ℕ) (K Q r θ : ℝ)
    (C : SaddleCertificate M.scales M.phase t m K Q r)
    (D : SpliceCertificate M.scales.spatial M.domain (M.phase t m) (saddle (M.phase t m)) θ)
    (hθ : 0 < θ) (hπ : θ < Real.pi) (hδ : 0 ≤ phaseCutoff (M.phase t m))
    (hδφ : phaseCutoff (M.phase t m) ≤ Splice.phi M.scales.spatial.bounds.Rcircle θ)
    (hδr : phaseCutoff (M.phase t m) ≤ r) (hP : M.probability t 0 m ≠ 0) (x : ℕ) :
    (M.probability t x m : ℂ) / (M.probability t 0 m : ℂ) -
      ∑ n ∈ Finset.range (x + 1), iteratedDeriv n (rho M.scales.spatial.rate x)
        (saddle (M.phase t m) : ℂ) / (n.factorial : ℂ) * M.eta t m n =
        M.tail θ t x m / (M.probability t 0 m : ℂ) :=
  Saddle.normalized_expansion _ _ _ _ _ _ _ _ _ (Complex.ofReal_ne_zero.mpr hP)
    (C.phase_continuousOn hδ hδr (M.small_holomorphic t m))
    (M.decomposition t m K Q r θ C D hθ hπ hδ hδφ hδr x)

end CollisionTail
