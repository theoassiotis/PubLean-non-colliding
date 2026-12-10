module
public import Bernoulli.Lemma39
public import Bernoulli.DecouplingIdentities
public import Bernoulli.StationaryRegimes

/-! Equation (231) with the actual stationary-point selection and local
contour coefficients in the continuous and mixed discrete regimes. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Inhomogeneous Filter
open scoped Topology NNReal
namespace CollisionTail

/-- The exact statement of (231); the sums have proved finite support. -/
def DeterminantExpansion {T : Type} [SemilatticeSup T] [Nonempty T]
    (M : DecouplingModel T) (t : T) : Prop :=
  ∀ (N : ℕ) (x y : Fin N → ℕ),
    (Matrix.of fun i j => ∑ n ∈ Finset.range (x i + 1),
      iteratedDeriv n (rho M.scales.spatial.rate (x i))
        (Stationary.selectedZero (iteratedDeriv 1 (M.phase t (y j)))) /
          (n.factorial : ℂ) * M.eta t (y j) n).det =
    (N.factorial : ℂ)⁻¹ * ∑' n : Fin N → ℕ, ∑' k : Fin N → ℕ,
      expansionTerm M.scales.spatial.rate x (fun j => stationaryShift M.scales M.phase t (y j))
        (fun n j => M.eta t (y j) n) (M.scales.sigma t : ℂ) n k

theorem DecouplingModel.lemma_3_9 {T : Type} [SemilatticeSup T] [Nonempty T]
    (M : DecouplingModel T) (t : T) (hσ : 0 < M.scales.sigma t) :
    DeterminantExpansion M t := by
  intro N x y
  exact Inhomogeneous.lemma_3_9 M.scales.spatial.rate x
    (fun j => Stationary.selectedZero (iteratedDeriv 1 (M.phase t (y j))))
    (fun n j => M.eta t (y j) n) (M.scales.sigma t : ℂ) (Complex.ofReal_ne_zero.mpr hσ.ne')

/-- Lemma 3.9 in continuous time. The identity is algebraic and so holds for
all endpoints, including the full endpoint window stipulated by the source. -/
theorem Spatial.lemma_3_9 (E : Spatial) (C : Cesaro E.rate) :
    ∃ T₀ : ℝ≥0, ∀ t > T₀, DeterminantExpansion (E.decouplingModel C) t := by
  obtain ⟨T₀, ht⟩ := eventually_atTop.mp ((E.scales C).sigma_pos_eventually (E.mean_tendsto C))
  exact ⟨T₀, fun t hT => (E.decouplingModel C).lemma_3_9 t (ht t hT.le)⟩

theorem Discrete.lemma_3_9 (E : Discrete) (C : Cesaro E.rate) :
    ∃ T₀ : ℕ, ∀ t > T₀, DeterminantExpansion (E.decouplingModel C) t := by
  obtain ⟨T₀, ht⟩ := eventually_atTop.mp ((E.scales C).sigma_pos_eventually E.meanSum_tendsto)
  exact ⟨T₀, fun t hT => (E.decouplingModel C).lemma_3_9 t (ht t hT.le)⟩

end CollisionTail
