module
public import Bernoulli.CoefficientEstimates

/-! Proposition 2.11: (108), (109), and the coefficient definition (112).
Even indices are written as 2*k. At k=0, Nat's 0!!=1 implements (-1)!!=1.
The proof supplies explicit, possibly larger constants from absolute Gaussian
moments instead of the paper's Bell-polynomial remainder constants. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail

theorem selectedZero_spec_of_critical (g : ℂ → ℂ) (hcrit : g (Stationary.selectedZero g) = 0) :
    Stationary.IsLeastZero g (Stationary.selectedZero g) ∧
      ∀ v : ℂ, Stationary.IsLeastZero g v → v = Stationary.selectedZero g := by
  classical
  by_cases h : ∃! u : ℂ, Stationary.IsLeastZero g u
  · have hs := Classical.choose_spec h.exists
    have he : Stationary.selectedZero g = Classical.choose h.exists := by
      simp only [Stationary.selectedZero, dite_eq_left h]
    rw [he]
    exact ⟨hs, fun v hv => h.unique hv hs⟩
  · have he : Stationary.selectedZero g = 0 := by
      simp only [Stationary.selectedZero, dite_eq_right h]
    have hz : g 0 = 0 := by rwa [he] at hcrit
    have hl : Stationary.IsLeastZero g 0 := ⟨hz, fun v _ => by simpa only [norm_zero] using norm_nonneg v⟩
    have hu : ∀ v : ℂ, Stationary.IsLeastZero g v → v = 0 := by
      intro v hv
      apply norm_eq_zero.mp
      exact le_antisymm (by simpa only [norm_zero] using hv.2 0 hz) (norm_nonneg v)
    exact False.elim (h ⟨0, hl, hu⟩)

theorem decouplingExponent_eq : decouplingExponent = 1 / (8 * (2 : ℝ) ^ (1 / 3 : ℝ)) := by
  dsimp [decouplingExponent, Saddle.decayConstant]
  ring

def Proposition211 {T : Type} [SemilatticeSup T] [Nonempty T] (M : DecouplingModel T) : Prop :=
  ∃ K θ : ℝ, 0 < K ∧ 0 < θ ∧ θ < Real.pi ∧ ∃ Tdec : T,
    (∀ t ≥ Tdec, ∀ m : ℕ, M.scales.inWindow t m →
      (Stationary.IsLeastZero (iteratedDeriv 1 (M.phase t m)) (saddle (M.phase t m) : ℂ) ∧
        (∀ v : ℂ, Stationary.IsLeastZero (iteratedDeriv 1 (M.phase t m)) v → v = (saddle (M.phase t m) : ℂ)) ∧
        |saddle (M.phase t m)| < M.scales.spatial.bounds.Rtwo) ∧
      0 < M.probability t 0 m ∧ ‖M.leading t m‖ / 2 ≤ M.probability t 0 m ∧
      ∀ x : ℕ, ‖(M.probability t x m : ℂ) / (M.probability t 0 m : ℂ) -
          ∑ n ∈ Finset.range (x + 1), iteratedDeriv n (rho M.scales.spatial.rate x)
            (saddle (M.phase t m) : ℂ) / (n.factorial : ℂ) * M.eta t m n‖ ≤
        decouplingConstant M.scales.spatial K θ x *
          Real.exp (-decouplingExponent * M.scales.sigma t ^ (2 / 3 : ℝ))) ∧
    (∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ Tn : T, Tdec ≤ Tn ∧
      ∀ t ≥ Tn, ∀ m : ℕ, M.scales.inWindow t m →
        ‖M.eta t m (2 * k) - (-1 : ℂ) ^ k * ((2 * k - 1).doubleFactorial : ℂ) *
          (M.scales.sigma t ^ (-((2 * k : ℕ) : ℝ)) : ℝ)‖ ≤
          C * Real.sqrt (M.scales.gamma t) * M.scales.sigma t ^ (-((2 * k : ℕ) : ℝ))) ∧
    (∀ n : ℕ, Odd n → ∃ C : ℝ, 0 < C ∧ ∃ Tn : T, Tdec ≤ Tn ∧
      ∀ t ≥ Tn, ∀ m : ℕ, M.scales.inWindow t m →
        ‖M.eta t m n‖ ≤ C * M.scales.sigma t ^ (-((n : ℝ) + 1)))

theorem DecouplingModel.proposition_2_11 {T : Type} [SemilatticeSup T] [Nonempty T]
    (M : DecouplingModel T) (R : CurvatureReplacementProperties M.scales M.phase) : Proposition211 M := by
  obtain ⟨K, θ, hK, hθ, hπ, ht⟩ := M.decoupling_estimate
  obtain ⟨_, _, _, _, _, _, _, hc⟩ := M.saddle_properties
  have hboth := ht.and hc
  obtain ⟨Tdec, hdec⟩ := eventually_atTop.mp hboth
  obtain ⟨heven, hodd⟩ := M.coefficient_estimates R
  refine ⟨K, θ, hK, hθ, hπ, Tdec, ?_, ?_, ?_⟩
  · intro t ht m hmwin
    have C := (hdec t ht).2 m hmwin
    have hcrit : iteratedDeriv 1 (M.phase t m) (Stationary.selectedZero (iteratedDeriv 1 (M.phase t m))) = 0 := by
      rw [C.real]
      exact C.critical
    have hs := selectedZero_spec_of_critical _ hcrit
    rw [C.real] at hs
    exact ⟨⟨hs.1, hs.2, by linarith [C.small, M.scales.spatial.bounds.Rtwo_pos]⟩, (hdec t ht).1 m hmwin⟩
  · intro k
    obtain ⟨C, hC, hc⟩ := heven k
    obtain ⟨T₀, hT⟩ := eventually_atTop.mp hc
    exact ⟨C, hC, Tdec ⊔ T₀, le_sup_left, fun t ht => hT t (le_sup_right.trans ht)⟩
  · intro n hn
    obtain ⟨C, hC, hc⟩ := hodd n hn
    obtain ⟨T₀, hT⟩ := eventually_atTop.mp hc
    exact ⟨C, hC, Tdec ⊔ T₀, le_sup_left, fun t ht => hT t (le_sup_right.trans ht)⟩

theorem Spatial.proposition_2_11 (E : Spatial) (C : Cesaro E.rate) :
    Proposition211 (E.decouplingModel C) :=
  (E.decouplingModel C).proposition_2_11 (E.curvatureReplacement C)

theorem Discrete.proposition_2_11 (E : Discrete) (C : Cesaro E.rate) :
    Proposition211 (E.decouplingModel C) :=
  (E.decouplingModel C).proposition_2_11 (E.curvatureReplacement C)

end CollisionTail
