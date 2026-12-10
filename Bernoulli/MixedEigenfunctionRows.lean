module

public import Bernoulli.MixedProbability
public import Bernoulli.PathEigenfunction

/-! One-step eigenfunctions and uniform absolute moment bounds for mixed updates. -/
@[expose] public section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

namespace Mixed

noncomputable def multiplier (E : Environment) (r : ℕ) (w : ℂ) : ℂ :=
  if E.geometric r then (1 + (E.beta r : ℂ) * w)⁻¹ else 1 - (E.alpha r : ℂ) * w

theorem bernoulli_rho_atoms (E : Bernoulli.Environment) (r x z : ℕ) (w : ℂ) :
    (Bernoulli.step E r x z : ℂ) * Inhomogeneous.rho E.rate z w =
      (if z = x then (1 - (E.rate x : ℂ) * E.alpha r) * Inhomogeneous.rho E.rate x w else 0) +
      (if z = x + 1 then ((E.rate x : ℂ) * E.alpha r) * Inhomogeneous.rho E.rate (x + 1) w else 0) := by
  by_cases h₀ : z = x
  · subst z
    simp [Bernoulli.step]
  · by_cases h₁ : z = x + 1
    · subst z
      simp [Bernoulli.step]
    · simp [Bernoulli.step, h₀, h₁]

theorem bernoulli_rho_hasSum (E : Bernoulli.Environment) (r x : ℕ) (w : ℂ) :
    HasSum (fun z => (Bernoulli.step E r x z : ℂ) * Inhomogeneous.rho E.rate z w)
      (Inhomogeneous.rho E.rate x w * (1 - (E.alpha r : ℂ) * w)) := by
  have h := (hasSum_ite_eq x ((1 - (E.rate x : ℂ) * E.alpha r) * Inhomogeneous.rho E.rate x w)).add
    (hasSum_ite_eq (x + 1) (((E.rate x : ℂ) * E.alpha r) * Inhomogeneous.rho E.rate (x + 1) w))
  have hv := Bernoulli.one_step_eigenfunction E r x w
  simp only [Bernoulli.rho] at hv
  simpa only [← bernoulli_rho_atoms, hv, mul_comm (1 - (E.alpha r : ℂ) * w)] using h

theorem bernoulli_rho_norm_hasSum (E : Bernoulli.Environment) (r x : ℕ) (w : ℂ) :
    HasSum (fun z => ‖(Bernoulli.step E r x z : ℂ) * Inhomogeneous.rho E.rate z w‖)
      (‖(1 - (E.rate x : ℂ) * E.alpha r) * Inhomogeneous.rho E.rate x w‖ +
        ‖((E.rate x : ℂ) * E.alpha r) * Inhomogeneous.rho E.rate (x + 1) w‖) := by
  have hn (z : ℕ) : ‖(Bernoulli.step E r x z : ℂ) * Inhomogeneous.rho E.rate z w‖ =
      (if z = x then ‖(1 - (E.rate x : ℂ) * E.alpha r) * Inhomogeneous.rho E.rate x w‖ else 0) +
      (if z = x + 1 then ‖((E.rate x : ℂ) * E.alpha r) * Inhomogeneous.rho E.rate (x + 1) w‖ else 0) := by
    by_cases h₀ : z = x
    · subst z; simp [bernoulli_rho_atoms]
    · by_cases h₁ : z = x + 1
      · subst z; simp [bernoulli_rho_atoms]
      · simp [bernoulli_rho_atoms, h₀, h₁]
  simpa only [← hn] using
    (hasSum_ite_eq x ‖(1 - (E.rate x : ℂ) * E.alpha r) * Inhomogeneous.rho E.rate x w‖).add
      (hasSum_ite_eq (x + 1) ‖((E.rate x : ℂ) * E.alpha r) * Inhomogeneous.rho E.rate (x + 1) w‖)

/-- A rate-independent bound on the absolute Bernoulli eigenfunction moment. -/
theorem bernoulli_rho_norm_bound (E : Bernoulli.Environment) (r x : ℕ) (w : ℂ) :
    (∑' z, ‖(Bernoulli.step E r x z : ℂ) * Inhomogeneous.rho E.rate z w‖) ≤
      (1 + E.alpha r * ‖w‖) * ‖Inhomogeneous.rho E.rate x w‖ := by
  rw [(bernoulli_rho_norm_hasSum E r x w).tsum_eq]
  let p := E.rate x * E.alpha r
  have hp : 0 ≤ p := mul_nonneg (E.rate_pos x).le (E.alpha_nonneg r)
  have hp1 : p ≤ 1 := E.admissible x r
  have hA : ‖(1 - (E.rate x : ℂ) * E.alpha r) * Inhomogeneous.rho E.rate x w‖ =
      (1 - p) * ‖Inhomogeneous.rho E.rate x w‖ := by
    rw [norm_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp1)]
  have hB : ((E.rate x : ℂ) * E.alpha r) * Inhomogeneous.rho E.rate (x + 1) w =
      ((p : ℂ) - (E.alpha r : ℂ) * w) * Inhomogeneous.rho E.rate x w := by
    have h := Bernoulli.one_step_eigenfunction E r x w
    simp only [Bernoulli.rho] at h
    dsimp [p]
    push_cast
    linear_combination h
  rw [hA, hB, norm_mul]
  have hn : ‖(p : ℂ) - (E.alpha r : ℂ) * w‖ ≤ p + E.alpha r * ‖w‖ := by
    calc
      _ ≤ ‖(p : ℂ)‖ + ‖(E.alpha r : ℂ) * w‖ := norm_sub_le _ _
      _ = _ := by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp,
        abs_of_nonneg (E.alpha_nonneg r)]
  nlinarith [mul_le_mul_of_nonneg_right hn (norm_nonneg (Inhomogeneous.rho E.rate x w))]

/-- A uniform geometric contraction bounds the absolute moment for every start. -/
theorem geometric_rho_norm_bound (E : Geometric.Environment) (r x : ℕ) (w : ℂ)
    (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1)
    (hfactor : ∀ z, ‖Geometric.spectralFactor E r z w‖ ≤ q) :
    Summable (fun z => ‖(Geometric.step E r x z : ℂ) * Inhomogeneous.rho E.rate z w‖) ∧
      (∑' z, ‖(Geometric.step E r x z : ℂ) * Inhomogeneous.rho E.rate z w‖) ≤
        (1 - q)⁻¹ * ‖Inhomogeneous.rho E.rate x w‖ := by
  have hs := Geometric.eigenTerm_summable_norm_of_contraction E r x w q hq hq1 hfactor
  have hshift : HasSum (fun k => ‖(Geometric.step E r x (k + x) : ℂ) *
      Inhomogeneous.rho E.rate (k + x) w‖) (∑' k, ‖Geometric.eigenTerm E r x k w‖) := by
    simpa [Geometric.eigenTerm, Nat.add_comm] using hs.hasSum
  have hz : (∑ z ∈ Finset.range x,
      ‖(Geometric.step E r x z : ℂ) * Inhomogeneous.rho E.rate z w‖) = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    simp [Geometric.step_eq_zero_of_lt E r x z (Finset.mem_range.mp hz)]
  have hwhole := (hasSum_nat_add_iff (f := fun z =>
    ‖(Geometric.step E r x z : ℂ) * Inhomogeneous.rho E.rate z w‖) x).mp hshift
  simp only [hz, add_zero] at hwhole
  refine ⟨hwhole.summable, ?_⟩
  rw [hwhole.tsum_eq]
  calc
    _ ≤ ∑' k, ‖Inhomogeneous.rho E.rate x w‖ * q ^ k :=
      Summable.tsum_le_tsum (fun k => Geometric.eigenTerm_norm_le E r x k w q hq hfactor)
        hs ((summable_geometric_of_lt_one hq hq1).mul_left ‖Inhomogeneous.rho E.rate x w‖)
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq hq1, mul_comm]

/-- The complex eigenfunction identity for either update at absolute time r. -/
theorem row_eigenfunction (E : Environment) (r x : ℕ) (w : ℂ) (L M U : ℝ)
    (hU : 0 < U) (hL : ∀ z, L ≤ E.rate z) (hM : ∀ z, E.rate z ≤ M)
    (hbeta : E.beta r ≤ U) (hw : ‖w - (L : ℂ)‖ < L + U⁻¹) :
    HasSum (fun z => (step E r x z : ℂ) * Inhomogeneous.rho E.rate z w)
      (Inhomogeneous.rho E.rate x w * multiplier E r w) := by
  cases h : E.geometric r with
  | false => simpa [step, multiplier, h] using bernoulli_rho_hasSum E.toEnvironment r x w
  | true =>
    simpa [step, multiplier, h, div_eq_mul_inv, Environment.toGeometric] using
      Geometric.step_eigenfunction_hasSum E.toGeometric r x w L M U hU hL hM hbeta hw

/-- The absolute-moment constant is uniform in the starting site. -/
theorem exists_row_norm_bound (E : Environment) (r : ℕ) (w : ℂ) (L M U : ℝ)
    (hU : 0 < U) (hL : ∀ z, L ≤ E.rate z) (hM : ∀ z, E.rate z ≤ M)
    (hbeta : E.beta r ≤ U) (hw : ‖w - (L : ℂ)‖ < L + U⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
      Summable (fun z => ‖(step E r x z : ℂ) * Inhomogeneous.rho E.rate z w‖) ∧
      (∑' z, ‖(step E r x z : ℂ) * Inhomogeneous.rho E.rate z w‖) ≤ C * ‖Inhomogeneous.rho E.rate x w‖ := by
  cases h : E.geometric r with
  | false =>
    refine ⟨1 + E.alpha r * ‖w‖, add_nonneg zero_le_one
      (mul_nonneg (E.alpha_nonneg r) (norm_nonneg w)), ?_⟩
    intro x
    simpa [step, h] using
      And.intro (bernoulli_rho_norm_hasSum E.toEnvironment r x w).summable
        (bernoulli_rho_norm_bound E.toEnvironment r x w)
  | true =>
    obtain ⟨q, hq, hq1, hfactor⟩ := Geometric.exists_spectral_contraction E.toGeometric r w L M hL hM
      (Geometric.spectral_margin_of_disk E.toGeometric r w L U hU hbeta hw)
    refine ⟨(1 - q)⁻¹, inv_nonneg.mpr (by linarith), ?_⟩
    intro x
    simpa [step, h, Environment.toGeometric] using geometric_rho_norm_bound E.toGeometric r x w q hq hq1 hfactor

end Mixed
