module
public import Bernoulli.PathLocalizationScales

/-! A uniform exponential bound on births in a unit interval, obtained from
the already verified pure-birth eigenfunction identity. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail

theorem realRho_doubling (E : Spatial) (a L : ℕ) :
    realRho E.rate a (-E.bounds.B₁) * (2 : ℝ) ^ L ≤ realRho E.rate (a + L) (-E.bounds.B₁) := by
  have hw : -E.bounds.B₁ < E.bounds.L := by linarith [E.bounds.B₁_pos, E.bounds.L_pos]
  induction L with
  | zero => simp [realRho]
  | succ L ih =>
    change realRho E.rate a (-E.bounds.B₁) * (2 : ℝ) ^ (L + 1) ≤ realRho E.rate ((a + L) + 1) (-E.bounds.B₁)
    rw [realRho_succ, pow_succ]
    have hp := realRho_pos E (a + L) (-E.bounds.B₁) hw
    have hfac : 2 ≤ 1 - -E.bounds.B₁ / E.rate (a + L) := by
      have hh := (one_le_div (E.rate_pos (a + L))).mpr (E.rate_upper (a + L)).le
      rw [neg_div, sub_neg_eq_add]
      linarith
    have hm := mul_le_mul ih hfac (by norm_num) hp.le
    simpa only [mul_assoc] using hm

theorem Spatial.unit_birth_tail (E : Spatial) (a L : ℕ) :
    (PureBirth.law E.toPureBirth 1 a).real {m | a + L ≤ m} ≤
      Real.exp E.bounds.B₁ / (2 : ℝ) ^ L := by
  have hw : -E.bounds.B₁ < E.bounds.L := by linarith [E.bounds.B₁_pos, E.bounds.L_pos]
  have hi := PureBirth.rho_integrable E.toPureBirth 1 a ((-E.bounds.B₁ : ℝ) : ℂ)
  have hm := rho_markov E (PureBirth.law E.toPureBirth 1 a) (a + L) (-E.bounds.B₁) hw hi {m | a + L ≤ m}
    (fun _ hn => realRho_monotone E _ (by linarith [E.bounds.B₁_pos]) hn)
  have hev := PureBirth.proposition_3_1 E.toPureBirth 1 a ((-E.bounds.B₁ : ℝ) : ℂ)
  change (∫ m, rho E.rate m ((-E.bounds.B₁ : ℝ) : ℂ) ∂PureBirth.law E.toPureBirth 1 a) =
    rho E.rate a ((-E.bounds.B₁ : ℝ) : ℂ) * Complex.exp (-((1 : ℝ≥0) : ℂ) * ((-E.bounds.B₁ : ℝ) : ℂ)) at hev
  rw [hev, norm_div, norm_mul, Complex.norm_exp,
    norm_rho_ofReal E a _ hw, norm_rho_ofReal E (a + L) _ hw] at hm
  have hexp : (-((1 : ℝ≥0) : ℂ) * ((-E.bounds.B₁ : ℝ) : ℂ)).re = E.bounds.B₁ := by simp
  rw [hexp] at hm
  apply hm.trans
  have hp := realRho_pos E (a + L) (-E.bounds.B₁) hw
  apply (div_le_div_iff₀ hp (by positivity : (0 : ℝ) < 2 ^ L)).mpr
  have hh := mul_le_mul_of_nonneg_left (realRho_doubling E a L) (Real.exp_pos E.bounds.B₁).le
  nlinarith [hh]

/-- The usual unit-time transition law, expressed without conditional-expectation
notation. Together with endpoint marginals this is implied by the Markov law. -/
def HasUnitBirthTransitions {Ω : Type} [MeasurableSpace Ω] (E : Spatial) (μ : Measure Ω)
    (X : ℝ≥0 → Ω → ℕ) : Prop :=
  ∀ n : ℕ, μ.map (fun ω => (X (n : ℝ≥0) ω, X ((n + 1 : ℕ) : ℝ≥0) ω)) =
    Measure.sum (fun a : ℕ => μ {ω | X (n : ℝ≥0) ω = a} •
      (PureBirth.law E.toPureBirth 1 a).map (fun b : ℕ => (a, b)))

theorem unit_increment_bound {Ω : Type} [MeasurableSpace Ω] (E : Spatial)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℝ≥0 → Ω → ℕ)
    (hm : ∀ t, Measurable (X t)) (P : HasUnitBirthTransitions E μ X) (n L : ℕ) :
    μ.real {ω | X (n : ℝ≥0) ω + L ≤ X ((n + 1 : ℕ) : ℝ≥0) ω} ≤
      Real.exp E.bounds.B₁ / (2 : ℝ) ^ L := by
  let A : Set (ℕ × ℕ) := {ab | ab.1 + L ≤ ab.2}
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  have hpair : Measurable (fun ω => (X (n : ℝ≥0) ω, X ((n + 1 : ℕ) : ℝ≥0) ω)) :=
    (hm _).prodMk (hm _)
  have he := Measure.map_apply (μ := μ) hpair hA
  rw [P n, Measure.sum_apply _ hA] at he
  have he' : μ {ω | X (n : ℝ≥0) ω + L ≤ X ((n + 1 : ℕ) : ℝ≥0) ω} =
      ∑' a : ℕ, μ {ω | X (n : ℝ≥0) ω = a} *
        (PureBirth.law E.toPureBirth 1 a) {b | a + L ≤ b} := by
    change μ ((fun ω => (X (n : ℝ≥0) ω, X ((n + 1 : ℕ) : ℝ≥0) ω)) ⁻¹' A) = _
    rw [← he]
    apply tsum_congr
    intro a
    rw [smul_apply, smul_eq_mul, Measure.map_apply (by fun_prop) hA]
    rfl
  have hbd (a : ℕ) : (PureBirth.law E.toPureBirth 1 a) {b | a + L ≤ b} ≤
      ENNReal.ofReal (Real.exp E.bounds.B₁ / (2 : ℝ) ^ L) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (E.unit_birth_tail a L)
  have hsum : (∑' a : ℕ, μ {ω | X (n : ℝ≥0) ω = a}) = 1 := by
    have h := tsum_measure_preimage_singleton (μ := μ) (f := X (n : ℝ≥0)) (Set.countable_univ (α := ℕ))
      (fun y _ => (hm _) (measurableSet_singleton y))
    rw [← tsum_univ (f := fun a : ℕ => μ {ω | X (n : ℝ≥0) ω = a})]
    have heq (a : ℕ) : X (n : ℝ≥0) ⁻¹' {a} = {ω | X (n : ℝ≥0) ω = a} := by ext ω; rfl
    simpa only [heq, Set.preimage_univ, measure_univ] using h
  have hb : (∑' a : ℕ, μ {ω | X (n : ℝ≥0) ω = a} *
      (PureBirth.law E.toPureBirth 1 a) {b | a + L ≤ b}) ≤
      ∑' a : ℕ, μ {ω | X (n : ℝ≥0) ω = a} * ENNReal.ofReal (Real.exp E.bounds.B₁ / (2 : ℝ) ^ L) := by
    apply tsum_le_tsum
    intro a
    exact mul_le_mul le_rfl (hbd a) (by positivity) (by positivity)
  rw [ENNReal.tsum_mul_right, hsum, one_mul] at hb
  rw [measureReal_def, he']
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end CollisionTail
