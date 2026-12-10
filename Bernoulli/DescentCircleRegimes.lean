module

public import Bernoulli.CircleDescent

/-! Proposition 2.7 with the exact radius, shift bound, and pole domains. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Complex Metric Set
open scoped NNReal

namespace CollisionTail

noncomputable def Bounds.Rcircle (b : Bounds) : ℝ := (b.B₁ + b.B₂) / 2
noncomputable def Bounds.shiftRadius (b : Bounds) : ℝ :=
  min (min (b.L / 2) (b.U⁻¹ / 2)) ((b.B₂ - b.B₁) / 4)

theorem Bounds.Rcircle_pos (b : Bounds) : 0 < b.Rcircle :=
  div_pos (add_pos b.B₁_pos b.B₂_pos) (by norm_num)

theorem Bounds.shiftRadius_pos (b : Bounds) : 0 < b.shiftRadius :=
  lt_min (lt_min (half_pos b.L_pos) (half_pos (inv_pos.mpr b.U_pos)))
    (div_pos (sub_pos.mpr b.B₁_lt_B₂) (by norm_num))

theorem Bounds.shift_bounds (b : Bounds) (u : ℝ) (hu : |u| < b.shiftRadius) :
    u < b.L ∧ -b.U⁻¹ < u ∧ b.B₁ < u + b.Rcircle ∧ u + b.Rcircle < b.B₂ := by
  have hL : |u| < b.L / 2 := hu.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hU : |u| < b.U⁻¹ / 2 := hu.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hgap : |u| < (b.B₂ - b.B₁) / 4 := hu.trans_le (min_le_right _ _)
  have hLabs := abs_lt.mp hL
  have hUabs := abs_lt.mp hU
  have hgabs := abs_lt.mp hgap
  have hUpos := inv_pos.mpr b.U_pos
  have hLpos := b.L_pos
  have hB := b.B₁_lt_B₂
  dsimp [Rcircle]
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- The source's spatial pole domain, with all spatial rates removed. -/
def Spatial.descentDomain (E : Spatial) : Set ℂ := {w | ∀ k, w ≠ (E.rate k : ℂ)}

/-- The source's active temporal poles, over all absolute times, as well as all
spatial poles. temporalPole selects alpha^-1 or -beta^-1 according to tau. -/
def Discrete.descentDomain (E : Discrete) : Set ℂ :=
  {w | (∀ k, w ≠ (E.rate k : ℂ)) ∧ ∀ k, w ≠ (E.temporalPole k : ℂ)}

theorem Spatial.descentDomain_eq_compl_range (E : Spatial) :
    E.descentDomain = (Set.range (fun k => (E.rate k : ℂ)))ᶜ := by
  ext w
  simp [descentDomain, eq_comm]

theorem Discrete.descentDomain_eq_compl_range (E : Discrete) :
    E.descentDomain = (Set.range (fun k => (E.rate k : ℂ)) ∪
      Set.range (fun k => (E.temporalPole k : ℂ)))ᶜ := by
  ext w
  simp [descentDomain, eq_comm]

theorem Spatial.descentDomain_base (E : Spatial) (u : ℝ) (hu : |u| < E.bounds.shiftRadius) :
    (u : ℂ) ∈ E.descentDomain := by
  intro k heq
  have h := congrArg Complex.re heq
  simp only [Complex.ofReal_re] at h
  have hl := (E.bounds.shift_bounds u hu).1
  linarith [E.rate_lower k]

theorem Discrete.descentDomain_base (E : Discrete) (u : ℝ) (hu : |u| < E.bounds.shiftRadius) :
    (u : ℂ) ∈ E.descentDomain := by
  refine ⟨E.toSpatial.descentDomain_base u hu, ?_⟩
  intro k heq
  have heqR := congrArg Complex.re heq
  simp only [Complex.ofReal_re] at heqR
  have hbounds := E.bounds.shift_bounds u hu
  cases h : E.geometric k
  · simp only [temporalPole, h, Bool.false_eq_true, ite_false] at heqR
    have hp := E.alpha_inv_lower k
    have hL := E.bounds.L_lt_B₁
    have hB := E.bounds.B₁_lt_B₂
    linarith [hbounds.1]
  · simp only [temporalPole, h, ite_true] at heqR
    have hi := (inv_lt_inv₀ E.bounds.U_pos (E.beta_pos k)).mpr (E.beta_upper k)
    linarith [hbounds.2.1]

theorem Discrete.temporalPole_ne_zero (E : Discrete) (k : ℕ) : E.temporalPole k ≠ 0 := by
  cases h : E.geometric k <;>
    simp only [temporalPole, h, Bool.false_eq_true, ite_false, ite_true]
  · exact inv_ne_zero (E.alpha_pos k).ne'
  · exact neg_ne_zero.mpr (inv_ne_zero (E.beta_pos k).ne')

/-- The sign determining the monotonicity of the real phase on the circle. -/
theorem Spatial.circle_coefficient_neg (E : Spatial) (u : ℝ) (hu : |u| < E.bounds.shiftRadius) (k : ℕ) :
    (-1 : ℝ) * (u + E.bounds.Rcircle - E.rate k) < 0 := by
  have h := (E.bounds.shift_bounds u hu).2.2.1
  linarith [E.rate_upper k]

theorem Discrete.temporal_circle_coefficient_neg (E : Discrete) (u : ℝ)
    (hu : |u| < E.bounds.shiftRadius) (k : ℕ) :
    E.temporalWeight k * (u + E.bounds.Rcircle - E.temporalPole k) < 0 := by
  have h := (E.bounds.shift_bounds u hu).2.2
  cases hτ : E.geometric k
  · simp only [temporalPole, temporalWeight, hτ, Bool.false_eq_true, ite_false, one_mul]
    linarith [E.alpha_inv_lower k]
  · simp only [temporalPole, temporalWeight, hτ, ite_true, neg_one_mul, sub_neg_eq_add]
    have hp := inv_pos.mpr (E.beta_pos k)
    have hB := E.bounds.B₁_pos
    linarith [h.1]

/-- The full geometric and descent assertions of Proposition 2.7. -/
structure CircleDescentProperties (F : ℂ → ℂ) (Ω : Set ℂ) (u R : ℝ) : Prop where
  radius_pos : 0 < R
  descent : Descent.IsCurve (Ico (-Real.pi) Real.pi) Ω F (Descent.circle u R) 0
  image : Descent.circle u R '' Ico (-Real.pi) Real.pi = sphere ((u + R : ℝ) : ℂ) R
  base : Descent.circle u R 0 = (u : ℂ)
  opposite : Descent.circle u R (-Real.pi) = ((u + 2 * R : ℝ) : ℂ)

/-- Proposition 2.7, continuous time, for every endpoint and every allowed shift. -/
theorem Spatial.proposition_2_7 (E : Spatial) (t : ℝ≥0) (m : ℕ) (u : ℝ)
    (hu : |u| < E.bounds.shiftRadius) :
    CircleDescentProperties (E.phase t m) E.descentDomain u E.bounds.Rcircle := by
  refine ⟨E.bounds.Rcircle_pos, ?_, Descent.circle_image u _ E.bounds.Rcircle_pos,
    Descent.circle_zero u _, Descent.circle_neg_pi u _⟩
  apply Descent.circle_isCurve (-(t : ℝ)) (fun k : Fin (m + 1) => E.rate k) (fun _ => -1)
    u E.bounds.Rcircle E.descentDomain E.bounds.Rcircle_pos (neg_nonpos.mpr t.property)
    (fun k => (E.rate_pos k).ne') (fun k => E.circle_coefficient_neg u hu k)
    (E.descentDomain_base u hu)
  intro θ _ hΩ k
  exact hΩ k

/-- Proposition 2.7, arbitrary mixed discrete schedules. The domain removes the
active poles at every absolute time, not only those occurring before t. -/
theorem Discrete.proposition_2_7 (E : Discrete) (t m : ℕ) (u : ℝ)
    (hu : |u| < E.bounds.shiftRadius) :
    CircleDescentProperties (E.phase t m) E.descentDomain u E.bounds.Rcircle := by
  refine ⟨E.bounds.Rcircle_pos, ?_, Descent.circle_image u _ E.bounds.Rcircle_pos,
    Descent.circle_zero u _, Descent.circle_neg_pi u _⟩
  apply Descent.circle_isCurve 0
    (Sum.elim (fun k : Fin (m + 1) => E.rate k) (fun k : Fin t => E.temporalPole k))
    (Sum.elim (fun _ : Fin (m + 1) => -1) (fun k : Fin t => E.temporalWeight k))
    u E.bounds.Rcircle E.descentDomain E.bounds.Rcircle_pos (by norm_num)
  · intro i
    cases i with
    | inl k => exact (E.toSpatial.rate_pos k).ne'
    | inr k => exact E.temporalPole_ne_zero k
  · intro i
    cases i with
    | inl k => exact E.toSpatial.circle_coefficient_neg u hu k
    | inr k => exact E.temporal_circle_coefficient_neg u hu k
  · exact E.descentDomain_base u hu
  · intro θ _ hΩ i
    cases i with
    | inl k => exact hΩ.1 k
    | inr k => exact hΩ.2 k

end CollisionTail
