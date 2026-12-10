module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

/-! The minimum-modulus rule in Definition 1.18, defined independently of any
existence or uniqueness theorem. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

namespace Stationary

def IsLeastZero (f : ℂ → ℂ) (u : ℂ) : Prop :=
  f u = 0 ∧ ∀ v : ℂ, f v = 0 → ‖u‖ ≤ ‖v‖

/-- The paper's unique argmin, with value zero when the argmin is not unique. -/
noncomputable def selectedZero (f : ℂ → ℂ) : ℂ :=
  if h : ∃! u : ℂ, IsLeastZero f u then Classical.choose h.exists else 0

/-- The normalized quantity U of Definition 1.18. -/
noncomputable def normalized (σ : ℝ) (f : ℂ → ℂ) : ℂ := -(σ : ℂ) * selectedZero f

theorem selectedZero_eq (f : ℂ → ℂ) (u : ℂ) (hu : IsLeastZero f u)
    (hunique : ∀ v : ℂ, IsLeastZero f v → v = u) : selectedZero f = u := by
  have hex : ∃! v : ℂ, IsLeastZero f v := ⟨u, hu, hunique⟩
  unfold selectedZero
  rw [dite_eq_left hex]
  exact hunique _ (Classical.choose_spec hex.exists)

theorem normalized_eq (σ : ℝ) (f : ℂ → ℂ) (u : ℂ) (hu : IsLeastZero f u)
    (hunique : ∀ v : ℂ, IsLeastZero f v → v = u) : normalized σ f = -(σ : ℂ) * u := by
  rw [normalized, selectedZero_eq f u hu hunique]

theorem normalized_eq_zero_of_not_unique (σ : ℝ) (f : ℂ → ℂ)
    (h : ¬∃! u : ℂ, IsLeastZero f u) : normalized σ f = 0 := by
  simp only [normalized, selectedZero, dite_eq_right h, mul_zero]

/-- A locally unique zero in a disk is automatically the unique global
minimum-modulus zero, regardless of the behavior beyond that disk. -/
theorem least_of_unique_disk (f : ℂ → ℂ) (r : ℝ) (u : ℂ)
    (hu : ‖u‖ ≤ r) (hzero : f u = 0)
    (hunique : ∀ v : ℂ, ‖v‖ ≤ r → f v = 0 → v = u) :
    IsLeastZero f u ∧ ∀ v : ℂ, IsLeastZero f v → v = u := by
  have hmin : IsLeastZero f u := by
    refine ⟨hzero, fun v hv => ?_⟩
    by_cases hdisk : ‖v‖ ≤ r
    · rw [hunique v hdisk hv]
    · exact hu.trans (le_of_lt (lt_of_not_ge hdisk))
  refine ⟨hmin, fun v hv => ?_⟩
  exact hunique v ((hv.2 u hzero).trans hu) hv.1

end Stationary
