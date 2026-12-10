module
public import Bernoulli.StationaryGlobalReality

/-! The paper's stationary equation is the meromorphic first derivative,
with poles excluded. Its least-zero selection agrees with the checked local
phase selection on the endpoint window, independently of log branch cuts. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Complex Metric Filter
open scoped Topology NNReal
namespace Stationary

theorem selectedZero_eq_of_local_zero_iff (f g : ℂ → ℂ) (u : ℂ) (r : ℝ)
    (hu : IsLeastZero f u) (hf : ∀ v, IsLeastZero f v → v = u) (hur : ‖u‖ < r)
    (he : ∀ w, ‖w‖ < r → (f w = 0 ↔ g w = 0)) : selectedZero g = u := by
  have hgu : g u = 0 := (he u hur).mp hu.1
  have hmin : IsLeastZero g u := by
    refine ⟨hgu, fun v hv => ?_⟩
    by_cases hnorm : ‖v‖ ≤ ‖u‖
    · exact hu.2 v ((he v (hnorm.trans_lt hur)).mpr hv)
    · exact (lt_of_not_ge hnorm).le
  apply selectedZero_eq g u hmin
  intro v hv
  have hnorm : ‖v‖ ≤ ‖u‖ := hv.2 u hgu
  have hfv : f v = 0 := (he v (hnorm.trans_lt hur)).mpr hv.1
  exact hf v ⟨hfv, fun w hw => hnorm.trans (hu.2 w hw)⟩

end Stationary
namespace LogPhase

/-- The value 1 at a pole excludes that point from the zero set. -/
noncomputable def stationaryEquation {ι : Type} [Fintype ι]
    (linear : ℝ) (pole weight : ι → ℝ) (w : ℂ) : ℂ := by
  classical
  exact if ∀ i, w ≠ (pole i : ℂ) then jet linear pole weight 0 w else 1

theorem stationaryEquation_zero_iff_small {ι : Type} [Fintype ι]
    (linear : ℝ) (pole weight : ι → ℝ) (R : ℝ) (hp : ∀ i, R ≤ |pole i|)
    (w : ℂ) (hw : ‖w‖ < R) :
    iteratedDeriv 1 (phase linear pole weight) w = 0 ↔ stationaryEquation linear pole weight w = 0 := by
  classical
  have hdom (i : ι) : w ≠ (pole i : ℂ) := by
    intro h
    have hh := hw.trans_le (hp i)
    rw [h, Complex.norm_real, Real.norm_eq_abs] at hh
    exact lt_irrefl _ hh
  rw [stationaryEquation, ite_eq_left hdom]
  rw [LogPhase.iteratedDeriv_phase linear pole weight R hp 0]
  simpa only [mem_ball_iff_norm, sub_zero] using hw

theorem stationaryEquation_selected_real {ι : Type} [Fintype ι]
    (linear : ℝ) (pole weight : ι → ℝ) :
    (Stationary.selectedZero (stationaryEquation linear pole weight)).im = 0 := by
  classical
  apply Stationary.selectedZero_real_of_conjugate
  intro u _ hu
  have hdom : ∀ i, u ≠ (pole i : ℂ) := by
    by_contra h
    simp only [stationaryEquation, ite_eq_right h, one_ne_zero] at hu
  have hstar (i : ι) : star u ≠ (pole i : ℂ) := by
    intro h
    have hh := congrArg star h
    simp only [star_star] at hh
    have hcast : star (pole i : ℂ) = (pole i : ℂ) := by simp
    rw [hcast] at hh
    exact hdom i hh
  rw [stationaryEquation, ite_eq_left hdom] at hu
  rw [stationaryEquation, ite_eq_left hstar, jet_conjugate, hu, star_zero]

end LogPhase
namespace CollisionTail

noncomputable def Spatial.paperStationaryPoint (E : Spatial) (t : ℝ≥0) (m : ℕ) : ℂ :=
  Stationary.selectedZero (LogPhase.stationaryEquation (-(t : ℝ))
    (fun k : Fin (m + 1) => E.rate k) (fun _ => -1))

noncomputable def Discrete.paperStationaryPoint (E : Discrete) (t m : ℕ) : ℂ :=
  Stationary.selectedZero (LogPhase.stationaryEquation 0
    (Sum.elim (fun k : Fin (m + 1) => E.rate k) (fun k : Fin t => E.temporalPole k))
    (Sum.elim (fun _ : Fin (m + 1) => -1) (fun k : Fin t => E.temporalWeight k)))

theorem Spatial.paperStationaryPoint_real (E : Spatial) (t : ℝ≥0) (m : ℕ) :
    (E.paperStationaryPoint t m).im = 0 := LogPhase.stationaryEquation_selected_real _ _ _

theorem Discrete.paperStationaryPoint_real (E : Discrete) (t m : ℕ) :
    (E.paperStationaryPoint t m).im = 0 := LogPhase.stationaryEquation_selected_real _ _ _

theorem Spatial.paperStationaryPoint_agrees (E : Spatial) (C : Cesaro E.rate) :
    ∀ᶠ t in atTop, ∀ m, (E.scales C).inWindow t m → E.paperStationaryPoint t m = E.stationaryPoint t m := by
  obtain ⟨r, _, hr, hrad, _, ht⟩ := E.proposition_2_4 C
  change r < E.bounds.Rtwo at hrad
  filter_upwards [ht] with t ht m hm
  obtain ⟨u, hu⟩ := ht m hm
  change _ = Stationary.selectedZero (iteratedDeriv 1 (E.phase t m))
  rw [hu.selected]
  apply Stationary.selectedZero_eq_of_local_zero_iff _ _ (u : ℂ) E.bounds.Rminus hu.least hu.unique
  · rw [Complex.norm_real, Real.norm_eq_abs]
    have hR : E.bounds.Rtwo < E.bounds.Rminus := half_lt_self E.bounds.Rminus_pos
    have hs : |u| ≤ r / 2 := hu.small
    linarith only [hs, hrad, hR, hr]
  · intro w hw
    exact LogPhase.stationaryEquation_zero_iff_small (-(t : ℝ))
      (fun k : Fin (m + 1) => E.rate k) (fun _ => -1) E.bounds.Rminus (fun k => E.pole_lower k) w hw

theorem Discrete.paperStationaryPoint_agrees (E : Discrete) (C : Cesaro E.rate) :
    ∀ᶠ t in atTop, ∀ m, (E.scales C).inWindow t m → E.paperStationaryPoint t m = E.stationaryPoint t m := by
  obtain ⟨r, _, hr, hrad, _, ht⟩ := E.proposition_2_4 C
  change r < E.bounds.Rtwo at hrad
  filter_upwards [ht] with t ht m hm
  obtain ⟨u, hu⟩ := ht m hm
  change _ = Stationary.selectedZero (iteratedDeriv 1 (E.phase t m))
  rw [hu.selected]
  apply Stationary.selectedZero_eq_of_local_zero_iff _ _ (u : ℂ) E.bounds.Rminus hu.least hu.unique
  · rw [Complex.norm_real, Real.norm_eq_abs]
    have hR : E.bounds.Rtwo < E.bounds.Rminus := half_lt_self E.bounds.Rminus_pos
    have hs : |u| ≤ r / 2 := hu.small
    linarith only [hs, hrad, hR, hr]
  · intro w hw
    apply LogPhase.stationaryEquation_zero_iff_small 0
      (Sum.elim (fun k : Fin (m + 1) => E.rate k) (fun k : Fin t => E.temporalPole k))
      (Sum.elim (fun _ : Fin (m + 1) => -1) (fun k : Fin t => E.temporalWeight k)) E.bounds.Rminus _ w hw
    intro i
    cases i with
    | inl k => exact E.toSpatial.pole_lower k
    | inr k => exact E.temporalPole_lower k

noncomputable def Spatial.paperStationaryVector (E : Spatial) (C : Cesaro E.rate) {N : ℕ}
    (t : ℝ≥0) (y : Fin N → ℕ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i => -(E.scales C).sigma t * (E.paperStationaryPoint t (y i)).re)

noncomputable def Discrete.paperStationaryVector (E : Discrete) (C : Cesaro E.rate) {N : ℕ}
    (t : ℕ) (y : Fin N → ℕ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i => -(E.scales C).sigma t * (E.paperStationaryPoint t (y i)).re)

theorem Spatial.paperStationaryVector_agrees (E : Spatial) (C : Cesaro E.rate) {N : ℕ} :
    ∀ᶠ t in atTop, ∀ y : Fin N → ℕ, (∀ i, (E.scales C).inWindow t (y i)) →
      E.paperStationaryVector C t y = stationaryVector (E.scales C) E.phase t y := by
  filter_upwards [E.paperStationaryPoint_agrees C] with t ht y hy
  ext i
  rw [stationaryVector_apply]
  change -(E.scales C).sigma t * (E.paperStationaryPoint t (y i)).re = _
  rw [ht (y i) (hy i)]
  rfl

theorem Discrete.paperStationaryVector_agrees (E : Discrete) (C : Cesaro E.rate) {N : ℕ} :
    ∀ᶠ t in atTop, ∀ y : Fin N → ℕ, (∀ i, (E.scales C).inWindow t (y i)) →
      E.paperStationaryVector C t y = stationaryVector (E.scales C) E.phase t y := by
  filter_upwards [E.paperStationaryPoint_agrees C] with t ht y hy
  ext i
  rw [stationaryVector_apply]
  change -(E.scales C).sigma t * (E.paperStationaryPoint t (y i)).re = _
  rw [ht (y i) (hy i)]
  rfl

theorem Spatial.paperStationaryVector_complex_eq (E : Spatial) (C : Cesaro E.rate)
    {N : ℕ} (t : ℝ≥0) (y : Fin N → ℕ) (i : Fin N) :
    (E.paperStationaryVector C t y i : ℂ) = -( (E.scales C).sigma t : ℂ) * E.paperStationaryPoint t (y i) := by
  change ((-(E.scales C).sigma t * (E.paperStationaryPoint t (y i)).re : ℝ) : ℂ) = _
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, E.paperStationaryPoint_real]

theorem Discrete.paperStationaryVector_complex_eq (E : Discrete) (C : Cesaro E.rate)
    {N : ℕ} (t : ℕ) (y : Fin N → ℕ) (i : Fin N) :
    (E.paperStationaryVector C t y i : ℂ) = -((E.scales C).sigma t : ℂ) * E.paperStationaryPoint t (y i) := by
  change ((-(E.scales C).sigma t * (E.paperStationaryPoint t (y i)).re : ℝ) : ℂ) = _
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, E.paperStationaryPoint_real]

end CollisionTail
