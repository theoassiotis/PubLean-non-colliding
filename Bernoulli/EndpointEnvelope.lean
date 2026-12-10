module
public import Bernoulli.EndpointReduction
public import Bernoulli.GlobalPhaseWeight
public import Mathlib.Order.WithBot

/-! A logarithmic height with the natural value minus infinity at zeros of the
branch-free phase weight. On the logarithmic domain it equals Re(F). -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Complex Metric Set Filter
open scoped Topology
namespace EndpointReduction

noncomputable def logModulus (W : ℂ → ℂ) (z : ℂ) : WithBot ℝ :=
  if W z = 0 then ⊥ else (Real.log ‖W z‖ : WithBot ℝ)

theorem logModulus_zero (W : ℂ → ℂ) (z : ℂ) (hz : W z = 0) : logModulus W z = ⊥ := by
  simp only [logModulus, ite_eq_left hz]

theorem logModulus_eq_phase (F W : ℂ → ℂ) (z : ℂ) (hz : Complex.exp (F z) = W z) :
    logModulus W z = ((F z).re : WithBot ℝ) := by
  have hn : W z ≠ 0 := by rw [← hz]; exact Complex.exp_ne_zero _
  rw [logModulus, ite_eq_right hn, ← hz, Complex.norm_exp, Real.log_exp]

theorem logModulus_le (W : ℂ → ℂ) (z : ℂ) (M : ℝ) (hz : ‖W z‖ ≤ Real.exp M) :
    logModulus W z ≤ (M : WithBot ℝ) := by
  by_cases hn : W z = 0
  · rw [logModulus_zero W z hn]
    exact bot_le
  · simp only [logModulus, ite_eq_right hn, WithBot.coe_le_coe]
    exact Real.exp_le_exp.mp (by rwa [Real.exp_log (norm_pos_iff.mpr hn)])

structure Certificate (Ω : Set ℂ) (F W : ℂ → ℂ) (Φ : ℝ → ℂ) (U v : ℝ) : Prop where
  modulus_max : IsGreatest ((fun z => ‖W z‖) '' longTrace Φ U v)
    (Real.exp (endpointMax F Φ v))
  extended_max : IsGreatest (logModulus W '' longTrace Φ U v)
    (endpointMax F Φ v : WithBot ℝ)
  phase_max : IsGreatest ((fun z => (F z).re) '' (longTrace Φ U v ∩ Ω))
    (endpointMax F Φ v)

/-- Equation (107) on its actual logarithmic domain, together with the attained
closed-contour modulus and extended-log maxima. -/
theorem certificate {U v : ℝ} {Ω : Set ℂ} {F W : ℂ → ℂ} {Φ : ℝ → ℂ}
    (D : Descent.IsCurve (Ico (-U) U) Ω F Φ 0)
    (hsegment : Ioo (-U) U ⊆ Descent.segment (Ico (-U) U) Ω Φ 0)
    (hΩ : ∀ x ∈ Ioo (-U) U, Φ x ∈ Ω)
    (hv : 0 < v) (hvU : v < U)
    (hc : ContinuousOn (fun x => ‖W (Φ x)‖) (Icc (-U) U))
    (heq : ∀ z ∈ Ω, Complex.exp (F z) = W z) : Certificate Ω F W Φ U v := by
  have hneg : -v ∈ Ioo (-U) U := ⟨by linarith, by linarith⟩
  have hpos : v ∈ Ioo (-U) U := ⟨by linarith, hvU⟩
  have hnΩ := hΩ (-v) hneg
  have hpΩ := hΩ v hpos
  have hnorm (x : ℝ) (hx : x ∈ Ioo (-U) U) : ‖W (Φ x)‖ = Real.exp (Descent.height F Φ x) := by
    rw [← heq (Φ x) (hΩ x hx), Complex.norm_exp]
    rfl
  have hb := envelope_bound D hsegment hv hvU _ hc hnorm
  have hbTrace (z : ℂ) (hz : z ∈ longTrace Φ U v) : ‖W z‖ ≤ Real.exp (endpointMax F Φ v) := by
    obtain ⟨x, hx, rfl⟩ := hz
    exact hb x hx
  have hmaxNorm : max ‖W (Φ (-v))‖ ‖W (Φ v)‖ = Real.exp (endpointMax F Φ v) := by
    rw [hnorm (-v) hneg, hnorm v hpos]
    rcases le_total (Descent.height F Φ (-v)) (Descent.height F Φ v) with hh | hh
    · rw [endpointMax, max_eq_right hh, max_eq_right (Real.exp_le_exp.mpr hh)]
    · rw [endpointMax, max_eq_left hh, max_eq_left (Real.exp_le_exp.mpr hh)]
  have hmaxLog : max (logModulus W (Φ (-v))) (logModulus W (Φ v)) =
      (endpointMax F Φ v : WithBot ℝ) := by
    rw [logModulus_eq_phase F W _ (heq _ hnΩ), logModulus_eq_phase F W _ (heq _ hpΩ)]
    exact (WithBot.coe_max _ _).symm
  have hphase (z : ℂ) (hz : z ∈ longTrace Φ U v) (hzΩ : z ∈ Ω) :
      (F z).re ≤ endpointMax F Φ v := by
    have hh := hbTrace z hz
    rw [← heq z hzΩ, Complex.norm_exp] at hh
    exact Real.exp_le_exp.mp hh
  refine ⟨?_, ?_, ?_⟩
  · rw [← hmaxNorm]
    exact greatest_of_bound Φ (fun z => ‖W z‖) U v hv.le hvU.le (by simpa only [hmaxNorm] using hbTrace)
  · rw [← hmaxLog]
    apply greatest_of_bound Φ (logModulus W) U v hv.le hvU.le
    intro z hz
    rw [hmaxLog]
    exact logModulus_le W z _ (hbTrace z hz)
  · have hnLong : Φ (-v) ∈ longTrace Φ U v :=
      ⟨-v, by simp only [longParams, mem_ofPred, abs_neg, abs_of_pos hv]; exact ⟨le_rfl, hvU.le⟩, rfl⟩
    have hpLong : Φ v ∈ longTrace Φ U v :=
      ⟨v, by simp only [longParams, mem_ofPred, abs_of_pos hv]; exact ⟨le_rfl, hvU.le⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rcases le_total (Descent.height F Φ (-v)) (Descent.height F Φ v) with hh | hh
      · rw [endpointMax, max_eq_right hh]
        exact ⟨Φ v, ⟨hpLong, hpΩ⟩, rfl⟩
      · rw [endpointMax, max_eq_left hh]
        exact ⟨Φ (-v), ⟨hnLong, hnΩ⟩, rfl⟩
    · rintro _ ⟨z, ⟨hz, hzΩ⟩, rfl⟩
      exact hphase z hz hzΩ

/-- If the full complementary trace is in the logarithmic domain, (107) is an
ordinary real-valued attained maximum on that complete trace. -/
theorem Certificate.real_max {U v : ℝ} {Ω : Set ℂ} {F W : ℂ → ℂ} {Φ : ℝ → ℂ}
    (C : Certificate Ω F W Φ U v) (hΩ : longTrace Φ U v ⊆ Ω) :
    IsGreatest ((fun z => (F z).re) '' longTrace Φ U v) (endpointMax F Φ v) := by
  have hh : longTrace Φ U v ∩ Ω = longTrace Φ U v := inter_eq_left.mpr hΩ
  simpa only [hh] using C.phase_max

end EndpointReduction
