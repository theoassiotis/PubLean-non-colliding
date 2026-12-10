module
public import Bernoulli.CoefficientCurvatureEstimate

/-! Both parity cases of (109), with the deterministic Sigma and gamma of
Definition 1.12. All constants are independent of the endpoint and time. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter
open scoped Topology
namespace CollisionTail

noncomputable def coefficientEvenConstant (E : Spatial) (K Q θ A : ℝ) (k : ℕ) : ℝ :=
  (2 * (Saddle.localErrorConstant K Q (2 * k) / Real.sqrt (2 * Real.pi) +
    ((2 * k - 1).doubleFactorial : ℝ) *
      (Saddle.localErrorConstant K Q 0 / Real.sqrt (2 * Real.pi) +
        E.bounds.B₁ * Real.sqrt (2 * Real.pi) * Saddle.tailConstant E K θ 0))) *
    (2 : ℝ) ^ (((2 * k : ℕ) + 1 : ℝ) / 2) +
    ((2 * k - 1).doubleFactorial : ℝ) * Saddle.powerLipschitzConstant (-(k : ℝ)) * A + 1

noncomputable def coefficientOddConstant (K Q : ℝ) (n : ℕ) : ℝ :=
  2 * (Saddle.localErrorConstant K Q n / Real.sqrt (2 * Real.pi)) *
    (2 : ℝ) ^ (((n : ℝ) + 1) / 2) + 1

theorem DecouplingModel.coefficient_estimates {T : Type} [SemilatticeSup T] [Nonempty T]
    (M : DecouplingModel T) (R : CurvatureReplacementProperties M.scales M.phase) :
    (∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, ∀ m : ℕ, M.scales.inWindow t m →
      ‖M.eta t m (2 * k) - (-1 : ℂ) ^ k * ((2 * k - 1).doubleFactorial : ℂ) *
        (M.scales.sigma t ^ (-((2 * k : ℕ) : ℝ)) : ℝ)‖ ≤
          C * Real.sqrt (M.scales.gamma t) * M.scales.sigma t ^ (-((2 * k : ℕ) : ℝ))) ∧
    (∀ n : ℕ, Odd n → ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, ∀ m : ℕ, M.scales.inWindow t m →
      ‖M.eta t m n‖ ≤ C * M.scales.sigma t ^ (-((n : ℝ) + 1))) := by
  obtain ⟨K, Q, r, θ, hK, hQ, hr, hr₁, hθ, hπ, hφr, hg⟩ :=
    decoupling_geometry M.saddle_properties M.splice_properties M.mean_tendsto
  obtain ⟨_, _, _, _, _, hp⟩ := M.decoupling_estimate
  obtain ⟨A, hA, hreplace⟩ := R
  let Dn := fun n => Saddle.localErrorConstant K Q n / Real.sqrt (2 * Real.pi)
  let B := M.scales.spatial.bounds.B₁ * Real.sqrt (2 * Real.pi) * Saddle.tailConstant M.scales.spatial K θ 0
  have hDn (n : ℕ) : 0 ≤ Dn n := div_nonneg (Saddle.localErrorConstant_nonneg K Q n hK.le hQ.le) (Real.sqrt_nonneg _)
  have hB : 0 ≤ B := by
    dsimp [B, Saddle.tailConstant, Saddle.contourLength, Saddle.contourRadius]
    have hL := M.scales.spatial.bounds.L_pos
    have hB₁ := M.scales.spatial.bounds.B₁_pos
    have hR := M.scales.spatial.bounds.Rcircle_pos
    have hRtwo := M.scales.spatial.bounds.Rtwo_pos
    have hφ := Splice.phi_pos hR hθ hπ
    positivity
  have hlim : ∀ᶠ b : ℝ in atTop, b * Real.exp (-b ^ (1 / 3 : ℝ) / 4) ≤ 1 := by
    have hh := (Saddle.tendsto_power_exp 1 (1 / 3) (1 / 4) (by norm_num) (by norm_num)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hh] with b hb
    simpa only [Real.rpow_one, neg_mul, div_eq_mul_inv, one_mul, mul_neg, mul_comm] using hb.le
  have hexp := M.saddle_properties.uniform_curvature_eventually M.mean_tendsto hlim
  have hinputs : ∀ᶠ t in atTop, ∀ m : ℕ, M.scales.inWindow t m →
      ∃ C : SaddleCertificate M.scales M.phase t m K Q r,
        (0 < M.scales.sigma t) ∧ ((M.scales.sigma t)⁻¹ ≤ Real.sqrt (M.scales.gamma t)) ∧
        (|saddleCurvature (M.phase t m) - M.scales.sigma t ^ 2| ≤
          A * Real.sqrt (M.scales.gamma t) * M.scales.sigma t ^ 2) ∧
        (∀ n : ℕ, Odd n → ‖M.eta t m n‖ ≤ 2 * Dn n *
          saddleCurvature (M.phase t m) ^ (-((n : ℝ) + 1) / 2)) ∧
        (∀ k : ℕ, ‖M.eta t m (2 * k) - (-1 : ℂ) ^ k * ((2 * k - 1).doubleFactorial : ℂ) *
            (saddleCurvature (M.phase t m) ^ (-(k : ℝ)) : ℝ)‖ ≤
          2 * (Dn (2 * k) + ((2 * k - 1).doubleFactorial : ℝ) * (Dn 0 + B)) *
            saddleCurvature (M.phase t m) ^ (-((2 * k : ℕ) + 1 : ℝ) / 2)) := by
    filter_upwards [hg, hp, hexp, hreplace, M.scales.sigma_pos_eventually M.mean_tendsto,
      M.scales.sigma_inv_le_sqrt_gamma_eventually M.mean_tendsto] with t hg hp he hr hσ hγ m hmwin
    obtain ⟨C, D, hδ, hδφ, hδQ⟩ := hg m hmwin
    have hn := (hp m hmwin).2.1
    have hpn : ‖(M.probability t 0 m : ℂ)‖ = M.probability t 0 m := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (M.probability_nonneg t 0 m)]
    have hi := M.coefficient_curvature_estimates t m K Q r θ C D hK.le hQ.le hr₁ hθ hπ hφr hδ hδφ hδQ
      (by rwa [hpn]) (he m hmwin)
    exact ⟨C, hσ, hγ, hr m hmwin, hi.1, hi.2⟩
  constructor
  · intro k
    let q : ℝ := ((2 * k - 1).doubleFactorial : ℝ)
    let H := 2 * (Dn (2 * k) + q * (Dn 0 + B))
    let D := H * (2 : ℝ) ^ (((2 * k : ℕ) + 1 : ℝ) / 2)
    let J := q * Saddle.powerLipschitzConstant (-(k : ℝ)) * A
    have hH : 0 ≤ H := by have hd := hDn (2 * k); have hz := hDn 0; dsimp [H, q]; positivity
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hJ : 0 ≤ J := by dsimp [J, q, Saddle.powerLipschitzConstant]; positivity
    have hconstant : coefficientEvenConstant M.scales.spatial K Q θ A k = D + J + 1 := rfl
    refine ⟨coefficientEvenConstant M.scales.spatial K Q θ A k, by rw [hconstant]; positivity, ?_⟩
    rw [hconstant]
    filter_upwards [hinputs] with t ht m hmwin
    obtain ⟨C, hσ, hγ, hr, _, he⟩ := ht m hmwin
    let b := saddleCurvature (M.phase t m)
    let σ := M.scales.sigma t
    have hb : 0 < b := C.curvature_pos
    have hbpow := Saddle.curvature_power_le b σ (-((2 * k : ℕ) + 1 : ℝ) / 2) hσ C.curvature_lower (by have hn := Nat.cast_nonneg (α := ℝ) (2 * k); linarith)
    have he₁ : 2 * (-((2 * k : ℕ) + 1 : ℝ) / 2) = -((2 * k : ℕ) : ℝ) - 1 := by ring
    have he₂ : -(-((2 * k : ℕ) + 1 : ℝ) / 2) = ((2 * k : ℕ) + 1 : ℝ) / 2 := by ring
    rw [he₁, he₂] at hbpow
    have hlocal := (he k).trans (mul_le_mul_of_nonneg_left hbpow hH)
    have hσpow : σ ^ (-((2 * k : ℕ) : ℝ) - 1) = σ ^ (-((2 * k : ℕ) : ℝ)) * σ⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hσ, Real.rpow_neg_one]
    rw [hσpow] at hlocal
    have hloc : ‖M.eta t m (2 * k) - (-1 : ℂ) ^ k * ((2 * k - 1).doubleFactorial : ℂ) *
        (b ^ (-(k : ℝ)) : ℝ)‖ ≤ D * Real.sqrt (M.scales.gamma t) * σ ^ (-((2 * k : ℕ) : ℝ)) := by
      have hh := mul_le_mul_of_nonneg_left hγ (show 0 ≤ D * σ ^ (-((2 * k : ℕ) : ℝ)) by positivity)
      dsimp [D, H] at hh ⊢
      nlinarith only [hlocal, hh]
    have hratio : b / σ ^ 2 ∈ Icc (1 / 2 : ℝ) 2 := by
      constructor
      · exact (le_div_iff₀ (sq_pos_of_pos hσ)).mpr (by linarith only [C.curvature_lower])
      · exact (div_le_iff₀ (sq_pos_of_pos hσ)).mpr C.curvature_upper
    have hc := Saddle.curvature_power_error b σ (-(k : ℝ)) (A * Real.sqrt (M.scales.gamma t)) hσ
      (by have hk := Nat.cast_nonneg (α := ℝ) k; linarith) hratio hr
    have hek : 2 * (-(k : ℝ)) = -((2 * k : ℕ) : ℝ) := by push_cast; ring
    rw [hek] at hc
    have hcurv : ‖(-1 : ℂ) ^ k * ((2 * k - 1).doubleFactorial : ℂ) * (b ^ (-(k : ℝ)) : ℝ) -
        (-1 : ℂ) ^ k * ((2 * k - 1).doubleFactorial : ℂ) * (σ ^ (-((2 * k : ℕ) : ℝ)) : ℝ)‖ ≤
        J * Real.sqrt (M.scales.gamma t) * σ ^ (-((2 * k : ℕ) : ℝ)) := by
      rw [← mul_sub, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hh := mul_le_mul_of_nonneg_left hc (show 0 ≤ q by dsimp [q]; positivity)
      exact hh.trans_eq (by dsimp [q, J]; ring)
    have hh := norm_add_le
      (M.eta t m (2 * k) - (-1 : ℂ) ^ k * ((2 * k - 1).doubleFactorial : ℂ) * (b ^ (-(k : ℝ)) : ℝ))
      ((-1 : ℂ) ^ k * ((2 * k - 1).doubleFactorial : ℂ) * (b ^ (-(k : ℝ)) : ℝ) -
        (-1 : ℂ) ^ k * ((2 * k - 1).doubleFactorial : ℂ) * (σ ^ (-((2 * k : ℕ) : ℝ)) : ℝ))
    rw [sub_add_sub_cancel] at hh
    have hz : 0 ≤ Real.sqrt (M.scales.gamma t) * σ ^ (-((2 * k : ℕ) : ℝ)) := by positivity
    exact hh.trans (by nlinarith only [hloc, hcurv, hz])
  · intro n hn
    let D := 2 * Dn n * (2 : ℝ) ^ (((n : ℝ) + 1) / 2)
    have hD : 0 ≤ D := by have hd := hDn n; dsimp [D]; positivity
    have hconstant : coefficientOddConstant K Q n = D + 1 := rfl
    refine ⟨coefficientOddConstant K Q n, by rw [hconstant]; positivity, ?_⟩
    rw [hconstant]
    filter_upwards [hinputs] with t ht m hmwin
    obtain ⟨C, hσ, _, _, ho, _⟩ := ht m hmwin
    have hbpow := Saddle.curvature_power_le (saddleCurvature (M.phase t m)) (M.scales.sigma t)
      (-((n : ℝ) + 1) / 2) hσ C.curvature_lower (by have hn := Nat.cast_nonneg (α := ℝ) n; linarith)
    have he₁ : 2 * (-((n : ℝ) + 1) / 2) = -((n : ℝ) + 1) := by ring
    have he₂ : -(-((n : ℝ) + 1) / 2) = ((n : ℝ) + 1) / 2 := by ring
    rw [he₁, he₂] at hbpow
    have hh := (ho n hn).trans (mul_le_mul_of_nonneg_left hbpow (by have hd := hDn n; positivity))
    dsimp [D]
    nlinarith only [hh, Real.rpow_nonneg hσ.le (-((n : ℝ) + 1))]

end CollisionTail
