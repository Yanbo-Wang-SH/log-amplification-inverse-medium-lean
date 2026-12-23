import PaperVerify.ChenRefl

/-!
# Lemma 3.9: analyticity of the data in the upper half plane

`d(k) = p₊(0,k) = χ(0,k)/(iψ(0,k))` is holomorphic in `Im k > 0`, continuous on `Im k ≥ 0`, and
there are `B_q, b_q > 0` with `|d| ≤ B_q`, `Re d ≥ b_q` on `Im k ≥ 0` (high frequencies by
`UHP.pz_large`, the compact remainder by continuity).
-/

open Complex Set Filter Topology Metric
open PaperVerify.RLM

namespace PaperVerify.Chen

lemma zero_mem01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩

variable {M : Med} {μ Q : ℝ} (hZ : M.InZ μ Q)
include hZ

theorem data_differentiableOn : DifferentiableOn ℂ (fun k => pz M.q k 0) {z | 0 < z.im} := by
  have hψ := differentiable_psi M.qc (UHP.hN hZ) (UHP.hqN hZ) zero_mem01
  have hχ := differentiable_chi M.qc (UHP.hN hZ) (UHP.hqN hZ) zero_mem01
  exact hχ.differentiableOn.div (hψ.differentiableOn.const_mul I) fun z hz =>
    mul_ne_zero I_ne_zero (psi_ne_zero M.qc (UHP.hN hZ) (UHP.hqN hZ) (UHP.hpos hZ) (le_of_lt hz) zero_mem01)

theorem data_continuousOn : ContinuousOn (fun k => pz M.q k 0) {z | 0 ≤ z.im} := by
  have hψ := differentiable_psi M.qc (UHP.hN hZ) (UHP.hqN hZ) zero_mem01
  have hχ := differentiable_chi M.qc (UHP.hN hZ) (UHP.hqN hZ) zero_mem01
  exact hχ.continuous.continuousOn.div (hψ.continuous.continuousOn.const_mul I) fun z hz =>
    mul_ne_zero I_ne_zero (psi_ne_zero M.qc (UHP.hN hZ) (UHP.hqN hZ) (UHP.hpos hZ) hz zero_mem01)

/-- **Lemma 3.9** -/
theorem data_bounds : ∃ Bq bq : ℝ, 0 < bq ∧ ∀ z : ℂ, 0 ≤ z.im →
    ‖pz M.q z 0‖ ≤ Bq ∧ bq ≤ (pz M.q z 0).re := by
  set S := {z : ℂ | 0 ≤ z.im} ∩ closedBall 0 (UHP.K0c μ Q)
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_left
    (isClosed_le continuous_const Complex.continuous_im)
  have hc := (data_continuousOn hZ).mono (inter_subset_left : S ⊆ _)
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hc
  have hK0 : 0 ≤ UHP.K0c μ Q := le_trans zero_le_one (le_max_left _ _)
  have h0S : (0:ℂ) ∈ S := ⟨by simp, by simp [hK0]⟩
  obtain ⟨z0, hz0, hmin⟩ := hS.exists_isMinOn ⟨0, h0S⟩ (Complex.continuous_re.comp_continuousOn hc)
  have hre0 : 0 < (pz M.q z0 0).re := UHP.pz_re_pos hZ hz0.1 zero_mem01
  refine ⟨max C (3 * Med.Nbar Q), min (pz M.q z0 0).re (Real.sqrt μ / 3),
    lt_min hre0 (by have := Real.sqrt_pos.2 hZ.hμ; positivity), fun z hz => ?_⟩
  rcases le_or_gt (UHP.K0c μ Q) ‖z‖ with hK | hK
  · obtain ⟨h1, h2⟩ := UHP.pz_large hZ hz hK zero_mem01
    exact ⟨h1.trans (le_max_right _ _), (min_le_right _ _).trans h2⟩
  · have hzS : z ∈ S := ⟨hz, by simpa using hK.le⟩
    exact ⟨(hC z hzS).trans (le_max_left _ _), (min_le_left _ _).trans (hmin hzS)⟩

end PaperVerify.Chen
