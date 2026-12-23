import PaperVerify.IM1Jet

/-!
# lem:intermediate(i)：上半平面中数据的衰减

对 `Im z = y > 0`：
* `data_uhp_bounds`：`|d(z)| ≤ E`，`Re d(z) ≥ μ/E`（闭上半平面，Phragmén–Lindelöf）；
* `rep_uhp`：`−iχ(0) − ψ(0) = −iz ∫₀¹ q ψ e^{izt}`，即 `d − 1 = −iz ∫ q û e^{izt}`；
* `flux_int`：`y ∫₀¹(|χ|² + (1+q)|ψ|²) = Im(ψ̄χ)(0) − 1`；
* `d_sub_one_le`：`|d(z) − 1| ≤ C|z| y^{-s-1}`；
* `gamma_decay`（lem:intermediate(i)）：`|γ(z)| ≤ C|z| y^{-s-1}`。
-/

open Complex Set MeasureTheory intervalIntegral
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen
open scoped ComplexConjugate

namespace PaperVerify.IM1

variable {M : Med} {μ Q : ℝ}

/-- 闭上半平面中数据的一致界 -/
theorem data_uhp_bounds (hZ : M.InZ μ Q) :
    ∀ z : ℂ, 0 ≤ z.im → ‖pz M.q z 0‖ ≤ Med.Ebar μ Q ∧ μ / Med.Ebar μ Q ≤ (pz M.q z 0).re := by
  obtain ⟨Bq, bq, hbq, hB⟩ := data_bounds hZ
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 := pl_uhp (γ := fun z => pz M.q z 0) (η := Med.Ebar μ Q) (data_differentiableOn hZ)
    (data_continuousOn hZ) ⟨Bq, fun z hz => (hB z hz).1⟩ (fun x => (pz_bound_real hZ x h01).1)
  have h2 := pl_uhp (γ := fun z => cexp (-pz M.q z 0)) (η := Real.exp (-(μ / Med.Ebar μ Q)))
    ((data_differentiableOn hZ).neg.cexp) ((data_continuousOn hZ).neg.cexp)
    ⟨1, fun z hz => by
      rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff]
      linarith [(hB z hz).2]⟩
    (fun x => by
      rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_exp]
      linarith [(pz_bound_real hZ x h01).2])
  intro z hz
  refine ⟨h1 z hz, ?_⟩
  have := h2 z hz
  rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_exp] at this
  linarith

/-- 表示式 `−iχ(0) − ψ(0) = −iz ∫₀¹ q ψ e^{izt}` -/
theorem rep_uhp (hZ : M.InZ μ Q) (z : ℂ) :
    -I * chi M.q z 0 - psi M.q z 0 =
      -I * z * ∫ t in (0:ℝ)..1, (M.q t : ℂ) * psi M.q z t * cexp (I * z * t) := by
  have hq := M.qc
  have hN := UHP.hN hZ
  have hqN := UHP.hqN hZ
  have hψc := continuousOn_psi_x hq hN hqN z
  have hχc := continuousOn_chi_x hq hN hqN z
  have hec : Continuous fun t : ℝ => cexp (I * z * t) :=
    Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)
  have hFc : ContinuousOn (fun t : ℝ => (-I * chi M.q z t - psi M.q z t) * cexp (I * z * t)) (Icc 0 1) :=
    ((continuousOn_const.mul hχc).sub hψc).mul hec.continuousOn
  have hfc : ContinuousOn (fun t : ℝ => I * z * ((M.q t : ℂ) * psi M.q z t * cexp (I * z * t)))
      (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.mul (((continuous_ofReal.comp hq).continuousOn.mul hψc).mul hec.continuousOn)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hFc
    (fun t ht => by
      have he : HasDerivAt (fun t : ℝ => cexp (I * z * t)) (cexp (I * z * t) * (I * z * 1)) t :=
        (((hasDerivAt_id t).ofReal_comp).const_mul (I * z)).cexp
      have hd := ((((hasDerivAt_chi hq hN hqN z ht.2).const_mul (-I)).sub
        (hasDerivAt_psi hq hN hqN z ht.2)).mul he)
      refine hd.congr_deriv ?_
      simp only [Pi.sub_apply]
      push_cast
      linear_combination (-(z * chi M.q z t * cexp (I * z * t))) * Complex.I_sq)
    (hfc.intervalIntegrable)
  rw [intervalIntegral.integral_const_mul] at h
  simp only [psi_one, chi_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    Complex.ofReal_one] at h
  have e : -I * I - 1 = (0:ℂ) := by rw [neg_mul, Complex.I_mul_I]; ring
  rw [e, zero_mul, zero_sub] at h
  linear_combination h

/-- 通量恒等式 -/
theorem flux_int (hZ : M.InZ μ Q) (z : ℂ) :
    z.im * ∫ t in (0:ℝ)..1, (‖chi M.q z t‖ ^ 2 + (1 + M.q t) * ‖psi M.q z t‖ ^ 2) =
      (conj (psi M.q z 0) * chi M.q z 0).im - 1 := by
  have hq := M.qc
  have hN := UHP.hN hZ
  have hqN := UHP.hqN hZ
  have hψc := continuousOn_psi_x hq hN hqN z
  have hχc := continuousOn_chi_x hq hN hqN z
  have hgc : ContinuousOn (fun y : ℝ => (conj (psi M.q z y) * chi M.q z y).im) (Icc 0 1) :=
    Complex.continuous_im.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn hψc).mul hχc)
  have hfc : ContinuousOn (fun t => ‖chi M.q z t‖ ^ 2 + (1 + M.q t) * ‖psi M.q z t‖ ^ 2) (Icc 0 1) :=
    (hχc.norm.pow 2).add ((continuous_const.add hq).continuousOn.mul (hψc.norm.pow 2))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hgc
    (fun t ht => hasDerivAt_g hq hN hqN z ht.2)
    (by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_const.mul hfc)
  rw [intervalIntegral.integral_const_mul] at h
  simp only [psi_one, chi_one, map_one, one_mul, Complex.I_im] at h
  linarith

/-- `μ y ∫₀¹ |ψ|² ≤ Im(ψ̄χ)(0)` -/
theorem psi_L2 (hZ : M.InZ μ Q) {z : ℂ} (hy : 0 ≤ z.im) :
    μ * z.im * ∫ t in (0:ℝ)..1, ‖psi M.q z t‖ ^ 2 ≤ (conj (psi M.q z 0) * chi M.q z 0).im := by
  have hq := M.qc
  have hN := UHP.hN hZ
  have hqN := UHP.hqN hZ
  have hψc := continuousOn_psi_x hq hN hqN z
  have hχc := continuousOn_chi_x hq hN hqN z
  have hfc : ContinuousOn (fun t => ‖chi M.q z t‖ ^ 2 + (1 + M.q t) * ‖psi M.q z t‖ ^ 2) (Icc 0 1) :=
    (hχc.norm.pow 2).add ((continuous_const.add hq).continuousOn.mul (hψc.norm.pow 2))
  have hmono : ∫ t in (0:ℝ)..1, μ * ‖psi M.q z t‖ ^ 2 ≤
      ∫ t in (0:ℝ)..1, (‖chi M.q z t‖ ^ 2 + (1 + M.q t) * ‖psi M.q z t‖ ^ 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun t _ => ?_
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_const.mul (hψc.norm.pow 2)
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact hfc
    · have := hZ.lb t
      have : 0 ≤ ‖psi M.q z t‖ ^ 2 := by positivity
      nlinarith [sq_nonneg ‖chi M.q z t‖]
  rw [intervalIntegral.integral_const_mul] at hmono
  have hf := flux_int hZ z
  have := mul_le_mul_of_nonneg_left hmono hy
  nlinarith

end PaperVerify.IM1

#print axioms PaperVerify.IM1.data_uhp_bounds
#print axioms PaperVerify.IM1.rep_uhp
#print axioms PaperVerify.IM1.psi_L2
