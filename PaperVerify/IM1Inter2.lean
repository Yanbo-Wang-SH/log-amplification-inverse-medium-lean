import PaperVerify.IM1Inter1

/-!
# lem:intermediate(i)：`|d(z) − 1| ≤ C|z| y^{-s-1}` 与 `|γ(z)| ≤ C|z| y^{-s-1}`
-/

open Complex Set MeasureTheory intervalIntegral
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen
open scoped ComplexConjugate Nat

namespace PaperVerify.IM1

lemma amgm (a b c : ℝ) (hc : 0 < c) : a * b ≤ a ^ 2 / (2 * c) + c / 2 * b ^ 2 := by
  have e : a ^ 2 / (2 * c) + c / 2 * b ^ 2 - a * b = (a - c * b) ^ 2 / (2 * c) := by
    field_simp
    ring
  have : 0 ≤ (a - c * b) ^ 2 / (2 * c) := by positivity
  linarith

lemma norm_cexp_Izt (z : ℂ) (t : ℝ) : ‖cexp (I * z * t)‖ = Real.exp (-(z.im * t)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

lemma tpow_exp_le {y t : ℝ} (hy : 0 < y) (ht : 0 ≤ t) (n : ℕ) :
    t ^ n * Real.exp (-(y * t)) ≤ n ! / y ^ n := by
  have h := Real.pow_div_factorial_le_exp _ (mul_nonneg hy.le ht) n
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  have hE := Real.exp_pos (y * t)
  rw [le_div_iff₀ (by positivity), Real.exp_neg]
  calc t ^ n * (Real.exp (y * t))⁻¹ * y ^ n = (y ^ n * t ^ n) / Real.exp (y * t) := by
        rw [div_eq_mul_inv]; ring
    _ ≤ n ! := by rw [div_le_iff₀ hE]; linarith

lemma int_exp_le {y : ℝ} (hy : 0 < y) : ∫ t in (0:ℝ)..1, Real.exp (-(y * t)) ≤ 1 / y := by
  have hd : ∀ t ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun t => -Real.exp (-(y * t)) / y) (Real.exp (-(y * t))) t := by
    intro t _
    have h := ((((hasDerivAt_id t).const_mul y).neg.exp).neg.div_const y)
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply, id]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).intervalIntegrable _ _)]
  have : 0 ≤ Real.exp (-(y * 1)) / y := by positivity
  simp only [mul_zero, neg_zero, Real.exp_zero, neg_div]
  linarith

variable {M Mt : Med} {μ Q : ℝ}

/-- 衰减常数 -/
noncomputable def Cz (μ Q R : ℝ) (s : ℕ) : ℝ := Med.Ebar μ Q / (2 * μ) + R ^ 2 * (2 * s) ! / 2

/-- **`|d(z) − 1| ≤ C|z| y^{-s-1}`** -/
theorem d_sub_one_le (hZ : M.InZ μ Q) {s : ℕ} {R : ℝ} (hqs : ContDiff ℝ s M.q)
    (hR : ∀ x, |iteratedDeriv s M.q x| ≤ R) {z : ℂ} (hy : 0 < z.im) :
    ‖pz M.q z 0 - 1‖ ≤ ‖z‖ * Cz μ Q R s / z.im ^ (s + 1) := by
  have hq := M.qc
  have hN := UHP.hN hZ
  have hqN := UHP.hqN hZ
  have hμ := hZ.hμ
  have hψc := continuousOn_psi_x hq hN hqN z
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hψ0 : psi M.q z 0 ≠ 0 := psi_ne_zero hq hN hqN (UHP.hpos hZ) hy.le h01
  have hA0 : 0 < ‖psi M.q z 0‖ := norm_pos_iff.2 hψ0
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR 0)
  have hE : 0 < Med.Ebar μ Q := by unfold Med.Ebar; positivity
  have hjet : ∀ t, 0 ≤ t → |M.q t| ≤ R * t ^ s :=
    abs_le_pow_of_jet hqs (fun x hx => M.h0 x (fun h => by linarith [h.1])) hR
  have hrep := rep_uhp hZ z
  have key : (pz M.q z 0 - 1) * psi M.q z 0 =
      -I * z * ∫ t in (0:ℝ)..1, (M.q t : ℂ) * psi M.q z t * cexp (I * z * t) := by
    have k1 : (pz M.q z 0 - 1) * (I * psi M.q z 0) = chi M.q z 0 - I * psi M.q z 0 := by
      rw [pz, sub_mul, div_mul_cancel₀ _ (mul_ne_zero I_ne_zero hψ0), one_mul]
    rw [← hrep]
    linear_combination (-I) * k1 + (pz M.q z 0 * psi M.q z 0) * Complex.I_sq
  have hnorm : ‖pz M.q z 0 - 1‖ * ‖psi M.q z 0‖ =
      ‖z‖ * ‖∫ t in (0:ℝ)..1, (M.q t : ℂ) * psi M.q z t * cexp (I * z * t)‖ := by
    have := congrArg norm key
    rwa [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul] at this
  -- `∫|ψ|² ≤ A² E/(μ y)`
  have hL2 : ∫ t in (0:ℝ)..1, ‖psi M.q z t‖ ^ 2 ≤
      ‖psi M.q z 0‖ ^ 2 * Med.Ebar μ Q / (μ * z.im) := by
    have h1 := psi_L2 hZ hy.le
    have h2 := pz_re (q := M.q) z 0 hψ0
    have h3 := (data_uhp_bounds hZ z hy.le).1
    have h4 : (pz M.q z 0).re ≤ Med.Ebar μ Q := (Complex.re_le_norm _).trans h3
    have hg : (conj (psi M.q z 0) * chi M.q z 0).im = (pz M.q z 0).re * ‖psi M.q z 0‖ ^ 2 := by
      rw [h2]; field_simp
    rw [le_div_iff₀ (by positivity)]
    have : (pz M.q z 0).re * ‖psi M.q z 0‖ ^ 2 ≤ Med.Ebar μ Q * ‖psi M.q z 0‖ ^ 2 :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    nlinarith
  -- 被积函数的连续性
  have hec : Continuous fun t : ℝ => Real.exp (-(z.im * t)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
  have hqc : Continuous fun t => |M.q t| := continuous_abs.comp hq
  set c := ‖psi M.q z 0‖ * z.im ^ s with hc
  have hc0 : 0 < c := by positivity
  set K2 := R ^ 2 * ((2 * s) ! : ℝ) / z.im ^ (2 * s) with hK2
  have hJ1 : ‖∫ t in (0:ℝ)..1, (M.q t : ℂ) * psi M.q z t * cexp (I * z * t)‖ ≤
      ∫ t in (0:ℝ)..1, ‖psi M.q z t‖ * (|M.q t| * Real.exp (-(z.im * t))) := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one (ae_of_all _ fun t _ => ?_) ?_
    · rw [norm_mul, norm_mul, norm_cexp_Izt, Complex.norm_real, Real.norm_eq_abs]
      exact le_of_eq (by ring)
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact hψc.norm.mul (hqc.mul hec).continuousOn
  have hJ2 : ∫ t in (0:ℝ)..1, ‖psi M.q z t‖ * (|M.q t| * Real.exp (-(z.im * t))) ≤
      ∫ t in (0:ℝ)..1, (‖psi M.q z t‖ ^ 2 / (2 * c) + c / 2 * (K2 * Real.exp (-(z.im * t)))) := by
    refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun t ht => ?_
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact hψc.norm.mul (hqc.mul hec).continuousOn
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact ((hψc.norm.pow 2).div_const _).add (continuousOn_const.mul
        (continuousOn_const.mul hec.continuousOn))
    · refine (amgm _ _ c hc0).trans ?_
      have hEt := Real.exp_pos (-(z.im * t))
      have h1 : |M.q t| * Real.exp (-(z.im * t)) ≤ R * t ^ s * Real.exp (-(z.im * t)) :=
        mul_le_mul_of_nonneg_right (hjet t ht.1) hEt.le
      have h2 : (|M.q t| * Real.exp (-(z.im * t))) ^ 2 ≤ (R * t ^ s * Real.exp (-(z.im * t))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have h3 : (R * t ^ s * Real.exp (-(z.im * t))) ^ 2 =
          R ^ 2 * (t ^ (2 * s) * Real.exp (-(z.im * t))) * Real.exp (-(z.im * t)) := by ring
      have h4 := tpow_exp_le hy ht.1 (2 * s)
      have h5 : R ^ 2 * (t ^ (2 * s) * Real.exp (-(z.im * t))) * Real.exp (-(z.im * t)) ≤
          K2 * Real.exp (-(z.im * t)) := by
        rw [hK2]
        have := mul_le_mul_of_nonneg_left h4 (sq_nonneg R)
        have := mul_le_mul_of_nonneg_right this hEt.le
        calc _ ≤ R ^ 2 * (((2 * s) ! : ℝ) / z.im ^ (2 * s)) * Real.exp (-(z.im * t)) := this
          _ = _ := by ring
      have h6 := mul_le_mul_of_nonneg_left (h2.trans (h3 ▸ h5)) (by positivity : (0:ℝ) ≤ c / 2)
      linarith
  have hJ3 : ∫ t in (0:ℝ)..1, (‖psi M.q z t‖ ^ 2 / (2 * c) + c / 2 * (K2 * Real.exp (-(z.im * t)))) =
      (∫ t in (0:ℝ)..1, ‖psi M.q z t‖ ^ 2) / (2 * c) +
        c / 2 * (K2 * ∫ t in (0:ℝ)..1, Real.exp (-(z.im * t))) := by
    rw [intervalIntegral.integral_add, intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact (hψc.norm.pow 2).div_const _
    · exact (continuous_const.mul (continuous_const.mul hec)).intervalIntegrable _ _
  have hexp := int_exp_le hy
  have hJ4 : (∫ t in (0:ℝ)..1, ‖psi M.q z t‖ ^ 2) / (2 * c) +
        c / 2 * (K2 * ∫ t in (0:ℝ)..1, Real.exp (-(z.im * t))) ≤
      (‖psi M.q z 0‖ ^ 2 * Med.Ebar μ Q / (μ * z.im)) / (2 * c) + c / 2 * (K2 * (1 / z.im)) := by
    have hK20 : 0 ≤ K2 := by positivity
    gcongr
  have hJ5 : (‖psi M.q z 0‖ ^ 2 * Med.Ebar μ Q / (μ * z.im)) / (2 * c) + c / 2 * (K2 * (1 / z.im)) =
      ‖psi M.q z 0‖ * Cz μ Q R s / z.im ^ (s + 1) := by
    rw [hc, hK2, Cz]
    field_simp
    ring
  have hJ : ‖∫ t in (0:ℝ)..1, (M.q t : ℂ) * psi M.q z t * cexp (I * z * t)‖ ≤
      ‖psi M.q z 0‖ * Cz μ Q R s / z.im ^ (s + 1) := by
    rw [← hJ5]
    exact hJ1.trans (hJ2.trans (hJ3 ▸ hJ4))
  have hfin : ‖pz M.q z 0 - 1‖ * ‖psi M.q z 0‖ ≤
      ‖z‖ * Cz μ Q R s / z.im ^ (s + 1) * ‖psi M.q z 0‖ := by
    rw [hnorm]
    calc ‖z‖ * ‖∫ t in (0:ℝ)..1, (M.q t : ℂ) * psi M.q z t * cexp (I * z * t)‖ ≤
        ‖z‖ * (‖psi M.q z 0‖ * Cz μ Q R s / z.im ^ (s + 1)) :=
          mul_le_mul_of_nonneg_left hJ (norm_nonneg _)
      _ = _ := by ring
  exact le_of_mul_le_mul_right hfin hA0

/-- **lem:intermediate(i)**：`|γ(z)| ≤ C|z| y^{-s-1}` -/
theorem gamma_decay (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q) {s : ℕ} {R : ℝ}
    (hqs : ContDiff ℝ s M.q) (hR : ∀ x, |iteratedDeriv s M.q x| ≤ R)
    (hqts : ContDiff ℝ s Mt.q) (hRt : ∀ x, |iteratedDeriv s Mt.q x| ≤ R) {z : ℂ} (hy : 0 < z.im) :
    ‖(pz M.q z 0 - pz Mt.q z 0) / (pz M.q z 0 + pz Mt.q z 0)‖ ≤
      ‖z‖ * (Cz μ Q R s * Med.Ebar μ Q / μ) / z.im ^ (s + 1) := by
  have hμ := hZ.hμ
  have hE : 0 < Med.Ebar μ Q := by unfold Med.Ebar; positivity
  have h1 := d_sub_one_le hZ hqs hR hy
  have h2 := d_sub_one_le hZt hqts hRt hy
  have hb1 := (data_uhp_bounds hZ z hy.le).2
  have hb2 := (data_uhp_bounds hZt z hy.le).2
  have hden : 2 * (μ / Med.Ebar μ Q) ≤ ‖pz M.q z 0 + pz Mt.q z 0‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re]
    linarith
  have hden0 : 0 < ‖pz M.q z 0 + pz Mt.q z 0‖ := lt_of_lt_of_le (by positivity) hden
  have hnum : ‖pz M.q z 0 - pz Mt.q z 0‖ ≤ 2 * (‖z‖ * Cz μ Q R s / z.im ^ (s + 1)) := by
    have e : pz M.q z 0 - pz Mt.q z 0 = (pz M.q z 0 - 1) - (pz Mt.q z 0 - 1) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith
  rw [norm_div, div_le_iff₀ hden0]
  have hX : 0 ≤ ‖z‖ * Cz μ Q R s / z.im ^ (s + 1) := (norm_nonneg _).trans h1
  calc ‖pz M.q z 0 - pz Mt.q z 0‖ ≤ 2 * (‖z‖ * Cz μ Q R s / z.im ^ (s + 1)) := hnum
    _ = ‖z‖ * (Cz μ Q R s * Med.Ebar μ Q / μ) / z.im ^ (s + 1) * (2 * (μ / Med.Ebar μ Q)) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (by
        have : 0 ≤ ‖z‖ * (Cz μ Q R s * Med.Ebar μ Q / μ) / z.im ^ (s + 1) := by
          have : ‖z‖ * (Cz μ Q R s * Med.Ebar μ Q / μ) / z.im ^ (s + 1) =
              (‖z‖ * Cz μ Q R s / z.im ^ (s + 1)) * (Med.Ebar μ Q / μ) := by ring
          rw [this]; positivity
        exact this)

end PaperVerify.IM1

#print axioms PaperVerify.IM1.d_sub_one_le
#print axioms PaperVerify.IM1.gamma_decay
