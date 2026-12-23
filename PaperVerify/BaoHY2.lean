import PaperVerify.BaoHY

/-! # Hausdorff–Young, part 2: the function `F(z)` on the strip -/

open MeasureTheory Set Filter Topology Complex intervalIntegral
open scoped Real

namespace PaperVerify.HY

/-- `F(z) = ∫_α^β H_z(σ) FT(z,σ) dσ` -/
noncomputable def Fz (G H : ℝ → ℂ) (q α β : ℝ) (z : ℂ) : ℂ :=
  ∫ σ in Ioc α β, cp (H σ) (cz q z) * FT G q z σ

section ftp
variable {G : ℝ → ℂ} {R Gb q : ℝ}
variable (hGm : Measurable G) (hGb : ∀ k, ‖G k‖ ≤ Gb) (hGs : ∀ k, k ∉ Icc (-R) R → G k = 0)
  (hq : 1 ≤ q) (hR : 0 ≤ R)
include hGm hGb hGs hq hR

lemma cont_FT' {z : ℂ} {a0 a1 : ℝ} (ha0 : 0 < a0) (h0 : a0 ≤ (cz q z).re) (h1 : (cz q z).re ≤ a1) :
    Continuous (FT' G q z) := by
  have hq0 : 0 < q := by linarith
  refine continuous_of_dominated
    (bound := (Icc (-R) R).indicator fun _ => (1 / a0 + Real.log (max 1 Gb) * max 1 Gb ^ a1) * (q / 2))
    (fun σ => ((((measurable_cp' _).comp hGm).mul_const _).mul (Complex.measurable_exp.comp
      ((measurable_const.mul Complex.measurable_ofReal).mul measurable_const).neg)).aestronglyMeasurable)
    (fun σ => ae_of_all _ fun k => ?_) (int_ind_const _ R) (ae_of_all _ fun k => ?_)
  · by_cases hk : k ∈ Icc (-R) R
    · rw [indicator_of_mem hk, norm_mul, norm_mul, norm_expI, mul_one, norm_neg]
      have h2 : ‖((q / 2 : ℝ) : ℂ)‖ = q / 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      push_cast at h2; rw [h2]
      exact mul_le_mul_of_nonneg_right (norm_cp'_le (hGb k) ha0 h0 h1) (by positivity)
    · rw [indicator_of_notMem hk]; simp [cp', hGs k hk]
  · exact continuous_const.mul (Complex.continuous_exp.comp ((continuous_const.mul continuous_const).mul
      continuous_ofReal).neg)

end ftp

section outer
variable {G H : ℝ → ℂ} {R Gb Hb q α β : ℝ}
variable (hGm : Measurable G) (hGb : ∀ k, ‖G k‖ ≤ Gb) (hGs : ∀ k, k ∉ Icc (-R) R → G k = 0)
  (hq : 1 ≤ q) (hR : 0 ≤ R) (hHm : Measurable H) (hHb : ∀ σ, ‖H σ‖ ≤ Hb)
include hGm hGb hGs hq hR hHm hHb

lemma fin_Ioc : IsFiniteMeasure (volume.restrict (Ioc α β)) :=
  isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne

set_option maxHeartbeats 1000000 in
lemma hasDerivAt_Fz {z0 : ℂ} (h0 : -1 / 4 < z0.re) (h1 : z0.re < 5 / 4) :
    HasDerivAt (Fz G H q α β)
      (∫ σ in Ioc α β, (cp' (H σ) (cz q z0) * (-(q / 2 : ℂ)) * FT G q z0 σ +
        cp (H σ) (cz q z0) * FT' G q z0 σ)) z0 := by
  haveI := fin_Ioc (α := α) (β := β) hGm hGb hGs hq hR hHm hHb
  have hq0 : 0 < q := by linarith
  set a0 := q / 4
  set a1 := 5 * q / 4
  have ha0 : 0 < a0 := by positivity
  have hball : ∀ z ∈ Metric.ball z0 (1 / 4), (-1 / 2 < z.re ∧ z.re < 3 / 2) ∧
      a0 ≤ (cz q z).re ∧ (cz q z).re ≤ a1 := fun z hz => by
    have := abs_re_le_norm (z - z0); rw [Metric.mem_ball, dist_eq] at hz
    have hre : |z.re - z0.re| < 1 / 4 := by rw [← sub_re]; linarith
    rw [abs_lt] at hre
    have hz1 : z.re < 3 / 2 := by linarith
    have hz2 : -1 / 2 < z.re := by linarith
    refine ⟨⟨hz2, hz1⟩, ?_⟩
    rw [cz_re, show a0 = q / 4 from rfl, show a1 = 5 * q / 4 from rfl]; constructor
    · nlinarith [mul_le_mul_of_nonneg_left hz1.le hq0.le]
    · nlinarith [mul_le_mul_of_nonneg_left hz2.le hq0.le]
  set M1G := 2 * R * max 1 Gb ^ a1
  set M2G := 2 * R * ((1 / a0 + Real.log (max 1 Gb) * max 1 Gb ^ a1) * (q / 2))
  set M1H := max 1 Hb ^ a1
  set M2H := 1 / a0 + Real.log (max 1 Hb) * max 1 Hb ^ a1
  have hM2H : 0 ≤ M2H := by
    have : 0 ≤ Real.log (max 1 Hb) * max 1 Hb ^ a1 :=
      mul_nonneg (Real.log_nonneg (le_max_left _ _)) (Real.rpow_nonneg (by positivity) _)
    have : 0 ≤ 1 / a0 := by positivity
    linarith
  have hM1H : 0 ≤ M1H := Real.rpow_nonneg (by positivity) _
  have hM1G : 0 ≤ M1G := by positivity
  set Cb := M2H * (q / 2) * M1G + M1H * M2G
  have hFm : ∀ z, 0 ≤ (cz q z).re →
      AEStronglyMeasurable (fun σ => cp (H σ) (cz q z) * FT G q z σ) (volume.restrict (Ioc α β)) :=
    fun z hz => (((measurable_cp _).comp hHm).mul (cont_FT hGm hGb hGs hq hR hz).measurable).aestronglyMeasurable
  have hb0 := hball z0 (Metric.mem_ball_self (by norm_num))
  have hFi : Integrable (fun σ => cp (H σ) (cz q z0) * FT G q z0 σ) (volume.restrict (Ioc α β)) := by
    refine (integrable_const (M1H * M1G)).mono' (hFm z0 (by linarith [hb0.2.1])) (ae_of_all _ fun σ => ?_)
    rw [norm_mul]
    exact mul_le_mul ((norm_cp_le _ _).trans (rpow_le_max (norm_nonneg _) (hHb σ) (by linarith [hb0.2.1]) hb0.2.2))
      (FT_bound hGm hGb hGs hq hR (by linarith [hb0.2.1]) hb0.2.2 σ) (norm_nonneg _) hM1H
  have hF'm : AEStronglyMeasurable (fun σ => cp' (H σ) (cz q z0) * (-(q / 2 : ℂ)) * FT G q z0 σ +
      cp (H σ) (cz q z0) * FT' G q z0 σ) (volume.restrict (Ioc α β)) := by
    refine ((((measurable_cp' _).comp hHm).mul_const _).mul (cont_FT hGm hGb hGs hq hR
      (by linarith [hb0.2.1])).measurable).aestronglyMeasurable.add ?_
    exact (((measurable_cp _).comp hHm).aestronglyMeasurable).mul
      (cont_FT' hGm hGb hGs hq hR ha0 hb0.2.1 hb0.2.2).measurable.aestronglyMeasurable
  have hb' : ∀ᵐ σ ∂(volume.restrict (Ioc α β)), ∀ z ∈ Metric.ball z0 (1 / 4),
      ‖cp' (H σ) (cz q z) * (-(q / 2 : ℂ)) * FT G q z σ + cp (H σ) (cz q z) * FT' G q z σ‖ ≤ Cb := by
    refine ae_of_all _ fun σ z hz => ?_
    obtain ⟨_, hz0, hz1⟩ := hball z hz
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_mul, norm_neg]
      have h2 : ‖((q / 2 : ℝ) : ℂ)‖ = q / 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      push_cast at h2; rw [h2]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (norm_cp'_le (hHb σ) ha0 hz0 hz1) (by positivity))
        (FT_bound hGm hGb hGs hq hR (by linarith) hz1 σ) (norm_nonneg _) (by positivity)
    · rw [norm_mul]
      exact mul_le_mul ((norm_cp_le _ _).trans (rpow_le_max (norm_nonneg _) (hHb σ) (by linarith) hz1))
        (FT'_bound hGm hGb hGs hq hR ha0 hz0 hz1 σ) (norm_nonneg _) hM1H
  have hd : ∀ᵐ σ ∂(volume.restrict (Ioc α β)), ∀ z ∈ Metric.ball z0 (1 / 4),
      HasDerivAt (fun z => cp (H σ) (cz q z) * FT G q z σ)
        (cp' (H σ) (cz q z) * (-(q / 2 : ℂ)) * FT G q z σ + cp (H σ) (cz q z) * FT' G q z σ) z := by
    refine ae_of_all _ fun σ z hz => ?_
    obtain ⟨⟨h2, h3⟩, _, _⟩ := hball z hz
    exact ((hasDerivAt_cp (H σ) (cz q z)).comp z (hasDerivAt_cz q z)).mul
      (hasDerivAt_FT hGm hGb hGs hq hR h2 h3 σ)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc α β)) (𝕜 := ℂ)
    (bound := fun _ => Cb)
    (F := fun z σ => cp (H σ) (cz q z) * FT G q z σ)
    (F' := fun z σ => cp' (H σ) (cz q z) * (-(q / 2 : ℂ)) * FT G q z σ + cp (H σ) (cz q z) * FT' G q z σ)
    (Metric.ball_mem_nhds z0 (by norm_num : (0:ℝ) < 1 / 4))
    (Filter.eventually_of_mem (Metric.ball_mem_nhds z0 (by norm_num : (0:ℝ) < 1 / 4))
      fun z hz => hFm z (by linarith [(hball z hz).2.1])) hFi hF'm hb' (integrable_const Cb) hd
  unfold Fz
  exact key.2

end outer

section bounds
variable {G H : ℝ → ℂ} {R Gb Hb q α β : ℝ}
variable (hGm : Measurable G) (hGb : ∀ k, ‖G k‖ ≤ Gb) (hGs : ∀ k, k ∉ Icc (-R) R → G k = 0)
  (hq : 1 ≤ q) (hR : 0 ≤ R) (hHm : Measurable H) (hHb : ∀ σ, ‖H σ‖ ≤ Hb)
include hGm hGb hGs hq hR hHm hHb

lemma intH (r : ℝ) (hr : 0 ≤ r) : Integrable (fun σ => ‖H σ‖ ^ r) (volume.restrict (Ioc α β)) := by
  haveI := fin_Ioc (α := α) (β := β) hGm hGb hGs hq hR hHm hHb
  exact (integrable_const (max 1 Hb ^ r)).mono' (hHm.norm.pow_const r).aestronglyMeasurable
    (ae_of_all _ fun σ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact rpow_le_max (norm_nonneg _) (hHb σ) hr le_rfl)

/-- on `Re z = 0`: `|F| ≤ (∫|H|^q)(∫|G|^q)` -/
lemma Fz_re0 {z : ℂ} (hz : z.re = 0) :
    ‖Fz G H q α β z‖ ≤ (∫ σ in Ioc α β, ‖H σ‖ ^ q) * ∫ k, ‖G k‖ ^ q := by
  have hcz : (cz q z).re = q := by rw [cz_re, hz]; ring
  have hA : 0 ≤ ∫ k, ‖G k‖ ^ q := integral_nonneg fun k => Real.rpow_nonneg (norm_nonneg _) _
  have hpt : ∀ σ, ‖cp (H σ) (cz q z) * FT G q z σ‖ ≤ ‖H σ‖ ^ q * ∫ k, ‖G k‖ ^ q := fun σ => by
    rw [norm_mul]
    exact mul_le_mul ((norm_cp_le _ _).trans_eq (by rw [hcz])) (FT_re0 hGm hGb hGs hq hR hz σ)
      (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have h1 : ‖Fz G H q α β z‖ ≤ ∫ σ in Ioc α β, ‖cp (H σ) (cz q z) * FT G q z σ‖ :=
    MeasureTheory.norm_integral_le_integral_norm _
  have h2 : ∫ σ in Ioc α β, ‖cp (H σ) (cz q z) * FT G q z σ‖ ≤
      ∫ σ in Ioc α β, ‖H σ‖ ^ q * ∫ k, ‖G k‖ ^ q :=
    integral_mono_of_nonneg (ae_of_all _ fun σ => norm_nonneg _)
      ((intH hGm hGb hGs hq hR hHm hHb q (by linarith)).mul_const _) (ae_of_all _ hpt)
  rw [MeasureTheory.integral_mul_const] at h2
  exact h1.trans h2

end bounds

section re1
variable {G H : ℝ → ℂ} {R Gb Hb q α β : ℝ}
variable (hGm : Measurable G) (hGb : ∀ k, ‖G k‖ ≤ Gb) (hGs : ∀ k, k ∉ Icc (-R) R → G k = 0)
  (hq : 1 ≤ q) (hR : 0 ≤ R) (hHm : Measurable H) (hHb : ∀ σ, ‖H σ‖ ≤ Hb)
include hGm hGb hGs hq hR hHm hHb

/-- Plancherel for `FT`: `∫_ℝ |FT(z,σ)|² dσ ≤ 2π ∫|G|^{2 Re c(z)}` -/
lemma FT_L2 {z : ℂ} (hz : z.re = 1) :
    Integrable (fun σ => ‖FT G q z σ‖ ^ 2) ∧ ∫ σ, ‖FT G q z σ‖ ^ 2 ≤ 2 * π * ∫ k, ‖G k‖ ^ q := by
  have hcz : (cz q z).re = q / 2 := by rw [cz_re, hz]; ring
  have hq0 : 0 < q := by linarith
  set Gz : ℝ → ℂ := fun k => cp (G k) (cz q z)
  have hGzm : AEStronglyMeasurable Gz volume := ((measurable_cp _).comp hGm).aestronglyMeasurable
  have hGzb : ∀ k, ‖Gz k‖ ≤ max 1 Gb ^ (q / 2) := fun k =>
    (norm_cp_le _ _).trans (rpow_le_max (norm_nonneg _) (hGb k) (by rw [hcz]; positivity) (by rw [hcz]))
  have hGzs : ∀ k, k ∉ Icc (-R) R → Gz k = 0 := fun k hk => by simp [Gz, cp, hGs k hk]
  have hGz1 : Integrable Gz := int_of_bdd hGzm hGzb hGzs
  have hsq : ∀ k, ‖Gz k‖ ^ 2 ≤ ‖G k‖ ^ q := fun k => by
    have h := norm_cp_le (G k) (cz q z)
    rw [hcz] at h
    calc ‖Gz k‖ ^ 2 ≤ (‖G k‖ ^ (q / 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = ‖G k‖ ^ q := by rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
  have hGz2i : Integrable fun k => ‖Gz k‖ ^ 2 :=
    int_of_bdd_r (hGzm.norm.pow 2) (C := (max 1 Gb ^ (q / 2)) ^ 2) (R := R)
      (fun k => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
                   exact pow_le_pow_left₀ (norm_nonneg _) (hGzb k) 2)
      (fun k hk => by simp [hGzs k hk])
  have hGz2 : MemLp Gz 2 := (memLp_two_iff_integrable_sq_norm hGzm).2 hGz2i
  have hP := PlanchVar.integrable_osc_sq hGz1 hGz2
  have hpl := PlanchVar.plancherel_exp hGz1 hGz2
  set P : ℝ → ℂ := fun k => ∫ θ : ℝ, cexp (I * k * θ) * Gz θ
  have hFP : ∀ σ, FT G q z σ = P (-σ) := fun σ => by
    simp only [FT, P]
    congr 1; funext θ; simp only [Gz]; push_cast; ring_nf
  have hint : Integrable fun σ => ‖FT G q z σ‖ ^ 2 := by simp_rw [hFP]; exact hP.comp_neg
  refine ⟨hint, ?_⟩
  calc ∫ σ, ‖FT G q z σ‖ ^ 2 = ∫ σ, ‖P σ‖ ^ 2 := by
        simp_rw [hFP]; exact integral_neg_eq_self (fun σ => ‖P σ‖ ^ 2) volume
    _ = 2 * π * ∫ k, ‖Gz k‖ ^ 2 := hpl
    _ ≤ 2 * π * ∫ k, ‖G k‖ ^ q := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact integral_mono_of_nonneg (ae_of_all _ fun k => by positivity)
          (int_of_bdd_r (hGm.norm.pow_const q).aestronglyMeasurable (C := max 1 Gb ^ q) (R := R)
            (fun k => by rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
                         exact rpow_le_max (norm_nonneg _) (hGb k) (by linarith) le_rfl)
            (fun k hk => by simp [hGs k hk, Real.zero_rpow (by linarith : q ≠ 0)]))
          (ae_of_all _ hsq)

end re1

section re1b
variable {G H : ℝ → ℂ} {R Gb Hb q α β : ℝ}
variable (hGm : Measurable G) (hGb : ∀ k, ‖G k‖ ≤ Gb) (hGs : ∀ k, k ∉ Icc (-R) R → G k = 0)
  (hq : 1 ≤ q) (hR : 0 ≤ R) (hHm : Measurable H) (hHb : ∀ σ, ‖H σ‖ ≤ Hb)
include hGm hGb hGs hq hR hHm hHb

/-- on `Re z = 1`: `|F| ≤ √(2π) (∫|H|^q)^{1/2} (∫|G|^q)^{1/2}` (Cauchy–Schwarz and Plancherel) -/
lemma Fz_re1 {z : ℂ} (hz : z.re = 1) :
    ‖Fz G H q α β z‖ ≤ Real.sqrt (2 * π) * (Real.sqrt (∫ σ in Ioc α β, ‖H σ‖ ^ q) *
      Real.sqrt (∫ k, ‖G k‖ ^ q)) := by
  haveI := fin_Ioc (α := α) (β := β) hGm hGb hGs hq hR hHm hHb
  have hcz : (cz q z).re = q / 2 := by rw [cz_re, hz]; ring
  have hq0 : 0 < q := by linarith
  set μ := volume.restrict (Ioc α β)
  set f : ℝ → ℝ := fun σ => ‖cp (H σ) (cz q z)‖
  set g : ℝ → ℝ := fun σ => ‖FT G q z σ‖
  have hc0 : 0 ≤ (cz q z).re := by rw [hcz]; positivity
  have hgc : Continuous (FT G q z) := cont_FT hGm hGb hGs hq hR hc0
  have hfm : AEStronglyMeasurable f μ := ((measurable_cp _).comp hHm).norm.aestronglyMeasurable
  have hgm : AEStronglyMeasurable g μ := hgc.norm.aestronglyMeasurable
  have hfb : ∀ σ, ‖f σ‖ ≤ max 1 Hb ^ (q / 2) := fun σ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact (norm_cp_le _ _).trans (rpow_le_max (norm_nonneg _) (hHb σ) hc0 hcz.le)
  have hgb : ∀ σ, ‖g σ‖ ≤ 2 * R * max 1 Gb ^ (q / 2) := fun σ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact FT_bound hGm hGb hGs hq hR hc0 hcz.le σ
  have hf2 : MemLp f (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]; exact MemLp.of_bound hfm _ (ae_of_all _ hfb)
  have hg2 : MemLp g (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]; exact MemLp.of_bound hgm _ (ae_of_all _ hgb)
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun σ => norm_nonneg _) (ae_of_all _ fun σ => norm_nonneg _) hf2 hg2
  -- the two factors
  have hfsq : ∀ σ, f σ ^ (2:ℝ) ≤ ‖H σ‖ ^ q := fun σ => by
    have h := norm_cp_le (H σ) (cz q z)
    rw [hcz] at h
    calc f σ ^ (2:ℝ) ≤ (‖H σ‖ ^ (q / 2)) ^ (2:ℝ) := Real.rpow_le_rpow (norm_nonneg _) h (by norm_num)
      _ = ‖H σ‖ ^ q := by rw [← Real.rpow_mul (norm_nonneg _)]; norm_num
  have hF1 : ∫ σ, f σ ^ (2:ℝ) ∂μ ≤ ∫ σ in Ioc α β, ‖H σ‖ ^ q :=
    integral_mono_of_nonneg (ae_of_all _ fun σ => by positivity)
      (intH hGm hGb hGs hq hR hHm hHb q (by linarith)) (ae_of_all _ hfsq)
  obtain ⟨hint, hL2⟩ := FT_L2 hGm hGb hGs hq hR hHm hHb hz
  have hF2 : ∫ σ, g σ ^ (2:ℝ) ∂μ ≤ 2 * π * ∫ k, ‖G k‖ ^ q := by
    simp only [g, Real.rpow_two]
    exact (setIntegral_le_integral hint (ae_of_all _ fun σ => by positivity)).trans hL2
  have h1 : ‖Fz G H q α β z‖ ≤ ∫ σ, f σ * g σ ∂μ := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1; funext σ; rw [norm_mul]
  refine h1.trans (hH.trans ?_)
  have hA0 : 0 ≤ ∫ σ, f σ ^ (2:ℝ) ∂μ := integral_nonneg fun σ => by positivity
  have hB0 : 0 ≤ ∫ σ, g σ ^ (2:ℝ) ∂μ := integral_nonneg fun σ => by positivity
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  calc Real.sqrt (∫ σ, f σ ^ (2:ℝ) ∂μ) * Real.sqrt (∫ σ, g σ ^ (2:ℝ) ∂μ)
      ≤ Real.sqrt (∫ σ in Ioc α β, ‖H σ‖ ^ q) * Real.sqrt (2 * π * ∫ k, ‖G k‖ ^ q) :=
        mul_le_mul (Real.sqrt_le_sqrt hF1) (Real.sqrt_le_sqrt hF2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (2 * π) * (Real.sqrt (∫ σ in Ioc α β, ‖H σ‖ ^ q) * Real.sqrt (∫ k, ‖G k‖ ^ q)) := by
        rw [Real.sqrt_mul (by positivity)]; ring

end re1b

section three
open Complex.HadamardThreeLines
variable {G H : ℝ → ℂ} {R Gb Hb q α β : ℝ}
variable (hGm : Measurable G) (hGb : ∀ k, ‖G k‖ ≤ Gb) (hGs : ∀ k, k ∉ Icc (-R) R → G k = 0)
  (hq : 1 ≤ q) (hR : 0 ≤ R) (hHm : Measurable H) (hHb : ∀ σ, ‖H σ‖ ≤ Hb)
include hGm hGb hGs hq hR hHm hHb

lemma Fz_bdd (hαβ : α ≤ β) {z : ℂ} (h0 : 0 ≤ z.re) (h1 : z.re ≤ 1) :
    ‖Fz G H q α β z‖ ≤ (β - α) * (max 1 Hb ^ q * (2 * R * max 1 Gb ^ q)) := by
  haveI := fin_Ioc (α := α) (β := β) hGm hGb hGs hq hR hHm hHb
  have hq0 : 0 < q := by linarith
  have hc0 : 0 ≤ (cz q z).re := by rw [cz_re]; nlinarith
  have hc1 : (cz q z).re ≤ q := by rw [cz_re]; nlinarith
  have hpt : ∀ σ, ‖cp (H σ) (cz q z) * FT G q z σ‖ ≤ max 1 Hb ^ q * (2 * R * max 1 Gb ^ q) := fun σ => by
    rw [norm_mul]
    exact mul_le_mul ((norm_cp_le _ _).trans (rpow_le_max (norm_nonneg _) (hHb σ) hc0 hc1))
      (FT_bound hGm hGb hGs hq hR hc0 hc1 σ) (norm_nonneg _) (Real.rpow_nonneg (by positivity) _)
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (ae_of_all _ fun σ => norm_nonneg _) (integrable_const _)
    (ae_of_all _ hpt)).trans (le_of_eq ?_)
  rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]

/-- **Hausdorff–Young, bilinear form**: `|∫_α^β H ĝ| ≤ (2π)^{1/p} (∫|H|^q ∫|G|^q)^{1/q}`, `q = p'` -/
theorem bilinear_hy (hαβ : α ≤ β) {p : ℝ} (hp : 2 ≤ p) (hqp : q = p / (p - 1)) :
    ‖∫ σ in Ioc α β, H σ * ∫ k, G k * cexp (-(I * k * σ))‖ ≤
      (2 * π) ^ (1 / p) * ((∫ σ in Ioc α β, ‖H σ‖ ^ q) * ∫ k, ‖G k‖ ^ q) ^ (1 / q) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  set θ := 2 / p
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by rw [div_le_one hp0]; exact hp
  set A := ∫ k, ‖G k‖ ^ q
  set Bh := ∫ σ in Ioc α β, ‖H σ‖ ^ q
  have hA : 0 ≤ A := integral_nonneg fun k => Real.rpow_nonneg (norm_nonneg _) _
  have hB : 0 ≤ Bh := integral_nonneg fun σ => Real.rpow_nonneg (norm_nonneg _) _
  -- the value at `θ`
  have hcz : cz q (θ : ℂ) = 1 := by
    have h1 : (p : ℂ) - 1 ≠ 0 := by
      rw [← ofReal_one, ← ofReal_sub]; exact ofReal_ne_zero.2 hp1.ne'
    have h2 : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 hp0.ne'
    unfold cz; rw [hqp]; simp only [θ]; push_cast; field_simp
  have hval : Fz G H q α β (θ : ℂ) = ∫ σ in Ioc α β, H σ * ∫ k, G k * cexp (-(I * k * σ)) := by
    unfold Fz FT; simp only [hcz, cp_one]
  -- three lines
  have hdiff : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → DifferentiableAt ℂ (Fz G H q α β) z := fun z h0 h1 =>
    (hasDerivAt_Fz hGm hGb hGs hq hR hHm hHb (by linarith) (by linarith)).differentiableAt
  have hcl : closure (verticalStrip 0 1) ⊆ Complex.re ⁻¹' Icc 0 1 :=
    closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩) (isClosed_Icc.preimage Complex.continuous_re)
  have hDC : DiffContOnCl ℂ (Fz G H q α β) (verticalStrip 0 1) :=
    DifferentiableOn.diffContOnCl fun z hz => (hdiff z (hcl hz).1 (hcl hz).2).differentiableWithinAt
  have hBdd : BddAbove (norm ∘ Fz G H q α β '' verticalClosedStrip 0 1) :=
    ⟨(β - α) * (max 1 Hb ^ q * (2 * R * max 1 Gb ^ q)), by
      rintro y ⟨z, hz, rfl⟩; exact Fz_bdd hGm hGb hGs hq hR hHm hHb hαβ hz.1 hz.2⟩
  have h3 := norm_le_interp_of_mem_verticalClosedStrip' (f := Fz G H q α β) (z := (θ : ℂ))
    (a := Bh * A) (b := Real.sqrt (2 * π) * (Real.sqrt Bh * Real.sqrt A)) zero_lt_one
    (by simp [verticalClosedStrip, hθ0, hθ1]) hDC hBdd
    (fun z hz => by
      have := Fz_re0 hGm hGb hGs hq hR hHm hHb (α := α) (β := β) (z := z) hz; exact this)
    (fun z hz => Fz_re1 hGm hGb hGs hq hR hHm hHb (α := α) (β := β) hz)
  rw [hval] at h3
  refine h3.trans (le_of_eq ?_)
  simp only [ofReal_re, sub_zero, div_one]
  -- arithmetic of exponents
  have hs1 : Real.sqrt (2 * π) ^ θ = (2 * π) ^ (1 / p) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; simp only [θ]; ring
  have hs2 : (Real.sqrt Bh * Real.sqrt A) ^ θ = (Bh * A) ^ (θ / 2) := by
    rw [← Real.sqrt_mul hB, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; ring_nf
  rw [Real.mul_rpow (Real.sqrt_nonneg _) (by positivity), hs1, hs2]
  have hq1 : 1 / q = 1 - θ + θ / 2 := by rw [hqp]; simp only [θ]; field_simp; ring
  rw [hq1, Real.rpow_add' (by positivity) (by rw [← hq1]; rw [hqp]; positivity)]
  ring

end three

/-- **The Hausdorff–Young inequality** on an interval: for bounded measurable `G` supported in
`[-R,R]` and `2 ≤ p < ∞`, `∫_α^β |ĝ|^p ≤ 2π (∫|G|^{p'})^{p-1}`, i.e. `‖ĝ‖_{L^p} ≤ (2π)^{1/p}‖G‖_{p'}`. -/
theorem hy_interval {G : ℝ → ℂ} {R Gb : ℝ} (hGm : Measurable G) (hGb : ∀ k, ‖G k‖ ≤ Gb)
    (hGs : ∀ k, k ∉ Icc (-R) R → G k = 0) (hR : 0 ≤ R) {p : ℝ} (hp : 2 ≤ p) {α β : ℝ} (hαβ : α ≤ β) :
    ∫ σ in α..β, ‖∫ k, G k * cexp (-(I * k * σ))‖ ^ p ≤ 2 * π * (∫ k, ‖G k‖ ^ (p / (p - 1))) ^ (p - 1) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  set q := p / (p - 1)
  have hq : 1 ≤ q := by rw [le_div_iff₀ hp1]; linarith
  have hq0 : 0 < q := by linarith
  have hGb0 : 0 ≤ Gb := (norm_nonneg _).trans (hGb 0)
  set u : ℝ → ℂ := fun σ => ∫ k, G k * cexp (-(I * k * σ))
  have huFT : ∀ σ, u σ = FT G q ((2 / p : ℝ) : ℂ) σ := fun σ => by
    have hcz : cz q ((2 / p : ℝ) : ℂ) = 1 := by
      have h1 : (p : ℂ) - 1 ≠ 0 := by
        rw [← ofReal_one, ← ofReal_sub]; exact ofReal_ne_zero.2 hp1.ne'
      have h2 : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 hp0.ne'
      unfold cz; simp only [q]; push_cast; field_simp
    simp only [u, FT, hcz, cp_one]
  have hcz0 : 0 ≤ (cz q ((2 / p : ℝ) : ℂ)).re := by
    rw [cz_re]; simp only [ofReal_re]
    have : 2 / p ≤ 1 := by rw [div_le_one hp0]; exact hp
    nlinarith
  have huc : Continuous u := by
    rw [show u = FT G q ((2 / p : ℝ) : ℂ) from funext huFT]; exact cont_FT hGm hGb hGs hq hR hcz0
  have hub : ∀ σ, ‖u σ‖ ≤ 2 * R * Gb := fun σ =>
    norm_integral_le_bdd hGb0 (fun k => by rw [norm_mul, norm_expI, mul_one]; exact hGb k)
      (fun k hk => by simp [hGs k hk]) hR
  -- the dual function
  set H : ℝ → ℂ := fun σ => (starRingEnd ℂ) (u σ) * ((‖u σ‖ ^ (p - 2) : ℝ) : ℂ)
  have hHm : Measurable H :=
    ((continuous_conj.comp huc).mul (continuous_ofReal.comp (huc.norm.rpow_const fun _ =>
      Or.inr (by linarith)))).measurable
  have hHn : ∀ σ, ‖H σ‖ = ‖u σ‖ ^ (p - 1) := fun σ => by
    simp only [H]
    rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rcases eq_or_lt_of_le (norm_nonneg (u σ)) with h | h
    · rw [← h, Real.zero_rpow hp1.ne', zero_mul]
    · rw [show p - 1 = 1 + (p - 2) by ring, Real.rpow_add h, Real.rpow_one]
  have hHb : ∀ σ, ‖H σ‖ ≤ (2 * R * Gb) ^ (p - 1) := fun σ => by
    rw [hHn]; exact Real.rpow_le_rpow (norm_nonneg _) (hub σ) hp1.le
  have hHu : ∀ σ, H σ * u σ = ((‖u σ‖ ^ p : ℝ) : ℂ) := fun σ => by
    simp only [H]
    rw [mul_comm, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rcases eq_or_lt_of_le (norm_nonneg (u σ)) with h | h
    · rw [← h]; simp [Real.zero_rpow hp0.ne']
    · rw [← ofReal_pow, ← ofReal_mul, ← Real.rpow_natCast, ← Real.rpow_add h]; push_cast; ring_nf
  have hHq : ∀ σ, ‖H σ‖ ^ q = ‖u σ‖ ^ p := fun σ => by
    rw [hHn, ← Real.rpow_mul (norm_nonneg _)]; congr 1; simp only [q]; field_simp
  -- apply the bilinear form
  have hbil := bilinear_hy hGm hGb hGs hq hR hHm hHb hαβ hp rfl
  set N := ∫ σ in Ioc α β, ‖u σ‖ ^ p
  set A := ∫ k, ‖G k‖ ^ q
  have hN0 : 0 ≤ N := integral_nonneg fun σ => Real.rpow_nonneg (norm_nonneg _) _
  have hA0 : 0 ≤ A := integral_nonneg fun k => Real.rpow_nonneg (norm_nonneg _) _
  have hlhs : ‖∫ σ in Ioc α β, H σ * ∫ k, G k * cexp (-(I * k * σ))‖ = N := by
    have : ∫ σ in Ioc α β, H σ * ∫ k, G k * cexp (-(I * k * σ)) = ((N : ℝ) : ℂ) := by
      exact (integral_congr_ae (ae_of_all _ fun σ => hHu σ)).trans _root_.integral_ofReal
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hN0]
  have hHqi : ∫ σ in Ioc α β, ‖H σ‖ ^ q = N := integral_congr_ae (ae_of_all _ fun σ => hHq σ)
  rw [hlhs, hHqi] at hbil
  rw [intervalIntegral.integral_of_le hαβ]
  change N ≤ 2 * π * A ^ (p - 1)
  rcases eq_or_lt_of_le hN0 with h | h
  · rw [← h]; positivity
  · -- `N^{1/p} ≤ (2π)^{1/p} A^{1/q}`
    have hsplit : N = N ^ (1 / p) * N ^ (1 / q) := by
      have e : 1 / p + 1 / q = 1 := by
        simp only [q]
        first
          | (rw [one_div_div, div_add_div_same, add_sub_cancel, div_self hp0.ne'])
          | (field_simp; ring)
          | field_simp
      rw [← Real.rpow_add h, e, Real.rpow_one]
    rw [Real.mul_rpow hN0 hA0] at hbil
    have h1 : N ^ (1 / p) ≤ (2 * π) ^ (1 / p) * A ^ (1 / q) := by
      have hNq : 0 < N ^ (1 / q) := Real.rpow_pos_of_pos h _
      have : N ^ (1 / p) * N ^ (1 / q) ≤ ((2 * π) ^ (1 / p) * A ^ (1 / q)) * N ^ (1 / q) := by
        rw [← hsplit]; linarith
      exact le_of_mul_le_mul_right this hNq
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hN0 _) h1 hp0.le
    rw [← Real.rpow_mul hN0, one_div_mul_cancel hp0.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hA0 _), ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hp0.ne', Real.rpow_one, ← Real.rpow_mul hA0] at h2
    have e : 1 / q * p = p - 1 := by simp only [q]; field_simp
    rwa [e] at h2

end PaperVerify.HY
