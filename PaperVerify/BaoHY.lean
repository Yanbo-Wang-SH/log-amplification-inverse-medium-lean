import PaperVerify.BaoClassQ
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The Hausdorff–Young inequality (by complex interpolation)

`‖ĝ‖_{L^p(α,β)} ≤ (2π)^{1/p} ‖g‖_{L^{p'}}` for `2 ≤ p < ∞`, `ĝ(σ) = ∫ g(k) e^{-ikσ} dk`, for bounded
measurable `g` with bounded support. Proof: Hadamard's three lines lemma for
`F(z) = ∫_α^β H_z(σ) ∫ G_z(k) e^{-ikσ} dk dσ`, `G_z = |G|^{q(1-z/2)} sgn G`, `H_z` likewise
(`q = p'`), with the trivial `L¹ → L^∞` bound on `Re z = 0` and Plancherel on `Re z = 1`;
then duality with `H = sgn(ū)|u|^{p-1}`.
-/

open MeasureTheory Set Filter Topology Complex intervalIntegral
open scoped Real

namespace PaperVerify.HY

/-- `|t|^w sgn t` -/
noncomputable def cp (t w : ℂ) : ℂ := if t = 0 then 0 else cexp (w * Real.log ‖t‖) * (t / ‖t‖)
/-- `∂_w (|t|^w sgn t)` -/
noncomputable def cp' (t w : ℂ) : ℂ :=
  if t = 0 then 0 else (Real.log ‖t‖ : ℂ) * cexp (w * Real.log ‖t‖) * (t / ‖t‖)

lemma norm_cp (t w : ℂ) : ‖cp t w‖ = if t = 0 then 0 else ‖t‖ ^ w.re := by
  unfold cp
  split_ifs with h
  · simp
  · have ht : 0 < ‖t‖ := norm_pos_iff.2 h
    rw [norm_mul, Complex.norm_exp, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
      div_self ht.ne', mul_one, Real.rpow_def_of_pos ht]
    congr 1; simp [mul_comm]

lemma norm_cp_le (t w : ℂ) : ‖cp t w‖ ≤ ‖t‖ ^ w.re := by
  rw [norm_cp]; split_ifs with h
  · exact Real.rpow_nonneg (norm_nonneg _) _
  · exact le_rfl

lemma cp_one (t : ℂ) : cp t 1 = t := by
  unfold cp; split_ifs with h
  · rw [h]
  · have ht : 0 < ‖t‖ := norm_pos_iff.2 h
    rw [one_mul, ← ofReal_exp, Real.exp_log ht]
    field_simp [ofReal_ne_zero.2 ht.ne']

lemma hasDerivAt_cp (t w : ℂ) : HasDerivAt (fun w => cp t w) (cp' t w) w := by
  unfold cp cp'
  split_ifs with h
  · exact hasDerivAt_const _ _
  · have := ((hasDerivAt_id w).mul_const ((Real.log ‖t‖ : ℝ) : ℂ)).cexp.mul_const (t / ‖t‖)
    refine this.congr_deriv ?_
    simp only [id, one_mul]; ring

lemma measurable_cp (w : ℂ) : Measurable fun t => cp t w := by
  unfold cp
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact (Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
    (Real.measurable_log.comp measurable_norm)))).mul (measurable_id.div (Complex.measurable_ofReal.comp
    measurable_norm))

lemma measurable_cp' (w : ℂ) : Measurable fun t => cp' t w := by
  unfold cp'
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact ((Complex.measurable_ofReal.comp (Real.measurable_log.comp measurable_norm)).mul
    (Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
    (Real.measurable_log.comp measurable_norm))))).mul (measurable_id.div (Complex.measurable_ofReal.comp
    measurable_norm))

/-- `r^a ≤ max(1,b)^{a₁}` for `0 ≤ r ≤ b`, `0 ≤ a ≤ a₁` -/
lemma rpow_le_max {r b a a1 : ℝ} (hr : 0 ≤ r) (hrb : r ≤ b) (ha : 0 ≤ a) (ha1 : a ≤ a1) :
    r ^ a ≤ max 1 b ^ a1 := by
  calc r ^ a ≤ (max 1 b) ^ a := Real.rpow_le_rpow hr (hrb.trans (le_max_right _ _)) ha
    _ ≤ (max 1 b) ^ a1 := Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) ha1

/-- `|log r| r^a ≤ 1/a + log(max 1 b) max(1,b)^{a₁}` for `0 < r ≤ b`, `0 < a ≤ a₁` -/
lemma log_rpow_le {r b a a1 : ℝ} (hr : 0 < r) (hrb : r ≤ b) (ha : 0 < a) (ha1 : a ≤ a1) :
    |Real.log r| * r ^ a ≤ 1 / a + Real.log (max 1 b) * max 1 b ^ a1 := by
  have hB : 0 ≤ Real.log (max 1 b) := Real.log_nonneg (le_max_left _ _)
  have hB2 : 0 ≤ max 1 b ^ a1 := Real.rpow_nonneg (by positivity) _
  rcases le_total r 1 with h | h
  · -- `-log r · r^a ≤ 1/a`
    have hl : Real.log r ≤ 0 := Real.log_nonpos hr.le h
    rw [abs_of_nonpos hl]
    have key : -Real.log r * r ^ a ≤ 1 / a := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hr (-a))
      rw [Real.log_rpow hr] at h1
      have h2 : r ^ (-a) * r ^ a = 1 := by rw [← Real.rpow_add hr]; simp
      have hra : 0 < r ^ a := Real.rpow_pos_of_pos hr a
      have : -a * Real.log r * r ^ a ≤ 1 - r ^ a := by nlinarith
      rw [le_div_iff₀ ha]
      nlinarith
    have : 0 ≤ Real.log (max 1 b) * max 1 b ^ a1 := mul_nonneg hB hB2
    linarith
  · have hl : 0 ≤ Real.log r := Real.log_nonneg h
    rw [abs_of_nonneg hl]
    have h1 : Real.log r ≤ Real.log (max 1 b) := Real.log_le_log hr (hrb.trans (le_max_right _ _))
    have h2 : r ^ a ≤ max 1 b ^ a1 := rpow_le_max hr.le hrb ha.le ha1
    have : 0 ≤ 1 / a := by positivity
    nlinarith [Real.rpow_nonneg hr.le a]

lemma norm_cp'_le {t w : ℂ} {b a0 a1 : ℝ} (ht : ‖t‖ ≤ b) (ha0 : 0 < a0) (h0 : a0 ≤ w.re) (h1 : w.re ≤ a1) :
    ‖cp' t w‖ ≤ 1 / a0 + Real.log (max 1 b) * max 1 b ^ a1 := by
  unfold cp'
  split_ifs with h
  · rw [norm_zero]
    have : 0 ≤ Real.log (max 1 b) * max 1 b ^ a1 :=
      mul_nonneg (Real.log_nonneg (le_max_left _ _)) (Real.rpow_nonneg (by positivity) _)
    have : 0 ≤ 1 / a0 := by positivity
    linarith
  · have hpos : 0 < ‖t‖ := norm_pos_iff.2 h
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp, norm_div, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs (‖t‖), abs_of_pos hpos, div_self hpos.ne', mul_one]
    have e : Real.exp ((w * ((Real.log ‖t‖ : ℝ) : ℂ)).re) = ‖t‖ ^ w.re := by
      rw [Real.rpow_def_of_pos hpos]; congr 1; simp [mul_comm]
    rw [e]
    calc |Real.log ‖t‖| * ‖t‖ ^ w.re ≤ 1 / w.re + Real.log (max 1 b) * max 1 b ^ a1 :=
          log_rpow_le hpos ht (lt_of_lt_of_le ha0 h0) h1
      _ ≤ 1 / a0 + Real.log (max 1 b) * max 1 b ^ a1 := by
          gcongr

/-- the interpolation exponent `q(1 - z/2)` -/
noncomputable def cz (q : ℝ) (z : ℂ) : ℂ := (q : ℂ) * (1 - z / 2)

lemma cz_re (q : ℝ) (z : ℂ) : (cz q z).re = q * (1 - z.re / 2) := by simp [cz]

lemma hasDerivAt_cz (q : ℝ) (z : ℂ) : HasDerivAt (cz q) (-(q / 2 : ℂ)) z := by
  have := ((hasDerivAt_id z).div_const 2).const_sub 1 |>.const_mul (q : ℂ)
  unfold cz; exact this.congr_deriv (by first | ring | simp | (simp; ring))

/-- bounded measurable functions supported in `[-R,R]` are integrable -/
lemma int_of_bdd {f : ℝ → ℂ} {C R : ℝ} (hf : AEStronglyMeasurable f volume) (hb : ∀ k, ‖f k‖ ≤ C)
    (hs : ∀ k, k ∉ Icc (-R) R → f k = 0) : Integrable f := by
  have e : f = (Icc (-R) R).indicator f := by
    funext k; by_cases h : k ∈ Icc (-R) R
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hs k h]
  rw [e]
  refine IntegrableOn.integrable_indicator ?_ measurableSet_Icc
  have : IsFiniteMeasure (volume.restrict (Icc (-R) R)) := isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  exact (integrable_const C).mono' hf.restrict (ae_of_all _ hb)

lemma int_of_bdd_r {f : ℝ → ℝ} {C R : ℝ} (hf : AEStronglyMeasurable f volume) (hb : ∀ k, ‖f k‖ ≤ C)
    (hs : ∀ k, k ∉ Icc (-R) R → f k = 0) : Integrable f := by
  have e : f = (Icc (-R) R).indicator f := by
    funext k; by_cases h : k ∈ Icc (-R) R
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hs k h]
  rw [e]
  refine IntegrableOn.integrable_indicator ?_ measurableSet_Icc
  have : IsFiniteMeasure (volume.restrict (Icc (-R) R)) := isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  exact (integrable_const C).mono' hf.restrict (ae_of_all _ hb)

lemma int_ind_const (C R : ℝ) : Integrable ((Icc (-R) R).indicator fun _ : ℝ => C) := by
  have : IsFiniteMeasure (volume.restrict (Icc (-R) R)) := isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  exact IntegrableOn.integrable_indicator
    (show IntegrableOn (fun _ : ℝ => C) (Icc (-R) R) volume from integrable_const C) measurableSet_Icc

lemma norm_integral_le_bdd {f : ℝ → ℂ} {C R : ℝ} (hC : 0 ≤ C) (hb : ∀ k, ‖f k‖ ≤ C)
    (hs : ∀ k, k ∉ Icc (-R) R → f k = 0) (hR : 0 ≤ R) : ‖∫ k, f k‖ ≤ 2 * R * C := by
  have hg : Integrable ((Icc (-R) R).indicator fun _ => C) := int_ind_const C R
  refine (MeasureTheory.norm_integral_le_of_norm_le hg (ae_of_all _ fun k => ?_)).trans (le_of_eq ?_)
  · by_cases h : k ∈ Icc (-R) R
    · rw [indicator_of_mem h]; exact hb k
    · rw [indicator_of_notMem h, hs k h, norm_zero]
  · rw [MeasureTheory.integral_indicator measurableSet_Icc, setIntegral_const]; simp [hR]
    left; ring

section inner
variable {G : ℝ → ℂ} {R Gb q : ℝ}

/-- `FT(z,σ) = ∫ G_z(k) e^{-ikσ} dk` -/
noncomputable def FT (G : ℝ → ℂ) (q : ℝ) (z : ℂ) (σ : ℝ) : ℂ := ∫ k, cp (G k) (cz q z) * cexp (-(I * k * σ))
noncomputable def FT' (G : ℝ → ℂ) (q : ℝ) (z : ℂ) (σ : ℝ) : ℂ :=
  ∫ k, cp' (G k) (cz q z) * (-(q / 2 : ℂ)) * cexp (-(I * k * σ))

lemma norm_expI (k σ : ℝ) : ‖cexp (-(I * k * σ))‖ = 1 := by
  rw [show -(I * k * σ) = ((-(k * σ) : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

variable (hGm : Measurable G) (hGb : ∀ k, ‖G k‖ ≤ Gb) (hGs : ∀ k, k ∉ Icc (-R) R → G k = 0)
  (hq : 1 ≤ q) (hR : 0 ≤ R)
include hGm hGb hGs hq hR

lemma meas_inner (w : ℂ) (σ : ℝ) :
    AEStronglyMeasurable (fun k : ℝ => cp (G k) w * cexp (-(I * k * σ))) volume :=
  (((measurable_cp w).comp hGm).mul (Complex.measurable_exp.comp ((measurable_const.mul
    Complex.measurable_ofReal).mul measurable_const).neg)).aestronglyMeasurable

set_option maxHeartbeats 800000 in
/-- `FT` is holomorphic in `z` for `-1/2 < Re z < 3/2` -/
lemma hasDerivAt_FT {z0 : ℂ} (h0 : -1 / 2 < z0.re) (h1 : z0.re < 3 / 2) (σ : ℝ) :
    HasDerivAt (fun z => FT G q z σ) (FT' G q z0 σ) z0 := by
  have hq0 : 0 < q := by linarith
  set a0 := q / 8
  set a1 := 11 * q / 8
  set M2 := 1 / a0 + Real.log (max 1 Gb) * max 1 Gb ^ a1
  have ha0 : 0 < a0 := by positivity
  have hball : ∀ z ∈ Metric.ball z0 (1 / 4), a0 ≤ (cz q z).re ∧ (cz q z).re ≤ a1 := fun z hz => by
    have := abs_re_le_norm (z - z0); rw [Metric.mem_ball, dist_eq] at hz
    have hre : |z.re - z0.re| < 1 / 4 := by rw [← sub_re]; linarith
    rw [abs_lt] at hre
    have hz1 : z.re < 7 / 4 := by linarith
    have hz2 : -3 / 4 < z.re := by linarith
    rw [cz_re, show a0 = q / 8 from rfl, show a1 = 11 * q / 8 from rfl]; constructor
    · nlinarith [mul_le_mul_of_nonneg_left hz1.le hq0.le]
    · nlinarith [mul_le_mul_of_nonneg_left hz2.le hq0.le]
  have hM2 : 0 ≤ M2 := by
    have : 0 ≤ Real.log (max 1 Gb) * max 1 Gb ^ a1 :=
      mul_nonneg (Real.log_nonneg (le_max_left _ _)) (Real.rpow_nonneg (by positivity) _)
    have : 0 ≤ 1 / a0 := by positivity
    linarith
  set bnd : ℝ → ℝ := (Icc (-R) R).indicator fun _ => M2 * (q / 2)
  have hbnd : Integrable bnd := int_ind_const _ R
  have hFm : ∀ z, AEStronglyMeasurable (fun k : ℝ => cp (G k) (cz q z) * cexp (-(I * k * σ))) volume :=
    fun z => meas_inner hGm hGb hGs hq hR (cz q z) σ
  have hFi : Integrable (fun k : ℝ => cp (G k) (cz q z0) * cexp (-(I * k * σ))) := by
    refine int_of_bdd (hFm z0) (C := max 1 Gb ^ a1) (R := R) (fun k => ?_) (fun k hk => by
      simp [cp, hGs k hk])
    rw [norm_mul, norm_expI, mul_one]
    have hb := hball z0 (Metric.mem_ball_self (by norm_num))
    exact (norm_cp_le _ _).trans (rpow_le_max (norm_nonneg _) (hGb k) (by linarith [hb.1]) hb.2)
  have hF'm : AEStronglyMeasurable (fun k : ℝ => cp' (G k) (cz q z0) * (-(q / 2 : ℂ)) * cexp (-(I * k * σ)))
      volume :=
    ((((measurable_cp' _).comp hGm).mul_const _).mul (Complex.measurable_exp.comp ((measurable_const.mul
      Complex.measurable_ofReal).mul measurable_const).neg)).aestronglyMeasurable
  have hb' : ∀ᵐ k ∂volume, ∀ z ∈ Metric.ball z0 (1 / 4),
      ‖cp' (G k) (cz q z) * (-(q / 2 : ℂ)) * cexp (-(I * k * σ))‖ ≤ bnd k := by
    refine ae_of_all _ fun k z hz => ?_
    by_cases hk : k ∈ Icc (-R) R
    · simp only [bnd, indicator_of_mem hk]
      rw [norm_mul, norm_mul, norm_expI, mul_one, norm_neg]
      have := hball z hz
      have h2 : ‖((q / 2 : ℝ) : ℂ)‖ = q / 2 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      push_cast at h2; rw [h2]
      exact mul_le_mul_of_nonneg_right (norm_cp'_le (hGb k) (by positivity) this.1 this.2) (by positivity)
    · simp [bnd, indicator_of_notMem hk, hGs k hk, cp']
  have hd : ∀ᵐ k ∂volume, ∀ z ∈ Metric.ball z0 (1 / 4),
      HasDerivAt (fun z => cp (G k) (cz q z) * cexp (-(I * k * σ)))
        (cp' (G k) (cz q z) * (-(q / 2 : ℂ)) * cexp (-(I * k * σ))) z := by
    refine ae_of_all _ fun k z _ => ?_
    exact (((hasDerivAt_cp (G k) (cz q z)).comp z (hasDerivAt_cz q z)).mul_const _)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (𝕜 := ℂ) (bound := bnd)
    (F := fun z (k : ℝ) => cp (G k) (cz q z) * cexp (-(I * k * σ)))
    (F' := fun z (k : ℝ) => cp' (G k) (cz q z) * (-(q / 2 : ℂ)) * cexp (-(I * k * σ)))
    (Metric.ball_mem_nhds z0 (by norm_num : (0:ℝ) < 1 / 4)) (Eventually.of_forall hFm) hFi hF'm hb' hbnd hd
  unfold FT FT'
  exact key.2

end inner

section inner2
variable {G : ℝ → ℂ} {R Gb q : ℝ}
variable (hGm : Measurable G) (hGb : ∀ k, ‖G k‖ ≤ Gb) (hGs : ∀ k, k ∉ Icc (-R) R → G k = 0)
  (hq : 1 ≤ q) (hR : 0 ≤ R)
include hGm hGb hGs hq hR

lemma FT_bound {z : ℂ} {a1 : ℝ} (h0 : 0 ≤ (cz q z).re) (h1 : (cz q z).re ≤ a1) (σ : ℝ) :
    ‖FT G q z σ‖ ≤ 2 * R * max 1 Gb ^ a1 :=
  norm_integral_le_bdd (Real.rpow_nonneg (by positivity) _) (fun k => by
    rw [norm_mul, norm_expI, mul_one]
    exact (norm_cp_le _ _).trans (rpow_le_max (norm_nonneg _) (hGb k) h0 h1))
    (fun k hk => by simp [cp, hGs k hk]) hR

lemma FT'_bound {z : ℂ} {a0 a1 : ℝ} (ha0 : 0 < a0) (h0 : a0 ≤ (cz q z).re) (h1 : (cz q z).re ≤ a1) (σ : ℝ) :
    ‖FT' G q z σ‖ ≤ 2 * R * ((1 / a0 + Real.log (max 1 Gb) * max 1 Gb ^ a1) * (q / 2)) := by
  have hq0 : 0 < q := by linarith
  have hM : 0 ≤ 1 / a0 + Real.log (max 1 Gb) * max 1 Gb ^ a1 := by
    have : 0 ≤ Real.log (max 1 Gb) * max 1 Gb ^ a1 :=
      mul_nonneg (Real.log_nonneg (le_max_left _ _)) (Real.rpow_nonneg (by positivity) _)
    have : 0 ≤ 1 / a0 := by positivity
    linarith
  refine norm_integral_le_bdd (by positivity) (fun k => ?_) (fun k hk => by simp [cp', hGs k hk]) hR
  rw [norm_mul, norm_mul, norm_expI, mul_one, norm_neg]
  have h2 : ‖((q / 2 : ℝ) : ℂ)‖ = q / 2 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  push_cast at h2; rw [h2]
  exact mul_le_mul_of_nonneg_right (norm_cp'_le (hGb k) ha0 h0 h1) (by positivity)

lemma cont_FT {z : ℂ} (h0 : 0 ≤ (cz q z).re) : Continuous (FT G q z) := by
  refine continuous_of_dominated (bound := (Icc (-R) R).indicator fun _ => max 1 Gb ^ (cz q z).re)
    (fun σ => meas_inner hGm hGb hGs hq hR (cz q z) σ) (fun σ => ae_of_all _ fun k => ?_)
    (int_ind_const _ R) (ae_of_all _ fun k => ?_)
  · by_cases hk : k ∈ Icc (-R) R
    · rw [indicator_of_mem hk, norm_mul, norm_expI, mul_one]
      exact (norm_cp_le _ _).trans (rpow_le_max (norm_nonneg _) (hGb k) h0 le_rfl)
    · rw [indicator_of_notMem hk]; simp [cp, hGs k hk]
  · exact continuous_const.mul (Complex.continuous_exp.comp ((continuous_const.mul continuous_const).mul
      continuous_ofReal).neg)

/-- on `Re z = 0`: `|FT| ≤ ∫|G|^q` -/
lemma FT_re0 {z : ℂ} (hz : z.re = 0) (σ : ℝ) : ‖FT G q z σ‖ ≤ ∫ k, ‖G k‖ ^ q := by
  have hcz : (cz q z).re = q := by rw [cz_re, hz]; ring
  have hint : Integrable (fun k => ‖G k‖ ^ q) :=
    int_of_bdd_r (hGm.norm.pow_const q).aestronglyMeasurable (C := max 1 Gb ^ q) (R := R)
      (fun k => by rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
                   exact rpow_le_max (norm_nonneg _) (hGb k) (by linarith) le_rfl)
      (fun k hk => by simp [hGs k hk, Real.zero_rpow (by linarith : q ≠ 0)])
  have hpt : ∀ k : ℝ, ‖cp (G k) (cz q z) * cexp (-(I * k * σ))‖ ≤ ‖G k‖ ^ q := fun k => by
    rw [norm_mul, norm_expI, mul_one]
    exact (norm_cp_le _ _).trans_eq (by rw [hcz])
  have h1 : ‖FT G q z σ‖ ≤ ∫ k : ℝ, ‖cp (G k) (cz q z) * cexp (-(I * k * σ))‖ :=
    MeasureTheory.norm_integral_le_integral_norm _
  have h2 : ∫ k : ℝ, ‖cp (G k) (cz q z) * cexp (-(I * k * σ))‖ ≤ ∫ k, ‖G k‖ ^ q :=
    integral_mono_of_nonneg (ae_of_all _ fun k => norm_nonneg _) hint (ae_of_all _ hpt)
  exact h1.trans h2

end inner2

end PaperVerify.HY
