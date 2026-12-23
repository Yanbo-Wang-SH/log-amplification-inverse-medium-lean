import PaperVerify.ChenObs1

/-!
# Proposition 2.4: the error equations for a truncated solution
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory
open PaperVerify.RLM PaperVerify.Bao
open scoped ComplexConjugate Real

namespace PaperVerify.Chen

namespace Obs

variable {a : ℝ} (T : TS a) (M : Med)

/-- `e₊ = T.p - p₊` -/
noncomputable def ep (x k : ℝ) : ℂ := T.p x k - pz M.q k x
/-- `e₋ = T.pm - p₋` -/
noncomputable def em (x k : ℝ) : ℂ := T.pm x k - pm M k x
/-- `h = q_a - q` -/
noncomputable def hh (x : ℝ) : ℝ := T.q x - M.q x
/-- `F(s) = ∫ (T.p - T.pm) dk` -/
noncomputable def FT (s : ℝ) : ℂ := ∫ k in (-a)..a, (T.p s k - T.pm s k)

variable {μ Q : ℝ} (hZ : M.InZ μ Q)

lemma T_q0 : T.q 0 = 0 := by
  have h := T.trace 0 ⟨le_rfl, zero_le_one⟩
  simp only [intervalIntegral.integral_same, mul_zero, Complex.ofReal_eq_zero] at h
  have hpos := T.pos 0 ⟨le_rfl, zero_le_one⟩
  have := Real.eq_one_of_pos_of_log_eq_zero hpos h
  linarith

lemma continuous_FT : Continuous (FT T) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (T.cp.sub T.cpm) _ _

/-- the derivative of `log(1 + q_a)` -/
lemma hasDerivAt_logT {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => Real.log (1 + T.q x)) (2 / π * FT T x).re x ∧ (2 / π * FT T x).im = 0 := by
  have hF : HasDerivAt (fun x => 2 / π * ∫ s in (0:ℝ)..x, FT T s) (2 / π * FT T x) x :=
    (intervalIntegral.integral_hasDerivAt_right ((continuous_FT T).intervalIntegrable _ _)
      (continuous_FT T).aestronglyMeasurable.stronglyMeasurableAtFilter
      (continuous_FT T).continuousAt).const_mul _
  have hev : (fun x => ((Real.log (1 + T.q x) : ℝ) : ℂ)) =ᶠ[𝓝 x] fun x => 2 / π * ∫ s in (0:ℝ)..x, FT T s := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact T.trace y (Ioo_subset_Icc_self hy)
  have hC := hF.congr_of_eventuallyEq hev
  have hre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hC)
  simp only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] at hre
  have him := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hC)
  simp only [Function.comp_def, Complex.imCLM_apply, Complex.ofReal_im] at him
  exact ⟨hre, (hasDerivAt_const x (0:ℝ)).unique him |>.symm⟩

lemma hasDerivAt_qT {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt T.q ((1 + T.q x) * (2 / π * FT T x).re) x := by
  have h1 := (hasDerivAt_logT T hx).1
  have hev : T.q =ᶠ[𝓝 x] fun y => Real.exp (Real.log (1 + T.q y)) - 1 := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    rw [Real.exp_log (T.pos y (Ioo_subset_Icc_self hy))]; ring
  have h2 := (h1.exp.sub_const 1).congr_of_eventuallyEq hev
  rwa [Real.exp_log (T.pos x (Ioo_subset_Icc_self hx))] at h2

lemma hasDerivAt_hh {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (hh T M) ((1 + T.q x) * (2 / π * FT T x).re - M.q1 x) x :=
  (hasDerivAt_qT T hx).sub (M.hd x)

lemma hh_zero : hh T M 0 = 0 := by simp [hh, T_q0, M.h0 0 (by simp)]

include hZ

/-- the error equation for `e₊` (Duhamel form `e' = A e + g`) -/
lemma hasDerivAt_ep (k : ℝ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => ep T M x k) (-(2 * I * k * pz M.q k x) * ep T M x k +
      (I * k * hh T M x - I * k * ep T M x k ^ 2)) x := by
  have hψ := psi_ne_zero M.qc (UHP.hN hZ) (UHP.hqN hZ) (UHP.hpos hZ) (k := (k : ℂ)) (by simp)
    (Ioo_subset_Icc_self hx)
  have h := (T.ric k x hx).sub (hasDerivAt_pz M.qc (UHP.hN hZ) (UHP.hqN hZ) (k : ℂ) hx.2 hψ)
  refine h.congr_deriv ?_
  simp only [ep, hh]; push_cast; ring

/-- the error equation for `e₋` -/
lemma hasDerivAt_em (k : ℝ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => em T M x k) (2 * I * k * pm M k x * em T M x k +
      (-(I * k * hh T M x) + I * k * em T M x k ^ 2)) x := by
  have h := (T.ricm k x hx).sub (hasDerivAt_pm hZ (k := (k : ℂ)) (by simp) hx)
  refine h.congr_deriv ?_
  simp only [em, hh]; push_cast; ring

omit hZ in
lemma em_zero (k : ℝ) : em T M 0 k = 0 := by simp [em, T.initm]

omit hZ in
lemma ep_zero {k : ℝ} (hd : T.d k = pz M.q k 0) : ep T M 0 k = 0 := by simp [ep, T.init, hd]

lemma cont_ep (k : ℝ) : ContinuousOn (fun x => ep T M x k) (Icc 0 1) :=
  ((T.cp.comp (continuous_id.prodMk continuous_const)).continuousOn).sub
    ((pzE_cont_τ hZ k).continuousOn.congr fun x hx => (pzE_eq k hx).symm)

lemma cont_em (k : ℝ) : ContinuousOn (fun x => em T M x k) (Icc 0 1) :=
  ((T.cpm.comp (continuous_id.prodMk continuous_const)).continuousOn).sub
    (((pzE_refl_cont_τ hZ k).continuousOn).congr fun x hx => by
      simp only [pm]; exact (pzE_eq k (mem_refl hx)).symm)

end Obs

end PaperVerify.Chen
