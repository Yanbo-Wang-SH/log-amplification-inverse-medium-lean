import PaperVerify.FourierUnique
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! # paper2, lem:conc — the uniqueness step behind `λ₀(T) < 1`

If `G ∈ L¹(0,T)` and `Ĝ(k) = ∫₀ᵀ G(θ) e^{2ikθ} dθ` vanishes for all real `k ≥ 1`,
then `G = 0` a.e. on `(0,T)`: `Ĝ` extends to an entire function, so it vanishes
identically, and Fourier uniqueness gives `G = 0`. -/

open MeasureTheory Set Filter Topology FourierTransform intervalIntegral
open scoped Real Interval

namespace PaperVerify.ConcUnique

/-- The complexified transform `F(z) = ∫₀ᵀ e^{2izθ} G(θ) dθ`. -/
noncomputable def F (T : ℝ) (G : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ θ in (0:ℝ)..T, Complex.exp (2 * Complex.I * z * θ) * G θ

lemma norm_exp_le (z : ℂ) {θ : ℝ} (hθ : 0 ≤ θ) {R T : ℝ} (hz : ‖z‖ ≤ R) (hθT : θ ≤ T) :
    ‖Complex.exp (2 * Complex.I * z * θ)‖ ≤ Real.exp (2 * R * T) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.2
  have h1 : (2 * Complex.I * z * θ).re = -(2 * z.im * θ) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [h1]
  have h2 : -z.im ≤ R := (neg_le_abs _).trans ((Complex.abs_im_le_norm z).trans hz)
  have hR : 0 ≤ R := (norm_nonneg _).trans hz
  nlinarith

theorem differentiable_F {T : ℝ} (hT : 0 ≤ T) {G : ℝ → ℂ}
    (hG : IntervalIntegrable G volume 0 T) : Differentiable ℂ (F T G) := by
  intro z0
  have hGm : AEStronglyMeasurable G (volume.restrict (Ι 0 T)) := hG.def'.aestronglyMeasurable
  set R := ‖z0‖ + 1
  set F' : ℂ → ℝ → ℂ := fun z (θ : ℝ) => (2 * Complex.I * θ) * Complex.exp (2 * Complex.I * z * θ) * G θ
  have hderiv : ∀ z (θ : ℝ), HasDerivAt (fun z => Complex.exp (2 * Complex.I * z * θ) * G θ)
      (F' z θ) z := by
    intro z θ
    have h1 : HasDerivAt (fun z : ℂ => 2 * Complex.I * z * θ) (2 * Complex.I * θ) z := by
      simpa using ((hasDerivAt_id z).const_mul (2 * Complex.I)).mul_const (θ : ℂ)
    have h2 := (h1.cexp).mul_const (G θ)
    simpa [F', mul_comm, mul_assoc, mul_left_comm] using h2
  have hcont : ∀ z, Continuous fun θ : ℝ => Complex.exp (2 * Complex.I * z * θ) := fun z =>
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hmeas : ∀ z, AEStronglyMeasurable (fun (θ : ℝ) => Complex.exp (2 * Complex.I * z * θ) * G θ)
      (volume.restrict (Ι 0 T)) := fun z => (hcont z).aestronglyMeasurable.mul hGm
  have hint0 : IntervalIntegrable (fun (θ : ℝ) => Complex.exp (2 * Complex.I * z0 * θ) * G θ)
      volume 0 T := hG.continuousOn_mul (hcont z0).continuousOn
  have hF'm : AEStronglyMeasurable (F' z0) (volume.restrict (Ι 0 T)) :=
    (((continuous_const.mul Complex.continuous_ofReal).mul (hcont z0)).aestronglyMeasurable).mul hGm
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z (θ : ℝ) => Complex.exp (2 * Complex.I * z * θ) * G θ) (F' := F') (x₀ := z0)
    (s := Metric.ball z0 1)
    (bound := fun θ => 2 * T * Real.exp (2 * R * T) * ‖G θ‖) (μ := volume) (a := 0) (b := T)
    (Metric.ball_mem_nhds z0 one_pos) (Eventually.of_forall hmeas) hint0 hF'm
    (Eventually.of_forall fun θ hθ z hz => by
      rw [uIoc_of_le hT] at hθ
      have hz' : ‖z‖ ≤ R := by
        have := norm_le_norm_add_norm_sub' z z0
        rw [Metric.mem_ball, dist_eq_norm] at hz; simp only [R]; linarith
      have he := norm_exp_le z hθ.1.le hz' hθ.2
      show ‖2 * Complex.I * (θ:ℂ) * Complex.exp (2 * Complex.I * z * θ) * G θ‖ ≤ _
      rw [norm_mul, norm_mul]
      have h2 : ‖(2 * Complex.I * (θ : ℂ))‖ ≤ 2 * T := by
        rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hθ.1.le]
        norm_num; linarith [hθ.2]
      calc ‖2 * Complex.I * (θ:ℂ)‖ * ‖Complex.exp (2 * Complex.I * z * θ)‖ * ‖G θ‖
          ≤ (2 * T) * Real.exp (2 * R * T) * ‖G θ‖ := by gcongr
        _ = _ := rfl)
    (hG.norm.const_mul _)
    (Eventually.of_forall fun θ _ z _ => hderiv z θ)
  exact hmain.2.differentiableAt

/-- The real-line Fourier transform of `1_{(0,T]} G` is `F` at `-π ξ`. -/
lemma fourier_indicator_eq {T : ℝ} (hT : 0 ≤ T) (G : ℝ → ℂ) (ξ : ℝ) :
    𝓕 ((Ioc 0 T).indicator G) ξ = F T G (-(π * ξ)) := by
  rw [Real.fourier_real_eq_integral_exp_smul, F, intervalIntegral.integral_of_le hT,
    ← MeasureTheory.integral_indicator measurableSet_Ioc]
  congr 1; ext θ
  by_cases h : θ ∈ Ioc 0 T
  · simp only [indicator_of_mem h, smul_eq_mul]
    congr 1; congr 1; push_cast; ring
  · simp [indicator_of_notMem h]

/-- **lem:conc, uniqueness step.** -/
theorem ae_zero_of_transform_vanish {T : ℝ} (hT : 0 ≤ T) {G : ℝ → ℂ}
    (hG : IntervalIntegrable G volume 0 T)
    (hvan : ∀ k : ℝ, 1 ≤ k → F T G k = 0) :
    ∀ᵐ θ, θ ∈ Ioc 0 T → G θ = 0 := by
  have hd := differentiable_F hT hG
  have han : AnalyticOnNhd ℂ (F T G) univ := fun z _ => hd.analyticAt z
  -- F vanishes frequently near 2
  have hfreq : ∃ᶠ z in 𝓝[≠] (2:ℂ), F T G z = 0 := by
    have hmem : ∀ᶠ z in 𝓝[≠] (2:ℂ), z ∈ ((↑) : ℝ → ℂ) '' Ioi 1 → F T G z = 0 :=
      Eventually.of_forall fun z ⟨k, hk, hkz⟩ => hkz ▸ hvan k (le_of_lt hk)
    apply (hmem.and_frequently ?_).mono (fun z ⟨h1, h2⟩ => h1 h2)
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hU
    refine ⟨((2 + ε / 2 : ℝ) : ℂ), hball ⟨?_, ?_⟩, ⟨2 + ε / 2, by simp; linarith, rfl⟩⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have : ((2 + ε / 2 : ℝ) : ℂ) - 2 = ((ε / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
    · intro h
      have := congrArg Complex.re h
      simp at this; linarith
  have hzero : EqOn (F T G) 0 univ :=
    han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ 2) hfreq
  have hint : Integrable ((Ioc 0 T).indicator G) := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 hG
  have hfz : ∀ ξ, 𝓕 ((Ioc 0 T).indicator G) ξ = 0 := fun ξ => by
    rw [fourier_indicator_eq hT]; exact hzero (mem_univ _)
  filter_upwards [FourierUnique.ae_zero_of_fourier_zero hint hfz] with θ hθ hmem
  rwa [indicator_of_mem hmem] at hθ

end PaperVerify.ConcUnique
