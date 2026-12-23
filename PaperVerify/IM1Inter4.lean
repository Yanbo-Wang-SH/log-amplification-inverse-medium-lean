import PaperVerify.IM1Inter3

/-!
# lem:intermediate(ii) 的核心：半圆盘上的双常数定理

`G(z) = (1 − z²/K²)^{s+1} γ(z)`，`F = G ∘ Zm`。直径上 `|F| ≤ a = δ/(2b)`，半圆弧上
`|F| ≤ β = 2^{s+1} C_γ K^{-s}`（由 lem:intermediate(i)）；Hadamard 三线定理给出
`|F(ζ)| ≤ a^{1−Re ζ} β^{Re ζ}`。在 `|z| ≤ K/2` 处由此得
`|γ(z)| ≤ (4/3)^{s+1} a · max(1, β/a)^{4|z|/K}`（`gamma_near`）。
-/

open Complex Set Filter Topology
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen
open scoped Real

namespace PaperVerify.IM1

variable {M Mt : Med} {μ Q : ℝ}

/-- 半圆弧上的恒等式：`|z| = K` 时 `|1 − z²/K²| = 2 Im z / K` -/
lemma norm_one_sub_sq_arc {K : ℝ} (hK : 0 < K) {z : ℂ} (hz : ‖z‖ = K) (hy : 0 ≤ z.im) :
    ‖1 - z ^ 2 / (K : ℂ) ^ 2‖ = 2 * z.im / K := by
  have hsq : z.re * z.re + z.im * z.im = K ^ 2 := by
    rw [← hz, Complex.sq_norm, Complex.normSq_apply]
  have hK2 : (K : ℂ) ^ 2 = ((K ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hre : (1 - z ^ 2 / (K : ℂ) ^ 2).re = 1 - (z.re * z.re - z.im * z.im) / K ^ 2 := by
    rw [hK2, Complex.sub_re, Complex.div_ofReal_re, pow_two, Complex.mul_re]
    simp
  have him : (1 - z ^ 2 / (K : ℂ) ^ 2).im = -((z.re * z.im + z.im * z.re) / K ^ 2) := by
    rw [hK2, Complex.sub_im, Complex.div_ofReal_im, pow_two, Complex.mul_im]
    simp
  have hns : Complex.normSq (1 - z ^ 2 / (K : ℂ) ^ 2) = (2 * z.im / K) ^ 2 := by
    rw [Complex.normSq_apply, hre, him, div_pow]
    have hden : z.re ^ 2 + z.im ^ 2 ≠ 0 := by
      rw [show z.re ^ 2 + z.im ^ 2 = z.re * z.re + z.im * z.im by ring, hsq]
      exact pow_ne_zero 2 hK.ne'
    rw [← hsq]
    field_simp
    ring
  rw [Complex.norm_def, hns, Real.sqrt_sq (div_nonneg (by linarith) hK.le)]

lemma norm_one_sub_sq_le {K : ℝ} (hK : 0 < K) {z : ℂ} (hz : ‖z‖ ≤ K) :
    ‖1 - z ^ 2 / (K : ℂ) ^ 2‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hK.le]
  have : ‖z‖ ^ 2 / K ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) hz 2
  linarith

lemma norm_one_sub_sq_ge {K : ℝ} (hK : 0 < K) {z : ℂ} (hz : ‖z‖ ≤ K / 2) :
    3 / 4 ≤ ‖1 - z ^ 2 / (K : ℂ) ^ 2‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (z ^ 2 / (K : ℂ) ^ 2)
  rw [norm_one, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hK.le] at h
  have : ‖z‖ ^ 2 / K ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg z]
  linarith

/-- `γ = (d − d̃)/(d + d̃)` -/
noncomputable def gam (M Mt : Med) (z : ℂ) : ℂ :=
  (pz M.q z 0 - pz Mt.q z 0) / (pz M.q z 0 + pz Mt.q z 0)

/-- 分母的下界、`γ` 的全纯性、连续性与界 -/
lemma gam_props (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q) :
    (∀ z : ℂ, 0 ≤ z.im → 2 * (μ / Med.Ebar μ Q) ≤ ‖pz M.q z 0 + pz Mt.q z 0‖) ∧
    DifferentiableOn ℂ (gam M Mt) {z | 0 < z.im} ∧ ContinuousOn (gam M Mt) {z | 0 ≤ z.im} ∧
    ∀ z : ℂ, 0 ≤ z.im → ‖gam M Mt z‖ ≤ Med.Ebar μ Q ^ 2 / μ := by
  have hμ := hZ.hμ
  have hE : 0 < Med.Ebar μ Q := by unfold Med.Ebar; positivity
  have hden : ∀ z : ℂ, 0 ≤ z.im → 2 * (μ / Med.Ebar μ Q) ≤ ‖pz M.q z 0 + pz Mt.q z 0‖ := by
    intro z hz
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re]
    linarith [(data_uhp_bounds hZ z hz).2, (data_uhp_bounds hZt z hz).2]
  have hne : ∀ z : ℂ, 0 ≤ z.im → pz M.q z 0 + pz Mt.q z 0 ≠ 0 := fun z hz h => by
    have := hden z hz
    rw [h, norm_zero] at this
    have : 0 < 2 * (μ / Med.Ebar μ Q) := by positivity
    linarith
  refine ⟨hden, ?_, ?_, ?_⟩
  · exact ((data_differentiableOn hZ).sub (data_differentiableOn hZt)).div
      ((data_differentiableOn hZ).add (data_differentiableOn hZt)) fun z hz => hne z (le_of_lt hz)
  · exact ((data_continuousOn hZ).sub (data_continuousOn hZt)).div
      ((data_continuousOn hZ).add (data_continuousOn hZt)) fun z hz => hne z hz
  · intro z hz
    rw [gam, norm_div, div_le_iff₀ (lt_of_lt_of_le (by positivity) (hden z hz))]
    have h1 := (data_uhp_bounds hZ z hz).1
    have h2 := (data_uhp_bounds hZt z hz).1
    calc ‖pz M.q z 0 - pz Mt.q z 0‖ ≤ 2 * Med.Ebar μ Q := (norm_sub_le _ _).trans (by linarith)
      _ = Med.Ebar μ Q ^ 2 / μ * (2 * (μ / Med.Ebar μ Q)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hden z hz) (by positivity)

/-- `C_γ`：lem:intermediate(i) 的常数 -/
noncomputable def Cgam (μ Q R : ℝ) (s : ℕ) : ℝ := Cz μ Q R s * Med.Ebar μ Q / μ

/-- **半圆盘上的双常数估计** -/
theorem gamma_near (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q) {s : ℕ} {R K δ : ℝ}
    (hqs : ContDiff ℝ s M.q) (hR : ∀ x, |iteratedDeriv s M.q x| ≤ R)
    (hqts : ContDiff ℝ s Mt.q) (hRt : ∀ x, |iteratedDeriv s Mt.q x| ≤ R)
    (hK : 0 < K) (hδ0 : 0 < δ) (hδ : ∀ x : ℝ, |x| ≤ K → ‖pz M.q x 0 - pz Mt.q x 0‖ ≤ δ)
    {z : ℂ} (hz0 : 0 ≤ z.im) (hz : ‖z‖ ≤ K / 2) :
    ‖gam M Mt z‖ ≤ (4 / 3) ^ (s + 1) * (δ / (2 * (μ / Med.Ebar μ Q))) *
      max 1 ((2 ^ (s + 1) * Cgam μ Q R s / K ^ s) / (δ / (2 * (μ / Med.Ebar μ Q)))) ^ (4 * ‖z‖ / K) := by
  obtain ⟨hden, hγd, hγc, hγB⟩ := gam_props hZ hZt
  have hμ := hZ.hμ
  have hE : 0 < Med.Ebar μ Q := by unfold Med.Ebar; positivity
  set b0 := μ / Med.Ebar μ Q with hb0
  have hb0p : 0 < b0 := by positivity
  set a := δ / (2 * b0) with ha
  have hap : 0 < a := by positivity
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR 0)
  have hCz : 0 < Cz μ Q R s := by unfold Cz; positivity
  set bnd := 2 ^ (s + 1) * Cgam μ Q R s / K ^ s with hbnd
  have hbndp : 0 < bnd := by unfold Cgam at hbnd; rw [hbnd]; positivity
  set G : ℂ → ℂ := fun z => (1 - z ^ 2 / (K : ℂ) ^ 2) ^ (s + 1) * gam M Mt z with hG
  have hGd : DifferentiableOn ℂ G {z | 0 < z.im} :=
    (((differentiable_const _).sub ((differentiable_id.pow 2).div_const _)).pow (s + 1)).differentiableOn.mul hγd
  have hGc : ContinuousOn G {z | 0 ≤ z.im} :=
    ((continuous_const.sub ((continuous_id.pow 2).div_const _)).pow (s + 1)).continuousOn.mul hγc
  set F : ℂ → ℂ := fun ζ => G (Zm K ζ) with hF
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  -- 三线定理的假设
  have hDC : DiffContOnCl ℂ F (Complex.HadamardThreeLines.verticalStrip 0 1) := by
    refine ⟨fun ζ hζ => ?_, ?_⟩
    · have hζ' : ζ.re ∈ Ioo (0:ℝ) 1 := hζ
      have hpos := Zm_im_pos hK hζ'.1 hζ'.2.le
      exact ((hGd.differentiableAt (hopen.mem_nhds hpos)).comp ζ
        (differentiableAt_Zm hζ'.1.le hζ'.2.le)).differentiableWithinAt
    · have hcl : closure (Complex.HadamardThreeLines.verticalStrip 0 1) = re ⁻¹' Icc (0:ℝ) 1 := by
        show closure (re ⁻¹' Ioo (0:ℝ) 1) = _
        rw [Complex.closure_preimage_re, closure_Ioo zero_ne_one]
      rw [hcl]
      refine hGc.comp (fun ζ hζ => (differentiableAt_Zm hζ.1 hζ.2).continuousAt.continuousWithinAt)
        fun ζ hζ => Zm_im_nonneg hK.le hζ.1 hζ.2
  have hGB : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ ≤ K → ‖G z‖ ≤ 2 ^ (s + 1) * (Med.Ebar μ Q ^ 2 / μ) := by
    intro z hz hzK
    simp only [hG, norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_one_sub_sq_le hK hzK) _) (hγB z hz)
      (norm_nonneg _) (by positivity)
  have hBdd : BddAbove ((norm ∘ F) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨2 ^ (s + 1) * (Med.Ebar μ Q ^ 2 / μ), ?_⟩
    rintro _ ⟨ζ, hζ, rfl⟩
    exact hGB _ (Zm_im_nonneg hK.le hζ.1 hζ.2) (Zm_norm_le hK.le hζ.1 hζ.2)
  have hA : ∀ ζ ∈ re ⁻¹' {(0:ℝ)}, ‖F ζ‖ ≤ a := by
    intro ζ hζ
    have hζ0 : ζ.re = 0 := hζ
    set w := Zm K ζ with hw
    have hwim : w.im = 0 := Zm_im_zero hζ0
    have hwK : ‖w‖ ≤ K := Zm_norm_le hK.le hζ0.ge (by rw [hζ0]; norm_num)
    have hwr : w = ((w.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hwim])
    have hx : |w.re| ≤ K := by
      have : ‖((w.re : ℝ) : ℂ)‖ ≤ K := hwr ▸ hwK
      rwa [Complex.norm_real, Real.norm_eq_abs] at this
    have h1 : ‖1 - w ^ 2 / (K : ℂ) ^ 2‖ ≤ 1 := by
      rw [hwr]
      have e : (1 : ℂ) - ((w.re : ℝ) : ℂ) ^ 2 / (K : ℂ) ^ 2 = ((1 - w.re ^ 2 / K ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
      have : w.re ^ 2 / K ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hx 2
      constructor <;> nlinarith [div_nonneg (sq_nonneg w.re) (sq_nonneg K)]
    have h2 : ‖gam M Mt w‖ ≤ a := by
      rw [hwr, gam, norm_div, div_le_iff₀ (lt_of_lt_of_le (by positivity) (hden _ (by simp)))]
      calc ‖pz M.q ((w.re : ℝ) : ℂ) 0 - pz Mt.q ((w.re : ℝ) : ℂ) 0‖ ≤ δ := hδ _ hx
        _ = a * (2 * b0) := by rw [ha]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (hden _ (by simp)) hap.le
    show ‖G w‖ ≤ a
    simp only [hG, norm_mul, norm_pow]
    calc ‖1 - w ^ 2 / (K : ℂ) ^ 2‖ ^ (s + 1) * ‖gam M Mt w‖ ≤ 1 ^ (s + 1) * a :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 _) h2 (norm_nonneg _) (by positivity)
      _ = a := by simp
  have hB1 : ∀ ζ ∈ re ⁻¹' {(1:ℝ)}, ‖F ζ‖ ≤ bnd := by
    intro ζ hζ
    have hζ1 : ζ.re = 1 := hζ
    set w := Zm K ζ with hw
    have hwK : ‖w‖ = K := Zm_norm_eq hK.le hζ1
    have hwim : 0 < w.im := Zm_im_pos hK (by rw [hζ1]; norm_num) hζ1.le
    have h1 := norm_one_sub_sq_arc hK hwK hwim.le
    have h2 := gamma_decay hZ hZt hqs hR hqts hRt hwim
    rw [hwK] at h2
    show ‖G w‖ ≤ bnd
    simp only [hG, norm_mul, norm_pow, h1]
    calc (2 * w.im / K) ^ (s + 1) * ‖gam M Mt w‖ ≤
          (2 * w.im / K) ^ (s + 1) * (K * Cgam μ Q R s / w.im ^ (s + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          unfold gam Cgam
          calc _ ≤ K * (Cz μ Q R s * Med.Ebar μ Q / μ) / w.im ^ (s + 1) := h2
            _ = _ := by ring
      _ = bnd := by
          rw [hbnd, div_pow, mul_pow]
          field_simp
          ring
  have hthree : ∀ ζ ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1,
      ‖F ζ‖ ≤ a ^ (1 - ζ.re) * bnd ^ ζ.re := fun ζ hζ =>
    Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' F hζ hDC hBdd hA hB1
  -- 在 `z` 处
  obtain ⟨ζ, hζz, hω0, hω1, hω⟩ := Zm_inv hK hz0 hz
  have hFz : ‖G z‖ ≤ a ^ (1 - ζ.re) * bnd ^ ζ.re := by
    have := hthree ζ ⟨hω0, hω1⟩
    simp only [hF] at this
    rwa [hζz] at this
  have hlow := norm_one_sub_sq_ge hK hz
  have hγz : ‖gam M Mt z‖ ≤ (4 / 3) ^ (s + 1) * (a ^ (1 - ζ.re) * bnd ^ ζ.re) := by
    have hGz : ‖G z‖ = ‖1 - z ^ 2 / (K : ℂ) ^ 2‖ ^ (s + 1) * ‖gam M Mt z‖ := by
      simp only [hG, norm_mul, norm_pow]
    have hp : (3 / 4 : ℝ) ^ (s + 1) ≤ ‖1 - z ^ 2 / (K : ℂ) ^ 2‖ ^ (s + 1) :=
      pow_le_pow_left₀ (by norm_num) hlow _
    have hp0 : (0:ℝ) < (3 / 4) ^ (s + 1) := by positivity
    have : (3 / 4 : ℝ) ^ (s + 1) * ‖gam M Mt z‖ ≤ a ^ (1 - ζ.re) * bnd ^ ζ.re :=
      le_trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) (hGz ▸ hFz)
    have e : (4 / 3 : ℝ) ^ (s + 1) * (3 / 4) ^ (s + 1) = 1 := by
      rw [← mul_pow]; norm_num
    calc ‖gam M Mt z‖ = (4 / 3 : ℝ) ^ (s + 1) * ((3 / 4) ^ (s + 1) * ‖gam M Mt z‖) := by
          rw [← mul_assoc, e, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  -- `a^{1−ω} β^ω ≤ a · max(1, β/a)^{4|z|/K}`
  have hconv : a ^ (1 - ζ.re) * bnd ^ ζ.re ≤ a * max 1 (bnd / a) ^ (4 * ‖z‖ / K) := by
    have e : a ^ (1 - ζ.re) * bnd ^ ζ.re = a * (bnd / a) ^ ζ.re := by
      rw [Real.rpow_sub hap, Real.rpow_one, Real.div_rpow hbndp.le hap.le]
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hap.le
    calc (bnd / a) ^ ζ.re ≤ max 1 (bnd / a) ^ ζ.re :=
          Real.rpow_le_rpow (by positivity) (le_max_right _ _) hω0
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hω
  calc ‖gam M Mt z‖ ≤ (4 / 3) ^ (s + 1) * (a ^ (1 - ζ.re) * bnd ^ ζ.re) := hγz
    _ ≤ (4 / 3) ^ (s + 1) * (a * max 1 (bnd / a) ^ (4 * ‖z‖ / K)) :=
        mul_le_mul_of_nonneg_left hconv (by positivity)
    _ = _ := by ring

end PaperVerify.IM1

#print axioms PaperVerify.IM1.gamma_near
