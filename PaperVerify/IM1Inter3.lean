import PaperVerify.IM1Inter2

/-!
# lem:intermediate(ii) 的工具

* `contour_bound_loc`：半圆环 `{1 ≤ |z| ≤ k₀, Im z ≥ 0}` 上的围道估计，只用 `|z| ≤ k₀` 处的界；
* 共形参数化 `Zm K ζ = K (w−1)/(w+1)`，`w = e^{iπζ/2}`：把竖直带 `0 ≤ Re ζ ≤ 1` 映到闭半圆盘，
  `Re ζ = 0` 对应直径，`Re ζ = 1` 对应半圆弧；`Re ζ` 是半圆弧的调和测度，`Re ζ ≤ 4|z|/K`（`|z| ≤ K/2`）。
-/

open Complex Set MeasureTheory intervalIntegral Filter
open scoped Real

namespace PaperVerify.IM1

/-- 局部化的围道估计：只需 `γ` 在 `{Im z ≥ 0, |z| ≤ k₀}` 上有界（证明取自 `Bao.contour_bound`） -/
theorem contour_bound_loc {γ : ℂ → ℂ} {η k0 : ℝ} (hk0 : 1 ≤ k0) (hd : DifferentiableOn ℂ γ {z | 0 < z.im})
    (hc : ContinuousOn γ {z | 0 ≤ z.im}) (hη : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ ≤ k0 → ‖γ z‖ ≤ η) :
    ‖(∫ k in -k0..(-1), γ k / k) + ∫ k in (1:ℝ)..k0, γ k / k‖ ≤ 2 * π * η := by
  set L := Real.log k0
  have hL : 0 ≤ L := Real.log_nonneg hk0
  have hexpL : Real.exp L = k0 := Real.exp_log (by linarith)
  set f : ℂ → ℂ := fun w => γ (cexp w)
  have him : ∀ w : ℂ, (cexp w).im = Real.exp w.re * Real.sin w.im := fun w => by
    rw [Complex.exp_im]
  have hrect := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f 0
    ((L : ℂ) + π * I) ?_ ?_
  rotate_left
  · refine hc.comp Complex.continuous_exp.continuousOn fun w hw => ?_
    simp only [mem_setOf_eq, him]
    have hy := hw.2
    simp only [zero_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      zero_add, add_zero, mem_preimage] at hy
    rw [uIcc_of_le Real.pi_pos.le] at hy
    exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2)
  · intro w hw
    have hy := hw.2
    simp only [zero_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      zero_add, add_zero, mem_preimage, min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hy
    have hpos : 0 < (cexp w).im := by
      rw [him]; exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2)
    have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    exact ((hd.differentiableAt (hopen.mem_nhds hpos)).comp w
      Complex.differentiableAt_exp).differentiableWithinAt
  simp only [zero_re, zero_im, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, add_im, mul_im, zero_add, ofReal_zero, zero_mul] at hrect
  have hcr : ∀ k : ℝ, ContinuousAt (fun k : ℝ => γ k) k := fun k =>
    ((hc.continuousWithinAt (by simp : (0:ℝ) ≤ ((k:ℂ)).im)).comp continuous_ofReal.continuousWithinAt
      (fun t _ => by simp : MapsTo (fun t : ℝ => (t : ℂ)) univ {z : ℂ | 0 ≤ z.im})).continuousAt
      (by simp)
  have hpos : ∀ k ∈ Real.exp '' uIcc 0 L, 0 < k := fun k ⟨x, _, hx⟩ => hx ▸ Real.exp_pos x
  -- bottom side
  have hB1 : ∫ x in (0:ℝ)..L, f x = ∫ k in (1:ℝ)..k0, γ k / k := by
    have h := intervalIntegral.integral_deriv_smul_comp' (a := 0) (b := L) (f := Real.exp)
      (f' := Real.exp) (g := fun k : ℝ => γ k / k) (fun x _ => Real.hasDerivAt_exp x)
      Real.continuous_exp.continuousOn (fun k hk =>
        ((hcr k).div continuous_ofReal.continuousAt (ofReal_ne_zero.2 (hpos k hk).ne')).continuousWithinAt)
    rw [Real.exp_zero, hexpL] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [f, Function.comp, real_smul, ← ofReal_exp]
    field_simp
  -- top side
  have hB2 : ∫ x in (0:ℝ)..L, f (x + π * I) = -∫ k in -k0..(-1), γ k / k := by
    have h := intervalIntegral.integral_deriv_smul_comp' (a := 0) (b := L) (f := Real.exp)
      (f' := Real.exp) (g := fun k : ℝ => γ (-k) / k) (fun x _ => Real.hasDerivAt_exp x)
      Real.continuous_exp.continuousOn (fun k hk =>
        ((((hcr (-k)).comp continuous_neg.continuousAt).congr (Eventually.of_forall fun t => by
          simp only [Function.comp, ofReal_neg])).div continuous_ofReal.continuousAt
          (ofReal_ne_zero.2 (hpos k hk).ne')).continuousWithinAt)
    rw [Real.exp_zero, hexpL] at h
    have h2 := intervalIntegral.integral_comp_neg (a := 1) (b := k0) (fun k : ℝ => γ k / k)
    have h3 : ∫ k in (1:ℝ)..k0, γ (-k) / k = -∫ k in -k0..(-1), γ k / k := by
      rw [← h2, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun k _ => ?_
      simp only [ofReal_neg]; ring
    rw [← h3, ← h]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have : cexp (x + π * I) = -(Real.exp x : ℂ) := by
      rw [Complex.exp_add, Complex.exp_pi_mul_I, ofReal_exp]; ring
    simp only [f, Function.comp, real_smul, this]
    field_simp
  -- vertical sides
  have hS : ∀ a : ℝ, a ≤ L → ‖∫ y in (0:ℝ)..π, f (a + y * I)‖ ≤ π * η := fun a haL => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := π) (C := η)
      (f := fun y : ℝ => f (a + y * I)) fun y hy => by
        rw [uIoc_of_le Real.pi_pos.le] at hy
        refine hη _ ?_ ?_
        swap
        · rw [Complex.norm_exp]
          simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
            add_zero]
          rw [← hexpL]
          exact Real.exp_le_exp.2 haL
        rw [him]
        simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
          add_zero, add_im, mul_im, zero_add]
        exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hy.1.le hy.2)
    rwa [sub_zero, abs_of_pos Real.pi_pos, mul_comm] at this
  have hS0 := hS 0 hL
  simp only [ofReal_zero, zero_add] at hS0
  have hS1 := hS L le_rfl
  have hkey : (∫ k in -k0..(-1), γ k / k) + ∫ k in (1:ℝ)..k0, γ k / k =
      I • (∫ y in (0:ℝ)..π, f (y * I)) - I • ∫ y in (0:ℝ)..π, f (L + y * I) := by
    rw [hB1, hB2] at hrect
    linear_combination hrect
  rw [hkey]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_I, one_mul, one_mul]
  linarith


/-- `w(ζ) = e^{iπζ/2}` -/
noncomputable def wf (ζ : ℂ) : ℂ := cexp (((π / 2 : ℝ) : ℂ) * (I * ζ))

/-- 共形参数化 -/
noncomputable def Zm (K : ℝ) (ζ : ℂ) : ℂ := K * ((wf ζ - 1) / (wf ζ + 1))

lemma wf_re (ζ : ℂ) : (wf ζ).re = Real.exp (π / 2 * -ζ.im) * Real.cos (π / 2 * ζ.re) := by
  rw [wf, Complex.exp_re, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_mul_re,
    Complex.I_mul_im]

lemma wf_im (ζ : ℂ) : (wf ζ).im = Real.exp (π / 2 * -ζ.im) * Real.sin (π / 2 * ζ.re) := by
  rw [wf, Complex.exp_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_mul_re,
    Complex.I_mul_im]

lemma wf_re_nonneg {ζ : ℂ} (h0 : 0 ≤ ζ.re) (h1 : ζ.re ≤ 1) : 0 ≤ (wf ζ).re := by
  rw [wf_re]
  refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩) <;> nlinarith [Real.pi_pos]

lemma wf_im_nonneg {ζ : ℂ} (h0 : 0 ≤ ζ.re) (h1 : ζ.re ≤ 1) : 0 ≤ (wf ζ).im := by
  rw [wf_im]
  refine mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_) <;>
    nlinarith [Real.pi_pos]

lemma wf_im_pos {ζ : ℂ} (h0 : 0 < ζ.re) (h1 : ζ.re ≤ 1) : 0 < (wf ζ).im := by
  rw [wf_im]
  refine mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_) <;> nlinarith [Real.pi_pos]

lemma wf_re_one {ζ : ℂ} (h : ζ.re = 1) : (wf ζ).re = 0 := by
  rw [wf_re, h, mul_one, Real.cos_pi_div_two, mul_zero]

lemma wf_im_zero {ζ : ℂ} (h : ζ.re = 0) : (wf ζ).im = 0 := by
  rw [wf_im, h, mul_zero, Real.sin_zero, mul_zero]

lemma add_one_ne {w : ℂ} (hw : 0 ≤ w.re) : w + 1 ≠ 0 := fun h => by
  have := congrArg Complex.re h
  simp at this
  linarith

lemma ratio_im {w : ℂ} (hw : 0 ≤ w.re) :
    ((w - 1) / (w + 1)).im = 2 * w.im / Complex.normSq (w + 1) := by
  rw [Complex.div_im]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im, sub_zero, add_zero]
  rw [div_sub_div_same]
  ring

lemma normSq_sub_le {w : ℂ} (hw : 0 ≤ w.re) : Complex.normSq (w - 1) ≤ Complex.normSq (w + 1) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, sub_zero, add_zero]
  nlinarith

lemma ratio_norm_le {w : ℂ} (hw : 0 ≤ w.re) : ‖(w - 1) / (w + 1)‖ ≤ 1 := by
  have hne := add_one_ne hw
  rw [norm_div, div_le_one (norm_pos_iff.2 hne), Complex.norm_def, Complex.norm_def]
  exact Real.sqrt_le_sqrt (normSq_sub_le hw)

lemma ratio_norm_eq {w : ℂ} (hw : w.re = 0) : ‖(w - 1) / (w + 1)‖ = 1 := by
  have hne := add_one_ne hw.ge
  rw [norm_div, div_eq_one_iff_eq (norm_pos_iff.2 hne).ne', Complex.norm_def, Complex.norm_def]
  congr 1
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, sub_zero, add_zero, hw]
  ring

variable {K : ℝ}

lemma Zm_im (ζ : ℂ) (h0 : 0 ≤ ζ.re) (h1 : ζ.re ≤ 1) :
    (Zm K ζ).im = K * (2 * (wf ζ).im / Complex.normSq (wf ζ + 1)) := by
  rw [Zm, Complex.im_ofReal_mul, ratio_im (wf_re_nonneg h0 h1)]

lemma Zm_im_nonneg (hK : 0 ≤ K) {ζ : ℂ} (h0 : 0 ≤ ζ.re) (h1 : ζ.re ≤ 1) : 0 ≤ (Zm K ζ).im := by
  rw [Zm_im ζ h0 h1]
  have := wf_im_nonneg h0 h1
  exact mul_nonneg hK (div_nonneg (by linarith) (Complex.normSq_nonneg _))

lemma Zm_im_pos (hK : 0 < K) {ζ : ℂ} (h0 : 0 < ζ.re) (h1 : ζ.re ≤ 1) : 0 < (Zm K ζ).im := by
  rw [Zm_im ζ h0.le h1]
  have := wf_im_pos h0 h1
  have : 0 < Complex.normSq (wf ζ + 1) := Complex.normSq_pos.2 (add_one_ne (wf_re_nonneg h0.le h1))
  positivity

lemma Zm_im_zero {ζ : ℂ} (h : ζ.re = 0) : (Zm K ζ).im = 0 := by
  rw [Zm_im ζ h.ge (by rw [h]; norm_num), wf_im_zero h]
  simp

lemma Zm_norm_le (hK : 0 ≤ K) {ζ : ℂ} (h0 : 0 ≤ ζ.re) (h1 : ζ.re ≤ 1) : ‖Zm K ζ‖ ≤ K := by
  rw [Zm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hK]
  exact mul_le_of_le_one_right hK (ratio_norm_le (wf_re_nonneg h0 h1))

lemma Zm_norm_eq (hK : 0 ≤ K) {ζ : ℂ} (h : ζ.re = 1) : ‖Zm K ζ‖ = K := by
  rw [Zm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hK, ratio_norm_eq (wf_re_one h), mul_one]

lemma differentiable_wf : Differentiable ℂ wf :=
  Complex.differentiable_exp.comp ((differentiable_const _).mul ((differentiable_const _).mul differentiable_id))

lemma differentiableAt_Zm {ζ : ℂ} (h0 : 0 ≤ ζ.re) (h1 : ζ.re ≤ 1) : DifferentiableAt ℂ (Zm K) ζ := by
  unfold Zm
  exact (differentiableAt_const _).mul (((differentiable_wf ζ).sub_const 1).div
    ((differentiable_wf ζ).add_const 1) (add_one_ne (wf_re_nonneg h0 h1)))

/-- 反函数：`|z| < K` 时 `ζ₀ = −i log((K+z)/(K−z)) · 2/π` 满足 `Zm K ζ₀ = z`，
`0 ≤ Re ζ₀ ≤ 1`，且 `|z| ≤ K/2` 时 `Re ζ₀ ≤ 4|z|/K` -/
theorem Zm_inv (hK : 0 < K) {z : ℂ} (hz0 : 0 ≤ z.im) (hz : ‖z‖ ≤ K / 2) :
    ∃ ζ : ℂ, Zm K ζ = z ∧ 0 ≤ ζ.re ∧ ζ.re ≤ 1 ∧ ζ.re ≤ 4 * ‖z‖ / K := by
  have hzK : ‖z‖ < K := by linarith
  have hsq : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hKz : (K : ℂ) - z ≠ 0 := fun h => by
    have : z = K := by linear_combination -h
    rw [this, Complex.norm_real, Real.norm_of_nonneg hK.le] at hzK
    exact lt_irrefl _ hzK
  set N := Complex.normSq ((K : ℂ) - z) with hN
  have hN0 : 0 < N := Complex.normSq_pos.2 hKz
  set w0 := ((K : ℂ) + z) / ((K : ℂ) - z) with hw0
  have hw0re : w0.re = (K ^ 2 - ‖z‖ ^ 2) / N := by
    rw [hw0, Complex.div_re]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_add, zero_sub]
    rw [← hN, ← add_div, ← hsq]
    ring
  have hw0im : w0.im = 2 * K * z.im / N := by
    rw [hw0, Complex.div_im]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_add, zero_sub]
    rw [← hN, div_sub_div_same]
    ring
  have hK2 : 0 < K ^ 2 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hre0 : 0 < w0.re := by rw [hw0re]; positivity
  have him0 : 0 ≤ w0.im := by rw [hw0im]; positivity
  have hw0ne : w0 ≠ 0 := fun h => by rw [h] at hre0; simp at hre0
  set L := Complex.log w0
  refine ⟨-(I * L) * ((2 / π : ℝ) : ℂ), ?_, ?_, ?_, ?_⟩
  · have hwf : wf (-(I * L) * ((2 / π : ℝ) : ℂ)) = w0 := by
      unfold wf
      have e1 : ((π / 2 : ℝ) : ℂ) * ((2 / π : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul]
        have : π / 2 * (2 / π) = (1:ℝ) := by field_simp
        rw [this, Complex.ofReal_one]
      have e2 : ((π / 2 : ℝ) : ℂ) * (I * (-(I * L) * ((2 / π : ℝ) : ℂ))) =
          (((π / 2 : ℝ) : ℂ) * ((2 / π : ℝ) : ℂ)) * (-(I * I)) * L := by ring
      rw [e2, e1, Complex.I_mul_I, neg_neg, one_mul, one_mul, Complex.exp_log hw0ne]
    rw [Zm, hwf]
    have h1 : w0 - 1 = 2 * z / ((K : ℂ) - z) := by
      rw [hw0]; field_simp; ring
    have h2 : w0 + 1 = 2 * K / ((K : ℂ) - z) := by
      rw [hw0]; field_simp; ring
    have hK0 : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hK.ne'
    rw [h1, h2]
    field_simp
  all_goals
    have hre : (-(I * L) * ((2 / π : ℝ) : ℂ)).re = L.im * (2 / π) := by
      rw [Complex.mul_re]
      simp
    rw [hre]
    have hLim : L.im = Complex.arg w0 := Complex.log_im w0
    rw [hLim]
  · exact mul_nonneg (Complex.arg_nonneg_iff.2 him0) (by positivity)
  · have h := (abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 hre0.le)).2
    calc Complex.arg w0 * (2 / π) ≤ π / 2 * (2 / π) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = 1 := by field_simp
  · -- `(2/π) arg w₀ ≤ Im w₀/|w₀| ≤ Im w₀/Re w₀ ≤ 4|z|/K`
    have harg := Complex.arg_of_re_nonneg hre0.le
    set u := w0.im / ‖w0‖ with hu
    have hw0n : 0 < ‖w0‖ := norm_pos_iff.2 hw0ne
    have hu0 : 0 ≤ u := div_nonneg him0 hw0n.le
    have hu1 : u ≤ 1 := by
      rw [hu, div_le_one hw0n]
      exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
    have hjordan : 2 / π * Real.arcsin u ≤ u := by
      have := Real.mul_le_sin (Real.arcsin_nonneg.2 hu0) (Real.arcsin_le_pi_div_two u)
      rwa [Real.sin_arcsin (by linarith) hu1] at this
    have hu2 : u ≤ w0.im / w0.re := by
      rw [hu]
      exact div_le_div_of_nonneg_left him0 hre0 ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    have hu3 : w0.im / w0.re = 2 * K * z.im / (K ^ 2 - ‖z‖ ^ 2) := by
      rw [hw0re, hw0im]
      field_simp
    have hu4 : 2 * K * z.im / (K ^ 2 - ‖z‖ ^ 2) ≤ 4 * ‖z‖ / K := by
      rw [div_le_div_iff₀ hK2 hK]
      have him : z.im ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
      have hn : ‖z‖ ^ 2 ≤ K ^ 2 / 4 := by nlinarith [norm_nonneg z]
      nlinarith [norm_nonneg z]
    rw [harg]
    calc Real.arcsin u * (2 / π) = 2 / π * Real.arcsin u := by ring
      _ ≤ u := hjordan
      _ ≤ _ := hu2.trans (hu3 ▸ hu4)

end PaperVerify.IM1

#print axioms PaperVerify.IM1.contour_bound_loc
#print axioms PaperVerify.IM1.Zm_inv
