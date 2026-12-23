import PaperVerify.IM1Upper3

/-!
# lem:forward：前向映射的导数

`q̃ = q + h`，`p, p̃` 为精确阻抗，`ϱ = p̃ − p`，`k` 实数。
* `rho_bound`（eq:pLip）：`|p̃ − p| ≤ c₁ |k| ‖h‖₁`；
* `forward_rem`（eq:forward）：`d̃ − d = ∂d[h] + r`，`r = ik ∫₀¹ ϱ² e^{2ik∫₀ˣ p}`，
  `|r| ≤ c₁³ |k|³ ‖h‖₁²`，`∂d[h] = −ik ∫₀¹ h(x) e^{2ik∫₀ˣ p} dx`。
-/

open Complex Set MeasureTheory intervalIntegral Filter Topology
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen

namespace PaperVerify.IM1

lemma hasDerivAt_expint {P : ℝ → ℂ} (hP : Continuous P) (c : ℂ) (t : ℝ) :
    HasDerivAt (fun t => cexp (c * ∫ τ in (0:ℝ)..t, P τ))
      (cexp (c * ∫ τ in (0:ℝ)..t, P τ) * (c * P t)) t :=
  ((hP.integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul c).cexp

variable {M Mt : Med} {μ Q : ℝ}

/-- 两个阻抗之和的振荡界 -/
lemma osc_pair (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q) (k : ℝ) {t x : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) :
    ‖cexp (I * k * ∫ τ in t..x, (pz M.q k τ + pz Mt.q k τ))‖ ≤ c1D μ Q := by
  have hk : (0:ℝ) ≤ ((k:ℂ)).im := by simp
  have hsub : uIcc t x ⊆ Icc (0:ℝ) 1 := uIcc_subset_Icc ht hx
  have h1 := (UHP.pz_continuousOn hZ hk).mono hsub
  have h2 := (UHP.pz_continuousOn hZt hk).mono hsub
  rw [intervalIntegral.integral_add h1.intervalIntegrable h2.intervalIntegrable, mul_add]
  refine Bao.exp_pair ?_ ?_
  · rw [show 2 * (I * (k:ℂ) * ∫ τ in t..x, pz M.q k τ) = 2 * I * k * ∫ τ in t..x, pz M.q k τ by ring]
    exact osc_bound_real hZ k ht hx
  · rw [show 2 * (I * (k:ℂ) * ∫ τ in t..x, pz Mt.q k τ) = 2 * I * k * ∫ τ in t..x, pz Mt.q k τ by ring]
    exact osc_bound_real hZt k ht hx

/-- `G(t) = exp(ik ∫₀ᵗ (p + p̃))`（用在整条实轴上连续的 `pzE`） -/
noncomputable def Gpair (M Mt : Med) (k t : ℝ) : ℂ :=
  cexp (I * k * ∫ τ in (0:ℝ)..t, (pzE M.q k τ + pzE Mt.q k τ))

/-- `E₀(t) = exp(2ik ∫₀ᵗ p)` -/
noncomputable def E0f (M : Med) (k t : ℝ) : ℂ := cexp (2 * I * k * ∫ τ in (0:ℝ)..t, pzE M.q k τ)

/-- `∂d_q[h](k) = −ik ∫₀¹ h(x) e^{2ik∫₀ˣ p} dx` -/
noncomputable def dDer (M : Med) (h : ℝ → ℝ) (k : ℝ) : ℂ :=
  -(I * k) * ∫ x in (0:ℝ)..1, (h x : ℂ) * E0f M k x

lemma c1D_nonneg (hZ : M.InZ μ Q) : 0 ≤ c1D μ Q := by
  have := hZ.hμ; unfold c1D Med.Ebar; positivity

/-- `‖E₀(t)‖ ≤ c₁` 且 `E₀(t) = exp(2ik∫₀ᵗ p)`（`t ∈ [0,1]`） -/
lemma E0f_eq (hZ : M.InZ μ Q) (k : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    E0f M k t = cexp (2 * I * k * ∫ τ in (0:ℝ)..t, pz M.q k τ) := by
  unfold E0f
  congr 2
  refine intervalIntegral.integral_congr fun τ hτ => pzE_eq k ?_
  rw [uIcc_of_le ht.1] at hτ
  exact ⟨hτ.1, hτ.2.trans ht.2⟩

lemma E0f_le (hZ : M.InZ μ Q) (k : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ‖E0f M k t‖ ≤ c1D μ Q := by
  rw [E0f_eq hZ k ht]
  exact osc_bound_real hZ k ⟨le_rfl, zero_le_one⟩ ht

lemma continuous_E0f (hZ : M.InZ μ Q) (k : ℝ) : Continuous (E0f M k) := by
  unfold E0f
  exact Complex.continuous_exp.comp (continuous_const.mul
    (continuous_primitive (fun a b => (pzE_cont_τ hZ k).intervalIntegrable a b) 0))

section fwd
variable (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q) {h : ℝ → ℝ} (hh : Continuous h)
  (hqt : ∀ x, Mt.q x = M.q x + h x) (k : ℝ)
include hZ hZt hh hqt

lemma deriv_pair {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => pz Mt.q k t - pz M.q k t)
      (I * k * (h t : ℂ) - I * k * (pz Mt.q k t - pz M.q k t) * (pz M.q k t + pz Mt.q k t)) t := by
  have hk : (0:ℝ) ≤ ((k:ℂ)).im := by simp
  have hdp := hasDerivAt_pz M.qc (UHP.hN hZ) (UHP.hqN hZ) (k : ℂ) ht.2
    (psi_ne_zero M.qc (UHP.hN hZ) (UHP.hqN hZ) (UHP.hpos hZ) hk (Ioo_subset_Icc_self ht))
  have hdpt := hasDerivAt_pz Mt.qc (UHP.hN hZt) (UHP.hqN hZt) (k : ℂ) ht.2
    (psi_ne_zero Mt.qc (UHP.hN hZt) (UHP.hqN hZt) (UHP.hpos hZt) hk (Ioo_subset_Icc_self ht))
  refine (hdpt.sub hdp).congr_deriv ?_
  rw [hqt t]
  push_cast
  ring

/-- `ϱ(x) G(x) = −ik ∫ₓ¹ h G` -/
lemma rho_G {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (pz Mt.q k x - pz M.q k x) * Gpair M Mt k x =
      -(I * k) * ∫ t in x..1, (h t : ℂ) * Gpair M Mt k t := by
  have hk : (0:ℝ) ≤ ((k:ℂ)).im := by simp
  have hPc : Continuous fun τ => pzE M.q k τ + pzE Mt.q k τ := (pzE_cont_τ hZ k).add (pzE_cont_τ hZt k)
  have hGc : Continuous (Gpair M Mt k) := by
    unfold Gpair
    exact Complex.continuous_exp.comp (continuous_const.mul
      (continuous_primitive (fun a b => hPc.intervalIntegrable a b) 0))
  have hsub : Icc x 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hx.1 le_rfl
  have hFc : ContinuousOn (fun t => (pz Mt.q k t - pz M.q k t) * Gpair M Mt k t) (Icc x 1) :=
    (((UHP.pz_continuousOn hZt hk).sub (UHP.pz_continuousOn hZ hk)).mono hsub).mul hGc.continuousOn
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun t => I * k * (h t : ℂ) * Gpair M Mt k t) hx.2 hFc
    (fun t ht => by
      have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_lt hx.1 ht.1, ht.2⟩
      have hG := hasDerivAt_expint hPc (I * k) t
      have hd := (deriv_pair hZ hZt hh hqt k ht').mul hG
      refine hd.congr_deriv ?_
      have e1 := pzE_eq (q := M.q) k (Ioo_subset_Icc_self ht')
      have e2 := pzE_eq (q := Mt.q) k (Ioo_subset_Icc_self ht')
      simp only [Gpair]
      rw [e1, e2]
      ring)
    ((((continuous_const.mul (continuous_ofReal.comp hh)).mul hGc)).intervalIntegrable _ _)
  simp only [UHP.pz_one, sub_self, zero_mul, zero_sub] at hF
  rw [show (∫ t in x..1, I * k * (h t : ℂ) * Gpair M Mt k t) =
      I * k * ∫ t in x..1, (h t : ℂ) * Gpair M Mt k t by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext t; ring] at hF
  linear_combination hF

/-- **eq:pLip**：`|p̃(x) − p(x)| ≤ c₁ |k| ‖h‖₁` -/
theorem rho_bound {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖pz Mt.q k x - pz M.q k x‖ ≤ c1D μ Q * |k| * ∫ t in (0:ℝ)..1, |h t| := by
  have hPc : Continuous fun τ => pzE M.q k τ + pzE Mt.q k τ := (pzE_cont_τ hZ k).add (pzE_cont_τ hZt k)
  have hGx : Gpair M Mt k x ≠ 0 := Complex.exp_ne_zero _
  have hrep := rho_G hZ hZt hh hqt k hx
  have hGc : Continuous (Gpair M Mt k) := by
    unfold Gpair
    exact Complex.continuous_exp.comp (continuous_const.mul
      (continuous_primitive (fun a b => hPc.intervalIntegrable a b) 0))
  have e : ∫ t in x..1, (h t : ℂ) * (Gpair M Mt k t / Gpair M Mt k x) =
      (∫ t in x..1, (h t : ℂ) * Gpair M Mt k t) / Gpair M Mt k x := by
    rw [← intervalIntegral.integral_div]
    simp_rw [mul_div_assoc]
  have hϱ : pz Mt.q k x - pz M.q k x =
      -(I * k) * ∫ t in x..1, (h t : ℂ) * (Gpair M Mt k t / Gpair M Mt k x) := by
    rw [e, mul_div_assoc', eq_div_iff hGx]
    exact hrep
  have hc1 := c1D_nonneg (M := M) hZ
  have hratio : ∀ t ∈ Icc x 1, ‖Gpair M Mt k t / Gpair M Mt k x‖ ≤ c1D μ Q := by
    intro t ht
    have ht01 : t ∈ Icc (0:ℝ) 1 := ⟨hx.1.trans ht.1, ht.2⟩
    have hsub : uIcc x t ⊆ Icc (0:ℝ) 1 := uIcc_subset_Icc hx ht01
    have e1 : Gpair M Mt k t / Gpair M Mt k x =
        cexp (I * k * ∫ τ in x..t, (pz M.q k τ + pz Mt.q k τ)) := by
      unfold Gpair
      rw [← Complex.exp_sub, ← mul_sub, intervalIntegral.integral_interval_sub_left
        (hPc.intervalIntegrable _ _) (hPc.intervalIntegrable _ _)]
      congr 2
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      simp only [pzE_eq k (hsub hτ)]
    rw [e1]
    exact osc_pair hZ hZt k hx ht01
  rw [hϱ, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hint : ‖∫ t in x..1, (h t : ℂ) * (Gpair M Mt k t / Gpair M Mt k x)‖ ≤
      ∫ t in x..1, |h t| * c1D μ Q := by
    refine intervalIntegral.norm_integral_le_of_norm_le hx.2 (ae_of_all _ fun t ht => ?_)
      ((hh.abs.mul continuous_const).intervalIntegrable _ _)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hratio t ⟨ht.1.le, ht.2⟩) (abs_nonneg _)
  have hmono : ∫ t in x..1, |h t| ≤ ∫ t in (0:ℝ)..1, |h t| :=
    intervalIntegral.integral_mono_interval hx.1 hx.2 le_rfl
      (ae_of_all _ fun t => abs_nonneg _) (hh.abs.intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_const] at hint
  calc |k| * ‖∫ t in x..1, (h t : ℂ) * (Gpair M Mt k t / Gpair M Mt k x)‖ ≤
      |k| * ((∫ t in x..1, |h t|) * c1D μ Q) := mul_le_mul_of_nonneg_left hint (abs_nonneg _)
    _ ≤ |k| * ((∫ t in (0:ℝ)..1, |h t|) * c1D μ Q) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmono hc1) (abs_nonneg _)
    _ = _ := by ring

/-- **eq:forward（公式）**：`d̃ − d = ∂d[h] + ik ∫₀¹ ϱ² E₀` -/
theorem forward_eq :
    pz Mt.q k 0 - pz M.q k 0 = dDer M h k +
      I * k * ∫ t in (0:ℝ)..1, (pz Mt.q k t - pz M.q k t) ^ 2 * E0f M k t := by
  have hk : (0:ℝ) ≤ ((k:ℂ)).im := by simp
  have hE := continuous_E0f hZ k
  have hϱc : ContinuousOn (fun t => pz Mt.q k t - pz M.q k t) (Icc 0 1) :=
    (UHP.pz_continuousOn hZt hk).sub (UHP.pz_continuousOn hZ hk)
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun t => (I * k * (h t : ℂ) - I * k * (pz Mt.q k t - pz M.q k t) ^ 2) * E0f M k t)
    zero_le_one (hϱc.mul hE.continuousOn)
    (fun t ht => by
      have hd := (deriv_pair hZ hZt hh hqt k ht).mul (hasDerivAt_expint (pzE_cont_τ hZ k) (2 * I * k) t)
      refine hd.congr_deriv ?_
      have e1 := pzE_eq (q := M.q) k (Ioo_subset_Icc_self ht)
      simp only [E0f]
      rw [e1]
      ring)
    (by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact (((continuous_const.mul (continuous_ofReal.comp hh)).continuousOn.sub
        (continuousOn_const.mul (hϱc.pow 2))).mul hE.continuousOn))
  have hE0 : E0f M k 0 = 1 := by simp [E0f]
  simp only [Pi.mul_apply, UHP.pz_one, sub_self, zero_mul, zero_sub, hE0, mul_one] at hF
  have hsplit : (∫ t in (0:ℝ)..1, (I * k * (h t : ℂ) - I * k * (pz Mt.q k t - pz M.q k t) ^ 2) *
      E0f M k t) = I * k * (∫ t in (0:ℝ)..1, (h t : ℂ) * E0f M k t) -
        I * k * ∫ t in (0:ℝ)..1, (pz Mt.q k t - pz M.q k t) ^ 2 * E0f M k t := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub]
    · congr 1; funext t; ring
    · exact ((continuous_const.mul ((continuous_ofReal.comp hh).mul hE)).intervalIntegrable _ _)
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_const.mul ((hϱc.pow 2).mul hE.continuousOn)
  rw [hsplit] at hF
  unfold dDer
  linear_combination hF

/-- **eq:forward（余项的界）**：`|r| ≤ c₁³ |k|³ ‖h‖₁²` -/
theorem forward_rem_le :
    ‖pz Mt.q k 0 - pz M.q k 0 - dDer M h k‖ ≤
      c1D μ Q ^ 3 * |k| ^ 3 * (∫ t in (0:ℝ)..1, |h t|) ^ 2 := by
  have hk : (0:ℝ) ≤ ((k:ℂ)).im := by simp
  have hc1 := c1D_nonneg (M := M) hZ
  have hE := continuous_E0f hZ k
  have hϱc : ContinuousOn (fun t => pz Mt.q k t - pz M.q k t) (Icc 0 1) :=
    (UHP.pz_continuousOn hZt hk).sub (UHP.pz_continuousOn hZ hk)
  rw [forward_eq hZ hZt hh hqt k, add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  set A := c1D μ Q * |k| * ∫ t in (0:ℝ)..1, |h t| with hA
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact mul_nonneg (mul_nonneg hc1 (abs_nonneg _))
      (intervalIntegral.integral_nonneg zero_le_one fun t _ => abs_nonneg _)
  have hint : ‖∫ t in (0:ℝ)..1, (pz Mt.q k t - pz M.q k t) ^ 2 * E0f M k t‖ ≤ A ^ 2 * c1D μ Q := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := A ^ 2 * c1D μ Q)
      (f := fun t => (pz Mt.q k t - pz M.q k t) ^ 2 * E0f M k t) fun t ht => by
        rw [uIoc_of_le zero_le_one] at ht
        have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2⟩
        rw [norm_mul, norm_pow]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (rho_bound hZ hZt hh hqt k ht') 2)
          (E0f_le hZ k ht') (norm_nonneg _) (by positivity)
    simpa using this
  calc |k| * ‖∫ t in (0:ℝ)..1, (pz Mt.q k t - pz M.q k t) ^ 2 * E0f M k t‖ ≤ |k| * (A ^ 2 * c1D μ Q) :=
        mul_le_mul_of_nonneg_left hint (abs_nonneg _)
    _ = _ := by rw [hA]; ring

end fwd

end PaperVerify.IM1

#print axioms PaperVerify.IM1.rho_bound
#print axioms PaperVerify.IM1.forward_rem_le
