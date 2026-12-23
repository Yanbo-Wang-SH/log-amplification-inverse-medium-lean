import PaperVerify.IM1Uq
import PaperVerify.IM1Forward

/-!
# lem:kernels(ii)：精确核对介质的 Hölder 连续性

`ρ ≥ ‖q − q'‖_{L¹} + ‖q̃ − q̃'‖_{L¹}`，`0 < ρ ≤ 1`：
* `pzE_lip`、`pzE_refl_lip`：由 eq:pLip（`rho_bound`），`|p' − p| ≤ c₁|k|‖q' − q‖₁`；
* `Ape_lip`、`Ame_lip`：相位之差 `≤ c₁k²ρ`；
* `Kf_lip`：`|Kf' − Kf| ≤ |k|·2c₁·z e^z`，`z = c₁k²ρ`（`e^α − e^β = e^β(e^{α−β} − 1)`）；
* `Kim_lip`：`|Kim' − Kim| ≤ 2C_K a^{3−m}/(m−3) + c₁²e^{c₁}ρa⁴/2`（`a ≥ 1`，`a²ρ ≤ 1`）；
* `Bex_holder`：取 `a = ρ^{−1/(m+1)}`，`|Bᵉ' − Bᵉ| ≤ (4/π) C_H ρ^{(m−3)/(m+1)}`；
* `kernels_ii`：论文的形式，`ρ = ‖q − q'‖_∞ + ‖q̃ − q̃'‖_∞`。
-/

open Complex Set MeasureTheory intervalIntegral Filter Topology
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen
open scoped Real

namespace PaperVerify.IM1

attribute [local irreducible] Kf Kim KimC Bex BexC

/-- 介质的 `L¹(0,1)` 距离 -/
noncomputable def dL1 (M M' : Med) : ℝ := ∫ t in (0:ℝ)..1, |M'.q t - M.q t|

/-- 本节对每个介质用到的假设 -/
def Good (μ Q K : ℝ) (m : ℕ) (M : Med) : Prop :=
  M.InZ μ Q ∧ ContDiff ℝ (m + 1) M.q ∧ ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K

variable {M Mt M' Mt' : Med} {μ Q K : ℝ} {m : ℕ}

lemma dL1_nonneg : 0 ≤ dL1 M M' :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _

lemma dL1_le {r : ℝ} (h : ∀ x ∈ Icc (0:ℝ) 1, |M'.q x - M.q x| ≤ r) : dL1 M M' ≤ r := by
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun t => |M'.q t - M.q t|) (C := r) fun x hx => by
      rw [Real.norm_eq_abs, abs_abs]
      exact h x (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (uIoc_subset_uIcc hx))
  unfold dL1
  rw [Real.norm_eq_abs, abs_of_nonneg (intervalIntegral.integral_nonneg zero_le_one
    fun _ _ => abs_nonneg _)] at hI
  simpa using hI

lemma pzE_lip (hZ : M.InZ μ Q) (hZ' : M'.InZ μ Q) (k τ : ℝ) :
    ‖pzE M'.q k τ - pzE M.q k τ‖ ≤ c1D μ Q * |k| * dL1 M M' := by
  unfold pzE dL1
  exact rho_bound hZ hZ' (h := fun x => M'.q x - M.q x) (M'.qc.sub M.qc)
    (fun x => by beta_reduce; ring) k (projIcc 0 1 zero_le_one τ).2

lemma pzE_refl_lip (hZ : M.InZ μ Q) (hZ' : M'.InZ μ Q) (k τ : ℝ) :
    ‖pzE (Med.refl M').q k τ - pzE (Med.refl M).q k τ‖ ≤ c1D μ Q * |k| * dL1 M M' := by
  have hb := rho_bound hZ.refl hZ'.refl (h := fun x => (Med.refl M').q x - (Med.refl M).q x)
    ((Med.refl M').qc.sub (Med.refl M).qc) (fun x => by beta_reduce; ring) k
    (projIcc 0 1 zero_le_one τ).2
  unfold pzE
  refine hb.trans (le_of_eq ?_)
  congr 1
  unfold dL1
  have := intervalIntegral.integral_comp_sub_left (fun x => |M'.q x - M.q x|) (1:ℝ)
    (a := 0) (b := 1)
  simp only [sub_self, sub_zero] at this
  rw [← this]
  rfl

/-- 相位差的抽象形式 -/
lemma phase_lip {P P' : ℝ → ℂ} (hP : Continuous P) (hP' : Continuous P') {c k ρ : ℝ}
    (hc : 0 ≤ c) (hρ : 0 ≤ ρ) (hb : ∀ τ, ‖P' τ - P τ‖ ≤ c * |k| * ρ) {t u : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    ‖I * k * (∫ τ in t..u, P' τ) - I * k * ∫ τ in t..u, P τ‖ ≤ c * k ^ 2 * ρ := by
  rw [← mul_sub, ← intervalIntegral.integral_sub (f := P') (g := P) (hP'.intervalIntegrable _ _)
    (hP.intervalIntegrable _ _)]
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := u)
    (f := fun τ => P' τ - P τ) (fun τ _ => hb τ)
  have hut : |u - t| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hu.1, hu.2]
  have h0 : 0 ≤ c * |k| * ρ := mul_nonneg (mul_nonneg hc (abs_nonneg k)) hρ
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |k| * ‖∫ τ in t..u, (P' τ - P τ)‖ ≤ |k| * (c * |k| * ρ * |u - t|) :=
        mul_le_mul_of_nonneg_left hI (abs_nonneg k)
    _ ≤ |k| * (c * |k| * ρ * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hut h0) (abs_nonneg k)
    _ = c * k ^ 2 * ρ := by rw [← sq_abs k]; ring

section lip
variable (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q) (hZ' : M'.InZ μ Q) (hZt' : Mt'.InZ μ Q)
include hZ hZt hZ' hZt'

lemma Ape_lip {t u : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) (k : ℝ) {ρ : ℝ}
    (hρ : dL1 M M' + dL1 Mt Mt' ≤ ρ) :
    ‖Ape M' Mt' t u k - Ape M Mt t u k‖ ≤ c1D μ Q * k ^ 2 * ρ := by
  have hρ0 : 0 ≤ ρ := le_trans (add_nonneg dL1_nonneg dL1_nonneg) hρ
  unfold Ape
  refine phase_lip ((pzE_cont_τ hZ k).add (pzE_cont_τ hZt k))
    ((pzE_cont_τ hZ' k).add (pzE_cont_τ hZt' k)) (c1D_nonneg hZ) hρ0 (fun τ => ?_) ht hu
  have h1 := pzE_lip hZ hZ' k τ
  have h2 := pzE_lip hZt hZt' k τ
  have e : (pzE M'.q k τ + pzE Mt'.q k τ) - (pzE M.q k τ + pzE Mt.q k τ) =
      (pzE M'.q k τ - pzE M.q k τ) + (pzE Mt'.q k τ - pzE Mt.q k τ) := by ring
  show ‖(pzE M'.q k τ + pzE Mt'.q k τ) - (pzE M.q k τ + pzE Mt.q k τ)‖ ≤ _
  rw [e]
  have hc0 : 0 ≤ c1D μ Q * |k| := mul_nonneg (c1D_nonneg hZ) (abs_nonneg k)
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ c1D μ Q * |k| * dL1 M M' + c1D μ Q * |k| * dL1 Mt Mt' := add_le_add h1 h2
    _ = c1D μ Q * |k| * (dL1 M M' + dL1 Mt Mt') := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hρ hc0

lemma Ame_lip {t u : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) (k : ℝ) {ρ : ℝ}
    (hρ : dL1 M M' + dL1 Mt Mt' ≤ ρ) :
    ‖Ame M' Mt' t u k - Ame M Mt t u k‖ ≤ c1D μ Q * k ^ 2 * ρ := by
  have hρ0 : 0 ≤ ρ := le_trans (add_nonneg dL1_nonneg dL1_nonneg) hρ
  unfold Ame
  refine phase_lip ((pzE_refl_cont_τ hZ k).add (pzE_refl_cont_τ hZt k))
    ((pzE_refl_cont_τ hZ' k).add (pzE_refl_cont_τ hZt' k)) (c1D_nonneg hZ) hρ0
    (fun τ => ?_) ht hu
  have h1 := pzE_refl_lip hZ hZ' k (1 - τ)
  have h2 := pzE_refl_lip hZt hZt' k (1 - τ)
  have e : (pzE (Med.refl M').q k (1 - τ) + pzE (Med.refl Mt').q k (1 - τ)) -
      (pzE (Med.refl M).q k (1 - τ) + pzE (Med.refl Mt).q k (1 - τ)) =
      (pzE (Med.refl M').q k (1 - τ) - pzE (Med.refl M).q k (1 - τ)) +
      (pzE (Med.refl Mt').q k (1 - τ) - pzE (Med.refl Mt).q k (1 - τ)) := by ring
  show ‖(pzE (Med.refl M').q k (1 - τ) + pzE (Med.refl Mt').q k (1 - τ)) -
      (pzE (Med.refl M).q k (1 - τ) + pzE (Med.refl Mt).q k (1 - τ))‖ ≤ _
  rw [e]
  have hc0 : 0 ≤ c1D μ Q * |k| := mul_nonneg (c1D_nonneg hZ) (abs_nonneg k)
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ c1D μ Q * |k| * dL1 M M' + c1D μ Q * |k| * dL1 Mt Mt' := add_le_add h1 h2
    _ = c1D μ Q * |k| * (dL1 M M' + dL1 Mt Mt') := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hρ hc0

/-- `|Kf' − Kf| ≤ |k|·2c₁·z e^z`，`z = c₁k²ρ` -/
lemma Kf_lip {t u : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) (k : ℝ) {ρ : ℝ}
    (hρ : dL1 M M' + dL1 Mt Mt' ≤ ρ) :
    ‖Kf M' Mt' t u k - Kf M Mt t u k‖ ≤
      |k| * (2 * c1D μ Q * (c1D μ Q * k ^ 2 * ρ * Real.exp (c1D μ Q * k ^ 2 * ρ))) := by
  set z := c1D μ Q * k ^ 2 * ρ with hz
  have hA := Ape_lip hZ hZt hZ' hZt' ht hu k hρ
  have hB := Ame_lip hZ hZt hZ' hZt' ht hu k hρ
  have hc := c1D_nonneg hZ
  have key : ∀ w : ℂ, ‖w‖ ≤ z → ‖cexp w - 1‖ ≤ z * Real.exp z := fun w hw =>
    (norm_cexp_sub_one_le w).trans
      (mul_le_mul hw (Real.exp_le_exp.2 hw) (Real.exp_pos _).le ((norm_nonneg _).trans hw))
  have hEA : ‖cexp (-Ape M' Mt' t u k) - cexp (-Ape M Mt t u k)‖ ≤ c1D μ Q * (z * Real.exp z) := by
    have e : cexp (-Ape M' Mt' t u k) - cexp (-Ape M Mt t u k) =
        cexp (-Ape M Mt t u k) * (cexp (-(Ape M' Mt' t u k - Ape M Mt t u k)) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one,
        show -Ape M Mt t u k + -(Ape M' Mt' t u k - Ape M Mt t u k) = -Ape M' Mt' t u k by ring]
    rw [e, norm_mul]
    exact mul_le_mul (norm_exp_negApe hZ hZt ht hu k) (key _ (by rw [norm_neg]; exact hA))
      (norm_nonneg _) hc
  have hEB : ‖cexp (Ame M' Mt' t u k) - cexp (Ame M Mt t u k)‖ ≤ c1D μ Q * (z * Real.exp z) := by
    have e : cexp (Ame M' Mt' t u k) - cexp (Ame M Mt t u k) =
        cexp (Ame M Mt t u k) * (cexp (Ame M' Mt' t u k - Ame M Mt t u k) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one,
        show Ame M Mt t u k + (Ame M' Mt' t u k - Ame M Mt t u k) = Ame M' Mt' t u k by ring]
    rw [e, norm_mul]
    exact mul_le_mul (norm_exp_Ame hZ hZt ht hu k) (key _ hB) (norm_nonneg _) hc
  have e : Kf M' Mt' t u k - Kf M Mt t u k = (k : ℂ) *
      ((cexp (-Ape M' Mt' t u k) - cexp (-Ape M Mt t u k)) +
        (cexp (Ame M' Mt' t u k) - cexp (Ame M Mt t u k))) := by
    unfold Kf; ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (abs_nonneg k)
  linarith

end lip

/-- 逐点算术 -/
lemma pw_arith {c k a ρ : ℝ} (hc : 0 ≤ c) (hk0 : 0 ≤ k) (hka : k ≤ a) (hρ0 : 0 ≤ ρ)
    (haρ : a ^ 2 * ρ ≤ 1) :
    |k| * (2 * c * (c * k ^ 2 * ρ * Real.exp (c * k ^ 2 * ρ))) ≤
      2 * c ^ 2 * Real.exp c * ρ * k ^ 3 := by
  have hk2' : k ^ 2 ≤ a ^ 2 := by nlinarith
  have hk2 : k ^ 2 * ρ ≤ 1 := le_trans (mul_le_mul_of_nonneg_right hk2' hρ0) haρ
  have hz : c * k ^ 2 * ρ ≤ c := by
    calc c * k ^ 2 * ρ = c * (k ^ 2 * ρ) := by ring
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left hk2 hc
      _ = c := mul_one c
  have e : |k| * (2 * c * (c * k ^ 2 * ρ * Real.exp (c * k ^ 2 * ρ))) =
      (2 * c ^ 2 * ρ * k ^ 3) * Real.exp (c * k ^ 2 * ρ) := by
    rw [abs_of_nonneg hk0]; ring
  rw [e, show 2 * c ^ 2 * Real.exp c * ρ * k ^ 3 = (2 * c ^ 2 * ρ * k ^ 3) * Real.exp c by ring]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hz)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg c)) hρ0) (pow_nonneg hk0 3))

/-- `|Kim' − Kim|` 的界（截断于 `a`） -/
lemma Kim_lip (hM : Good μ Q K m M) (hMt : Good μ Q K m Mt) (hM' : Good μ Q K m M')
    (hMt' : Good μ Q K m Mt') (hm : 4 ≤ m) {t u : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Icc (0:ℝ) 1) {ρ a : ℝ} (hρ : dL1 M M' + dL1 Mt Mt' ≤ ρ) (ha : 1 ≤ a)
    (haρ : a ^ 2 * ρ ≤ 1) :
    |Kim M' Mt' t u - Kim M Mt t u| ≤
      2 * (CKf μ Q K m * (a ^ ((3:ℝ) - m) / ((m:ℝ) - 3))) +
        c1D μ Q ^ 2 * Real.exp (c1D μ Q) * ρ * a ^ 4 / 2 := by
  have hρ0 : 0 ≤ ρ := le_trans (add_nonneg dL1_nonneg dL1_nonneg) hρ
  have T1 := Kim_tail hM'.1 hMt'.1 hM'.2.1 hM'.2.2 hMt'.2.1 hMt'.2.2 hm ht hu (a := a) ha
  have T0 := Kim_tail hM.1 hMt.1 hM.2.1 hM.2.2 hMt.2.1 hMt.2.2 hm ht hu (a := a) ha
  have hc' : Continuous fun k => (Kf M' Mt' t u k).im :=
    Complex.continuous_im.comp (continuous_Kf hM'.1 hMt'.1 t u)
  have hc : Continuous fun k => (Kf M Mt t u k).im :=
    Complex.continuous_im.comp (continuous_Kf hM.1 hMt.1 t u)
  set C := 2 * c1D μ Q ^ 2 * Real.exp (c1D μ Q) * ρ with hC
  have hdiff : |(∫ k in (0:ℝ)..a, (Kf M' Mt' t u k).im) - ∫ k in (0:ℝ)..a, (Kf M Mt t u k).im|
      ≤ C * (a ^ 4 / 4) := by
    rw [← intervalIntegral.integral_sub (hc'.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    have := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (f := fun k => (Kf M' Mt' t u k).im - (Kf M Mt t u k).im) (g := fun k => C * k ^ 3)
      (by linarith : (0:ℝ) ≤ a)
      (ae_of_all _ fun k hk => by
        rw [Real.norm_eq_abs, ← Complex.sub_im]
        refine (Complex.abs_im_le_norm _).trans ?_
        refine (Kf_lip hM.1 hMt.1 hM'.1 hMt'.1 ht hu k hρ).trans ?_
        exact pw_arith (c1D_nonneg hM.1) hk.1.le hk.2 hρ0 haρ)
      ((continuous_const.mul (continuous_pow 3)).intervalIntegrable _ _)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_pow] at this
    refine this.trans (le_of_eq ?_)
    push_cast; ring
  have e : Kim M' Mt' t u - Kim M Mt t u =
      -((∫ k in (0:ℝ)..a, (Kf M' Mt' t u k).im) - Kim M' Mt' t u) +
        ((∫ k in (0:ℝ)..a, (Kf M' Mt' t u k).im) - ∫ k in (0:ℝ)..a, (Kf M Mt t u k).im) +
        ((∫ k in (0:ℝ)..a, (Kf M Mt t u k).im) - Kim M Mt t u) := by ring
  rw [e]
  have tri : ∀ x y : ℝ, |x + y| ≤ |x| + |y| := fun x y => by
    simpa [Real.norm_eq_abs] using norm_add_le x y
  have h3 := tri (-((∫ k in (0:ℝ)..a, (Kf M' Mt' t u k).im) - Kim M' Mt' t u) +
        ((∫ k in (0:ℝ)..a, (Kf M' Mt' t u k).im) - ∫ k in (0:ℝ)..a, (Kf M Mt t u k).im))
    ((∫ k in (0:ℝ)..a, (Kf M Mt t u k).im) - Kim M Mt t u)
  have h4 := tri (-((∫ k in (0:ℝ)..a, (Kf M' Mt' t u k).im) - Kim M' Mt' t u))
    ((∫ k in (0:ℝ)..a, (Kf M' Mt' t u k).im) - ∫ k in (0:ℝ)..a, (Kf M Mt t u k).im)
  rw [abs_neg] at h4
  have e2 : C * (a ^ 4 / 4) = c1D μ Q ^ 2 * Real.exp (c1D μ Q) * ρ * a ^ 4 / 2 := by
    rw [hC]; ring
  linarith

/-- lem:kernels(ii) 的常数 -/
noncomputable def CHol (μ Q K : ℝ) (m : ℕ) : ℝ :=
  2 * CKf μ Q K m / ((m:ℝ) - 3) + c1D μ Q ^ 2 * Real.exp (c1D μ Q) / 2

/-- **lem:kernels(ii)**（L¹ 距离形式） -/
theorem Bex_holder (hM : Good μ Q K m M) (hMt : Good μ Q K m Mt) (hM' : Good μ Q K m M')
    (hMt' : Good μ Q K m Mt') (hm : 4 ≤ m) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hρ : dL1 M M' + dL1 Mt Mt' ≤ ρ) {x t : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    |Bex M' Mt' x t - Bex M Mt x t| ≤
      4 / π * (CHol μ Q K m * ρ ^ (((m:ℝ) - 3) / ((m:ℝ) + 1))) := by
  have hm4 : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (0:ℝ) < (m:ℝ) + 1 := by linarith
  set θ := ((m:ℝ) - 3) / ((m:ℝ) + 1) with hθ
  set e1 : ℝ := -(1 / ((m:ℝ) + 1)) with he1
  set a := ρ ^ e1 with ha_def
  have ha1 : 1 ≤ a :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ0 hρ1 (neg_nonpos.2 (by positivity))
  have haρ : a ^ 2 * ρ ≤ 1 := by
    have e : a ^ 2 * ρ = ρ ^ (e1 * 2 + 1) := by
      rw [← Real.rpow_two, ha_def, ← Real.rpow_mul hρ0.le, Real.rpow_add hρ0, Real.rpow_one]
    rw [e]
    refine Real.rpow_le_one hρ0.le hρ1 ?_
    have : 2 / ((m:ℝ) + 1) ≤ 1 := by rw [div_le_one hm1]; linarith
    rw [he1]
    have e2 : -(1 / ((m:ℝ) + 1)) * 2 + 1 = 1 - 2 / ((m:ℝ) + 1) := by ring
    rw [e2]; linarith
  have ha3 : a ^ ((3:ℝ) - m) = ρ ^ θ := by
    rw [ha_def, ← Real.rpow_mul hρ0.le]
    congr 1
    rw [he1, hθ]; field_simp; ring
  have ha4 : ρ * a ^ 4 = ρ ^ θ := by
    have e4 : a ^ 4 = a ^ (4:ℝ) := by
      rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    rw [e4, ha_def, ← Real.rpow_mul hρ0.le]
    have eθ : θ = 1 + e1 * 4 := by rw [hθ, he1]; field_simp; ring
    rw [eθ, Real.rpow_add hρ0, Real.rpow_one]
  have hKim : ∀ u ∈ Icc (0:ℝ) 1, |Kim M' Mt' t u - Kim M Mt t u| ≤ CHol μ Q K m * ρ ^ θ := by
    intro u hu
    have h := Kim_lip hM hMt hM' hMt' hm ht hu hρ ha1 haρ
    rw [ha3, show c1D μ Q ^ 2 * Real.exp (c1D μ Q) * ρ * a ^ 4 / 2 =
      c1D μ Q ^ 2 * Real.exp (c1D μ Q) * (ρ * a ^ 4) / 2 by ring, ha4] at h
    refine h.trans (le_of_eq ?_)
    unfold CHol; ring
  have hcC : ∀ {N Nt : Med}, Good μ Q K m N → Good μ Q K m Nt →
      Continuous fun u => KimC N Nt t u := fun hN hNt =>
    (continuous_KimC hN.1 hNt.1 hN.2.1 hN.2.2 hNt.2.1 hNt.2.2 hm).comp
      (continuous_const.prodMk continuous_id)
  rw [Bex_eq_BexC hx ht, Bex_eq_BexC hx ht]
  unfold BexC
  have hπ : 0 < 4 / π := div_pos (by norm_num) Real.pi_pos
  rw [← mul_sub, ← intervalIntegral.integral_sub (f := fun u => KimC M' Mt' t u)
    (g := fun u => KimC M Mt t u) ((hcC hM' hMt').intervalIntegrable _ _)
    ((hcC hM hMt).intervalIntegrable _ _), abs_mul, abs_neg, abs_of_pos hπ]
  refine mul_le_mul_of_nonneg_left ?_ hπ.le
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := x)
    (f := fun u => KimC M' Mt' t u - KimC M Mt t u) (C := CHol μ Q K m * ρ ^ θ)
    fun u hu => by
      have hu' : u ∈ Icc (0:ℝ) 1 := uIcc_subset_Icc ht hx (uIoc_subset_uIcc hu)
      rw [Real.norm_eq_abs, KimC_eq ht hu', KimC_eq ht hu']
      exact hKim u hu'
  rw [Real.norm_eq_abs] at hI
  have hxt : |x - t| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, ht.1, ht.2]
  have hC0 : 0 ≤ CHol μ Q K m * ρ ^ θ := (abs_nonneg _).trans (hKim t ht)
  calc _ ≤ CHol μ Q K m * ρ ^ θ * |x - t| := hI
    _ ≤ CHol μ Q K m * ρ ^ θ * 1 := mul_le_mul_of_nonneg_left hxt hC0
    _ = _ := mul_one _

/-- **lem:kernels(ii)**：`ρ = ‖q − q'‖_∞ + ‖q̃ − q̃'‖_∞ ≤ 1` 时
`‖Bᵉ_{q,q̃} − Bᵉ_{q',q̃'}‖_∞ ≤ C ρ^{(m−3)/(m+1)}` -/
theorem kernels_ii (hM : Good μ Q K m M) (hMt : Good μ Q K m Mt) (hM' : Good μ Q K m M')
    (hMt' : Good μ Q K m Mt') (hm : 4 ≤ m) {ρ1 ρ2 : ℝ}
    (h1 : ∀ x ∈ Icc (0:ℝ) 1, |M'.q x - M.q x| ≤ ρ1)
    (h2 : ∀ x ∈ Icc (0:ℝ) 1, |Mt'.q x - Mt.q x| ≤ ρ2) (hρ0 : 0 < ρ1 + ρ2) (hρ1 : ρ1 + ρ2 ≤ 1)
    {x t : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    |Bex M' Mt' x t - Bex M Mt x t| ≤
      4 / π * CHol μ Q K m * (ρ1 + ρ2) ^ (((m:ℝ) - 3) / ((m:ℝ) + 1)) := by
  have h := Bex_holder hM hMt hM' hMt' hm hρ0 hρ1 (add_le_add (dL1_le h1) (dL1_le h2)) hx ht
  rw [mul_assoc]; exact h

end PaperVerify.IM1

#print axioms PaperVerify.IM1.Kim_lip
#print axioms PaperVerify.IM1.Bex_holder
#print axioms PaperVerify.IM1.kernels_ii
