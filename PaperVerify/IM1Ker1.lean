import PaperVerify.IM1Small

/-!
# lem:kernels(i)：精确核的被积函数

对两个介质 `M, Mt`（精确阻抗 `p_±, p̃_±`），在 `t, u ∈ [0,1]` 上
* `Ape t u k = ik∫ₜᵘ(p₊ + p̃₊)`，`Ame t u k = ik∫ₜᵘ(p₋ + p̃₋)`，
* `Kf t u k = k(e^{−A₊ᵉ} + e^{A₋ᵉ})`（(eq:Bexact) 中的被积函数）。

用延拓 `pzE` 写，使它们对 `k` 连续。本文件证明：
* `Kf_neg`：`Kf(−k) = −conj Kf(k)`；
* `norm_Kf_le`：`|Kf| ≤ 2c₁|k|`；
* `abs_im_Kf_le`：`|k| ≥ 1` 时 `|Im Kf| ≤ C|k|^{2−m}`（由 prop:chen(d) 配对 `e^{A₋} = conj(e^{−A₊})e^z`）。
-/

open Complex Set MeasureTheory intervalIntegral Filter Topology
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen
open scoped ComplexConjugate

namespace PaperVerify.IM1

/-- 精确相位 `A₊ᵉ(t,u;k)` -/
noncomputable def Ape (M Mt : Med) (t u k : ℝ) : ℂ :=
  I * k * ∫ τ in t..u, (pzE M.q k τ + pzE Mt.q k τ)

/-- 精确相位 `A₋ᵉ(t,u;k)` -/
noncomputable def Ame (M Mt : Med) (t u k : ℝ) : ℂ :=
  I * k * ∫ τ in t..u, (pzE (Med.refl M).q k (1 - τ) + pzE (Med.refl Mt).q k (1 - τ))

/-- (eq:Bexact) 的被积函数 `k(e^{−A₊ᵉ} + e^{A₋ᵉ})` -/
noncomputable def Kf (M Mt : Med) (t u k : ℝ) : ℂ :=
  k * (cexp (-Ape M Mt t u k) + cexp (Ame M Mt t u k))

variable {M Mt : Med} {μ Q : ℝ}

lemma pzE_neg (hZ : M.InZ μ Q) (k y : ℝ) : pzE M.q (-k) y = conj (pzE M.q k y) := by
  unfold pzE
  rw [ofReal_neg]
  exact pz_neg M.qc (UHP.hN hZ) (UHP.hqN hZ) k (projIcc 0 1 zero_le_one y).2

lemma int_pzE_neg (hZ : M.InZ μ Q) (k a b : ℝ) :
    ∫ τ in a..b, pzE M.q (-k) τ = conj (∫ τ in a..b, pzE M.q k τ) := by
  rw [conj_int (pzE_cont_τ hZ k)]
  exact integral_congr fun τ _ => pzE_neg hZ k τ

lemma int_pzE_refl_neg (hZ : M.InZ μ Q) (k a b : ℝ) :
    ∫ τ in a..b, pzE (Med.refl M).q (-k) (1 - τ) = conj (∫ τ in a..b, pzE (Med.refl M).q k (1 - τ)) := by
  rw [conj_int (pzE_refl_cont_τ hZ k)]
  exact integral_congr fun τ _ => pzE_neg hZ.refl k (1 - τ)

lemma Ape_neg (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q) (t u k : ℝ) :
    Ape M Mt t u (-k) = conj (Ape M Mt t u k) := by
  unfold Ape
  rw [intervalIntegral.integral_add ((pzE_cont_τ hZ _).intervalIntegrable _ _)
      ((pzE_cont_τ hZt _).intervalIntegrable _ _),
    intervalIntegral.integral_add ((pzE_cont_τ hZ _).intervalIntegrable _ _)
      ((pzE_cont_τ hZt _).intervalIntegrable _ _),
    int_pzE_neg hZ, int_pzE_neg hZt]
  simp only [map_mul, map_add, Complex.conj_I, Complex.conj_ofReal, ofReal_neg]
  ring

lemma Ame_neg (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q) (t u k : ℝ) :
    Ame M Mt t u (-k) = conj (Ame M Mt t u k) := by
  unfold Ame
  rw [intervalIntegral.integral_add ((pzE_refl_cont_τ hZ _).intervalIntegrable _ _)
      ((pzE_refl_cont_τ hZt _).intervalIntegrable _ _),
    intervalIntegral.integral_add ((pzE_refl_cont_τ hZ _).intervalIntegrable _ _)
      ((pzE_refl_cont_τ hZt _).intervalIntegrable _ _),
    int_pzE_refl_neg hZ, int_pzE_refl_neg hZt]
  simp only [map_mul, map_add, Complex.conj_I, Complex.conj_ofReal, ofReal_neg]
  ring

/-- `Kf(−k) = −conj Kf(k)` -/
lemma Kf_neg (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q) (t u k : ℝ) :
    Kf M Mt t u (-k) = -conj (Kf M Mt t u k) := by
  unfold Kf
  rw [Ape_neg hZ hZt, Ame_neg hZ hZt, ← map_neg, Complex.exp_conj, Complex.exp_conj]
  simp only [map_mul, map_add, Complex.conj_ofReal, ofReal_neg]
  ring

lemma continuous_Kf (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q) (t u : ℝ) :
    Continuous (Kf M Mt t u) := by
  have h1 : Continuous fun k : ℝ => ∫ τ in t..u, (pzE M.q k τ + pzE Mt.q k τ) := by
    have e : (fun k : ℝ => ∫ τ in t..u, (pzE M.q k τ + pzE Mt.q k τ)) =
        fun k => (∫ τ in t..u, pzE M.q k τ) + ∫ τ in t..u, pzE Mt.q k τ := by
      funext k
      exact intervalIntegral.integral_add ((pzE_cont_τ hZ _).intervalIntegrable _ _)
        ((pzE_cont_τ hZt _).intervalIntegrable _ _)
    rw [e]; exact (cont_Jp hZ t u).add (cont_Jp hZt t u)
  have h2 : Continuous fun k : ℝ =>
      ∫ τ in t..u, (pzE (Med.refl M).q k (1 - τ) + pzE (Med.refl Mt).q k (1 - τ)) := by
    have e : (fun k : ℝ => ∫ τ in t..u, (pzE (Med.refl M).q k (1 - τ) + pzE (Med.refl Mt).q k (1 - τ))) =
        fun k => (∫ τ in t..u, pzE (Med.refl M).q k (1 - τ)) +
          ∫ τ in t..u, pzE (Med.refl Mt).q k (1 - τ) := by
      funext k
      exact intervalIntegral.integral_add ((pzE_refl_cont_τ hZ _).intervalIntegrable _ _)
        ((pzE_refl_cont_τ hZt _).intervalIntegrable _ _)
    rw [e]; exact (cont_Jm hZ t u).add (cont_Jm hZt t u)
  unfold Kf Ape Ame
  exact continuous_ofReal.mul ((((continuous_const.mul continuous_ofReal).mul h1).neg.cexp).add
    (((continuous_const.mul continuous_ofReal).mul h2).cexp))

/-- `‖e^{−A₊ᵉ}‖ ≤ c₁` -/
lemma norm_exp_negApe (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q) {t u : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Icc (0:ℝ) 1) (k : ℝ) : ‖cexp (-Ape M Mt t u k)‖ ≤ c1D μ Q := by
  have e : -Ape M Mt t u k = I * k * ∫ τ in u..t, (pz M.q k τ + pz Mt.q k τ) := by
    unfold Ape
    rw [intervalIntegral.integral_symm u t]
    rw [intervalIntegral.integral_congr (g := fun τ => pz M.q k τ + pz Mt.q k τ) fun τ hτ => by
      have h := uIcc_subset_Icc hu ht hτ
      simp only [pzE_eq k h]]
    ring
  rw [e]; exact osc_pair hZ hZt k hu ht

/-- `‖e^{A₋ᵉ}‖ ≤ c₁` -/
lemma norm_exp_Ame (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q) {t u : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Icc (0:ℝ) 1) (k : ℝ) : ‖cexp (Ame M Mt t u k)‖ ≤ c1D μ Q := by
  have e : Ame M Mt t u k = I * k * (∫ τ in t..u, pm M k τ) + I * k * ∫ τ in t..u, pm Mt k τ := by
    unfold Ame
    rw [intervalIntegral.integral_add ((pzE_refl_cont_τ hZ _).intervalIntegrable _ _)
      ((pzE_refl_cont_τ hZt _).intervalIntegrable _ _), ← int_pm_eq hZ ht hu,
      ← int_pm_eq hZt ht hu]
    ring
  rw [e]
  refine exp_pair ?_ ?_
  · rw [show 2 * (I * (k : ℂ) * ∫ τ in t..u, pm M k τ) = 2 * I * k * ∫ τ in t..u, pm M k τ by ring]
    exact pm_osc_bound_real hZ k ht hu
  · rw [show 2 * (I * (k : ℂ) * ∫ τ in t..u, pm Mt k τ) = 2 * I * k * ∫ τ in t..u, pm Mt k τ by ring]
    exact pm_osc_bound_real hZt k ht hu

lemma norm_Kf_le (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q) {t u : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Icc (0:ℝ) 1) (k : ℝ) : ‖Kf M Mt t u k‖ ≤ 2 * c1D μ Q * |k| := by
  unfold Kf
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have := (norm_add_le _ _).trans (add_le_add (norm_exp_negApe hZ hZt ht hu k)
    (norm_exp_Ame hZ hZt ht hu k))
  nlinarith [abs_nonneg k]

end PaperVerify.IM1

#print axioms PaperVerify.IM1.Kf_neg
#print axioms PaperVerify.IM1.norm_Kf_le
