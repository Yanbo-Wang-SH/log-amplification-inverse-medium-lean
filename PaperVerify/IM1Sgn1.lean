import PaperVerify.TsExist9
import Mathlib.Basic.Real.Sign

/-!
# IM1：prop:lower 中带 `sgn k` 的 `ε★`（一）：有界可测数据的线性化系统

论文 prop:lower 的扰动 `ε★(k) = iδ sgn(k) P(0,k)/|P(0,k)|` 在 `k = 0` 处间断，而 `Bao.LinSol`
要求解关于 `(x,k)` 联合连续。这里对有界可测数据 `e`（`DataOK`）引入线性化截断系统 (eq:lin)
的解 `LinSolM`：只要求每个 `k` 下 `v₊, v₋` 关于 `x` 连续，`q̇` 连续（`LinSol` 的每个解都满足这些）。

* `ii_of_bdd`、`ii_mul`、`cont_param`、`integrableOn_meas`：有界可测函数的积分工具；
* `v_plusM`、`v_minusM`、`int_diff_gen`、`rep_gen`、`rep_linM`：表示公式 (eq:replin)；
* `data_boundM`、`stab_of_rep`、`stab_linM`：`‖𝓛ε‖_∞ ≤ Λ N_K(ε)`；
* `rep_sub`、`stab_diff`、`qd_unique`：线性性、两个解之差的估计、`q̇` 的唯一性；
* `linSolM_exists`：解的存在；
* `estarS`：论文原式的 `ε★`，`norm_estarS`（`k ≠ 0` 时 `|ε★| = δ`）、`estarS_symm`、`Nk_diff_le`；
* `l2_sub_le`、`lower_transfer`：把 `Bao.thm_lower` 的下界转移到 `ε★` 上。
-/

open MeasureTheory Set Filter Topology Complex intervalIntegral
open scoped Real

namespace PaperVerify.Bao

variable {k0 : ℝ}

/-- 有界可测的数据 -/
structure DataOK (e : ℝ → ℂ) : Prop where
  meas : Measurable e
  bdd : ∃ C, ∀ k, ‖e k‖ ≤ C

lemma DataOK.sub {e e' : ℝ → ℂ} (he : DataOK e) (he' : DataOK e') : DataOK fun k => e k - e' k := by
  obtain ⟨C, hC⟩ := he.bdd
  obtain ⟨C', hC'⟩ := he'.bdd
  exact ⟨he.meas.sub he'.meas, C + C', fun k => (norm_sub_le _ _).trans (add_le_add (hC k) (hC' k))⟩

lemma DataOK.of_cont {e : ℝ → ℂ} (he : Continuous e) {C : ℝ} (hC : ∀ k, ‖e k‖ ≤ C) : DataOK e :=
  ⟨he.measurable, C, hC⟩

lemma ii_of_bdd {F : Type*} [NormedAddCommGroup F] {f : ℝ → F} (hf : AEStronglyMeasurable f volume)
    {a b C : ℝ} (hb : ∀ k ∈ uIcc a b, ‖f k‖ ≤ C) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := C)
    ((measure_mono uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top).ne hf ?_
  exact (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun k hk => hb k (uIoc_subset_uIcc hk))

lemma ii_mul {e : ℝ → ℂ} (he : DataOK e) {g : ℝ → ℂ} (hg : Continuous g) (a b : ℝ) :
    IntervalIntegrable (fun k => e k * g k) volume a b := by
  obtain ⟨C, hC⟩ := he.bdd
  obtain ⟨D, hD⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn hg.continuousOn
  exact ii_of_bdd (C := C * D) (he.meas.mul hg.measurable).aestronglyMeasurable fun k hk => by
    show ‖e k * g k‖ ≤ C * D
    rw [norm_mul]; exact mul_le_mul (hC k) (hD k hk) (norm_nonneg _) ((norm_nonneg _).trans (hC k))

lemma ii_nw {e : ℝ → ℂ} (he : DataOK e) (a b : ℝ) :
    IntervalIntegrable (fun k => ‖e k‖ * (1 / max 1 |k|)) volume a b := by
  obtain ⟨C, hC⟩ := he.bdd
  refine ii_of_bdd (C := C) (he.meas.norm.mul cont_w.measurable).aestronglyMeasurable fun k _ => ?_
  have hm : 0 < max 1 |k| := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hw : 1 / max 1 |k| ≤ 1 := by rw [div_le_one hm]; exact le_max_left _ _
  have hw0 : 0 ≤ 1 / max 1 |k| := by positivity
  show ‖‖e k‖ * (1 / max 1 |k|)‖ ≤ C
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg hw0]
  calc ‖e k‖ * (1 / max 1 |k|) ≤ C * 1 :=
        mul_le_mul (hC k) hw hw0 ((norm_nonneg _).trans (hC k))
    _ = C := mul_one C

lemma cont_param {e : ℝ → ℂ} (he : DataOK e) {G : ℝ → ℝ → ℂ} (hG : Continuous (Function.uncurry G))
    (a b : ℝ) : Continuous fun x => ∫ k in a..b, e k * G x k := by
  obtain ⟨C, hC⟩ := he.bdd
  rw [continuous_iff_continuousAt]; intro x0
  obtain ⟨D, hD⟩ := (isCompact_Icc.prod isCompact_uIcc :
    IsCompact (Icc (x0 - 1) (x0 + 1) ×ˢ uIcc a b)).exists_bound_of_continuousOn hG.continuousOn
  have hG1 : ∀ x, Continuous fun k => G x k := fun x =>
    hG.comp (continuous_const.prodMk continuous_id)
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => C * D) ?_ ?_
    intervalIntegrable_const ?_
  · exact Eventually.of_forall fun x => (he.meas.mul (hG1 x).measurable).aestronglyMeasurable
  · filter_upwards [Icc_mem_nhds (by linarith : x0 - 1 < x0) (by linarith : x0 < x0 + 1)] with x hx
    refine ae_of_all _ fun k hk => ?_
    rw [norm_mul]
    exact mul_le_mul (hC k) (hD (x, k) ⟨hx, uIoc_subset_uIcc hk⟩) (norm_nonneg _)
      ((norm_nonneg _).trans (hC k))
  · exact ae_of_all _ fun k _ =>
      (continuous_const.mul (hG.comp (continuous_id.prodMk continuous_const))).continuousAt

lemma integrableOn_meas {e : ℝ → ℂ} (he : DataOK e) {G : ℝ → ℝ → ℂ} (hG : Continuous (Function.uncurry G))
    (a b c d : ℝ) :
    IntegrableOn (Function.uncurry fun (s k : ℝ) => e k * G s k) (uIoc a b ×ˢ uIoc c d) := by
  obtain ⟨C, hC⟩ := he.bdd
  have hK : IsCompact (uIcc a b ×ˢ uIcc c d) := isCompact_uIcc.prod isCompact_uIcc
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
  have hsub : uIoc a b ×ˢ uIoc c d ⊆ uIcc a b ×ˢ uIcc c d := prod_mono uIoc_subset_uIcc uIoc_subset_uIcc
  have hmeas : Measurable (Function.uncurry fun (s k : ℝ) => e k * G s k) :=
    (he.meas.comp measurable_snd).mul hG.measurable
  refine Measure.integrableOn_of_bounded (M := C * D) ((measure_mono hsub).trans_lt hK.measure_lt_top).ne
    hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' (measurableSet_uIoc.prod measurableSet_uIoc)).2 (ae_of_all _ fun p hp => ?_)
  show ‖e p.2 * G p.1 p.2‖ ≤ C * D
  rw [norm_mul]
  exact mul_le_mul (hC _) (hD p (hsub hp)) (norm_nonneg _) ((norm_nonneg _).trans (hC 0))

/-- 线性化截断系统 (eq:lin) 对一般（有界可测）数据 `e` 的解：`v₊(·,k)`、`v₋(·,k)` 关于 `x`
连续，`q̇` 连续 -/
structure LinSolM (M : TS k0) (e : ℝ → ℂ) where
  v : ℝ → ℝ → ℂ
  vm : ℝ → ℝ → ℂ
  qd : ℝ → ℝ
  cv : ∀ k, Continuous fun s => v s k
  cvm : ∀ k, Continuous fun s => vm s k
  cqd : Continuous qd
  ode : ∀ k x, x ∈ Ioo (0:ℝ) 1 →
    HasDerivAt (fun x => v x k) (I * k * qd x - I * k * (M.p x k + M.p x k) * v x k) x
  odem : ∀ k x, x ∈ Ioo (0:ℝ) 1 →
    HasDerivAt (fun x => vm x k) (-(I * k * qd x) + I * k * (M.pm x k + M.pm x k) * vm x k) x
  init : ∀ k, v 0 k = e k
  initm : ∀ k, vm 0 k = 0
  trace : ∀ x ∈ Icc (0:ℝ) 1, ((qd x / (1 + M.q x) : ℝ) : ℂ) =
    2 / π * ∫ s in (0:ℝ)..x, ∫ k in -k0..k0, (v s k - vm s k)

/-- `LinSol` 的解都是 `LinSolM` 的解 -/
def LinSol.toM {M : TS k0} {e : ℝ → ℂ} (L : LinSol M e) : LinSolM M e :=
  ⟨L.v, L.vm, L.qd, fun _ => L.cv.comp (continuous_id.prodMk continuous_const),
    fun _ => L.cvm.comp (continuous_id.prodMk continuous_const), L.cqd, L.ode, L.odem, L.init,
    L.initm, L.trace⟩

/-- 表示公式 (eq:replin) 作为关于 `q̇` 的方程 -/
def RepEq (M : TS k0) (e : ℝ → ℂ) (w : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc (0:ℝ) 1, ((w x / (1 + M.q x) : ℝ) : ℂ) =
    2 / π * EdE M M e x + 2 * I / π * ∫ s in (0:ℝ)..x, ∫ t in (0:ℝ)..s, (w t : ℂ) * Kker M M s t

section gen

variable (M : TS k0) {e : ℝ → ℂ}

lemma int_diff_gen (he : DataOK e) {qd : ℝ → ℝ} (hqd : Continuous qd) {v vm : ℝ → ℂ} {s : ℝ}
    (hu : ∀ k, v k = e k * cexp (-Ap M M 0 s k) + I * k * ∫ t in (0:ℝ)..s, (qd t : ℂ) * cexp (-Ap M M t s k))
    (hv : ∀ k, vm k = -(I * k * ∫ t in (0:ℝ)..s, (qd t : ℂ) * cexp (Am M M t s k))) :
    ∫ k in -k0..k0, (v k - vm k) =
      (∫ k in -k0..k0, e k * cexp (-Ap M M 0 s k)) +
        I * ∫ t in (0:ℝ)..s, (qd t : ℂ) * Kker M M s t := by
  have hG : Continuous (Function.uncurry fun (t k : ℝ) =>
      I * (k : ℂ) * ((qd t : ℂ) * (cexp (-Ap M M t s k) + cexp (Am M M t s k)))) := by
    have h1 := cont_Ap_t M M s
    have h2 := cont_Am_t M M s
    exact (continuous_const.mul (continuous_ofReal.comp continuous_snd)).mul
      ((continuous_ofReal.comp (hqd.comp continuous_fst)).mul
        ((Complex.continuous_exp.comp h1.neg).add (Complex.continuous_exp.comp h2)))
  have hpt : ∀ k, v k - vm k =
      e k * cexp (-Ap M M 0 s k) +
        ∫ t in (0:ℝ)..s, I * (k : ℂ) * ((qd t : ℂ) * (cexp (-Ap M M t s k) + cexp (Am M M t s k))) := by
    intro k
    have hu := hu k
    have hv := hv k
    have hi1 : IntervalIntegrable (fun t => (qd t : ℂ) * cexp (-Ap M M t s k)) volume 0 s :=
      ((continuous_ofReal.comp hqd).mul (Complex.continuous_exp.comp
        ((cont_Ap_t M M s).comp (continuous_id.prodMk continuous_const)).neg)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t => (qd t : ℂ) * cexp (Am M M t s k)) volume 0 s :=
      ((continuous_ofReal.comp hqd).mul (Complex.continuous_exp.comp
        ((cont_Am_t M M s).comp (continuous_id.prodMk continuous_const)))).intervalIntegrable _ _
    have : ∫ t in (0:ℝ)..s, I * (k : ℂ) * ((qd t : ℂ) * (cexp (-Ap M M t s k) + cexp (Am M M t s k))) =
        I * k * (∫ t in (0:ℝ)..s, (qd t : ℂ) * cexp (-Ap M M t s k)) +
          I * k * ∫ t in (0:ℝ)..s, (qd t : ℂ) * cexp (Am M M t s k) := by
      rw [← mul_add, ← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_const_mul]
      congr 1; funext t; ring
    rw [this]
    linear_combination hu - hv
  rw [intervalIntegral.integral_congr (g := fun k => e k * cexp (-Ap M M 0 s k) +
      ∫ t in (0:ℝ)..s, I * (k : ℂ) * ((qd t : ℂ) * (cexp (-Ap M M t s k) + cexp (Am M M t s k))))
      (fun k _ => hpt k)]
  have hA : IntervalIntegrable (fun (k : ℝ) => e k * cexp (-Ap M M 0 s k)) volume (-k0) k0 :=
    ii_mul he (Complex.continuous_exp.comp (cont_Ap_comp M M continuous_const continuous_const continuous_id).neg) _ _
  have hB : Continuous fun (k : ℝ) => ∫ t in (0:ℝ)..s,
      I * (k : ℂ) * ((qd t : ℂ) * (cexp (-Ap M M t s k) + cexp (Am M M t s k))) := by
    have h1 : Continuous fun w : ℝ × ℝ => Ap M M w.2 s w.1 :=
      cont_Ap_comp M M continuous_snd continuous_const continuous_fst
    have h2 : Continuous fun w : ℝ × ℝ => Am M M w.2 s w.1 :=
      cont_Am_comp M M continuous_snd continuous_const continuous_fst
    have hG' : Continuous fun w : ℝ × ℝ =>
        I * (w.1 : ℂ) * ((qd w.2 : ℂ) * (cexp (-Ap M M w.2 s w.1) + cexp (Am M M w.2 s w.1))) :=
      (continuous_const.mul (continuous_ofReal.comp continuous_fst)).mul
        ((continuous_ofReal.comp (hqd.comp continuous_snd)).mul
          ((Complex.continuous_exp.comp h1.neg).add (Complex.continuous_exp.comp h2)))
    exact continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hG' 0 s
  rw [intervalIntegral.integral_add hA (hB.intervalIntegrable _ _)]
  congr 1
  rw [← intervalIntegral_intervalIntegral_swap (integrableOn_of_cont hG _ _ _ _),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [Kker]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  congr 1; funext k; ring

theorem rep_gen (he : DataOK e) {qd : ℝ → ℝ} (hqd : Continuous qd) {V Vm : ℝ → ℝ → ℂ}
    (hu : ∀ s ∈ Icc (0:ℝ) 1, ∀ k, V s k =
      e k * cexp (-Ap M M 0 s k) + I * k * ∫ t in (0:ℝ)..s, (qd t : ℂ) * cexp (-Ap M M t s k))
    (hv : ∀ s ∈ Icc (0:ℝ) 1, ∀ k, Vm s k = -(I * k * ∫ t in (0:ℝ)..s, (qd t : ℂ) * cexp (Am M M t s k)))
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    2 / π * (∫ s in (0:ℝ)..x, ∫ k in -k0..k0, (V s k - Vm s k)) =
      2 / π * EdE M M e x + 2 * I / π * ∫ s in (0:ℝ)..x, ∫ t in (0:ℝ)..s, (qd t : ℂ) * Kker M M s t := by
  have hsub : ∀ s ∈ uIcc (0:ℝ) x, s ∈ Icc (0:ℝ) 1 := fun s hs => by
    rw [uIcc_of_le hx.1] at hs; exact ⟨hs.1, hs.2.trans hx.2⟩
  rw [intervalIntegral.integral_congr (fun s hs => int_diff_gen M he hqd (hu s (hsub s hs)) (hv s (hsub s hs)))]
  have hA : Continuous fun s => ∫ k in -k0..k0, e k * cexp (-Ap M M 0 s k) :=
    cont_param he (G := fun s k => cexp (-Ap M M 0 s k))
      (Complex.continuous_exp.comp (cont_Ap_0 M M).neg) _ _
  have hB : Continuous fun s => ∫ t in (0:ℝ)..s, (qd t : ℂ) * Kker M M s t := by
    have hK : Continuous (Function.uncurry fun s t => (qd t : ℂ) * Kker M M s t) := by
      have : Continuous (Function.uncurry fun (z : ℝ × ℝ) (k : ℝ) =>
          (k : ℂ) * (cexp (-Ap M M z.2 z.1 k) + cexp (Am M M z.2 z.1 k))) := by
        have h1 : Continuous fun w : (ℝ × ℝ) × ℝ => Ap M M w.1.2 w.1.1 w.2 :=
          cont_Ap_comp M M (continuous_snd.comp continuous_fst) (continuous_fst.comp continuous_fst)
            continuous_snd
        have h2 : Continuous fun w : (ℝ × ℝ) × ℝ => Am M M w.1.2 w.1.1 w.2 :=
          cont_Am_comp M M (continuous_snd.comp continuous_fst) (continuous_fst.comp continuous_fst)
            continuous_snd
        exact (continuous_ofReal.comp continuous_snd).mul
          ((Complex.continuous_exp.comp h1.neg).add (Complex.continuous_exp.comp h2))
      have hKc : Continuous fun z : ℝ × ℝ => Kker M M z.1 z.2 :=
        continuous_parametric_intervalIntegral_of_continuous' (μ := volume) this _ _
      exact (continuous_ofReal.comp (hqd.comp continuous_snd)).mul hKc
    exact continuous_parametric_intervalIntegral_of_continuous (μ := volume) (a₀ := 0) hK continuous_id
  rw [intervalIntegral.integral_add (f := fun s => ∫ k in -k0..k0, e k * cexp (-Ap M M 0 s k))
    (g := fun s => I * ∫ t in (0:ℝ)..s, (qd t : ℂ) * Kker M M s t) (hA.intervalIntegrable _ _)
    ((continuous_const.mul hB).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  have hswap : ∫ s in (0:ℝ)..x, ∫ k in -k0..k0, e k * cexp (-Ap M M 0 s k) = EdE M M e x := by
    unfold EdE
    rw [intervalIntegral_intervalIntegral_swap (integrableOn_meas he (G := fun s k => cexp (-Ap M M 0 s k))
      (Complex.continuous_exp.comp (cont_Ap_0 M M).neg) _ _ _ _)]
    refine intervalIntegral.integral_congr fun k _ => ?_
    exact intervalIntegral.integral_const_mul _ _
  rw [hswap]
  ring
end gen

section sol

variable {M : TS k0} {e : ℝ → ℂ} (L : LinSolM M e)

theorem v_plusM (k : ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    L.v s k = e k * cexp (-Ap M M 0 s k) +
      I * k * ∫ t in (0:ℝ)..s, (L.qd t : ℂ) * cexp (-Ap M M t s k) := by
  set A : ℝ → ℂ := fun s => Ap M M 0 s k with hA
  have hAc : Continuous A := continuous_iff_continuousAt.2 fun s => (hasDerivAt_Ap0 M M k s).continuousAt
  have hgc : Continuous fun t => (L.qd t : ℂ) * cexp (A t) :=
    (continuous_ofReal.comp L.cqd).mul (Complex.continuous_exp.comp hAc)
  set F : ℝ → ℂ := fun s => L.v s k * cexp (A s) - I * k * ∫ t in (0:ℝ)..s, (L.qd t : ℂ) * cexp (A t)
  have hvk : Continuous fun s => L.v s k := L.cv k
  have hFc : Continuous F :=
    (hvk.mul (Complex.continuous_exp.comp hAc)).sub
      (continuous_const.mul (continuous_primitive (fun a b => hgc.intervalIntegrable a b) 0))
  have hF' : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt F 0 x := by
    intro x hx
    have h1 := HasDerivAt.mul (L.ode k x hx) (HasDerivAt.cexp (hasDerivAt_Ap0 M M k x))
    have h2 := HasDerivAt.const_mul (I * (k : ℂ)) (hgc.integral_hasStrictDerivAt 0 x).hasDerivAt
    refine (HasDerivAt.sub h1 h2).congr_deriv ?_
    simp only [A]; ring
  have hF0 : F s = F 0 := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hFc.continuousOn
      (fun x hx => hF' x ⟨hx.1, lt_of_lt_of_le hx.2 hs.2⟩) intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at this
    exact (sub_eq_zero.1 this.symm)
  have hFv : F 0 = e k := by
    simp only [F, A, Ap_zero, Complex.exp_zero, mul_one, intervalIntegral.integral_same, mul_zero,
      sub_zero, L.init]
  rw [hFv] at hF0
  simp only [F] at hF0
  have hE : ∀ t, cexp (A t) * cexp (-A s) = cexp (-Ap M M t s k) := fun t => by
    rw [← Complex.exp_add]; congr 1; simp only [A]; rw [Ap_split M M k t s]; ring
  have h1 : L.v s k * cexp (A s) = e k + I * k * ∫ t in (0:ℝ)..s, (L.qd t : ℂ) * cexp (A t) := by
    linear_combination hF0
  have key : L.v s k = (e k + I * k * ∫ t in (0:ℝ)..s, (L.qd t : ℂ) * cexp (A t)) * cexp (-A s) := by
    rw [← h1, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hint : (∫ t in (0:ℝ)..s, (L.qd t : ℂ) * cexp (A t)) * cexp (-A s) =
      ∫ t in (0:ℝ)..s, (L.qd t : ℂ) * cexp (-Ap M M t s k) := by
    rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr fun t _ => by
      show (L.qd t : ℂ) * cexp (A t) * cexp (-A s) = _
      rw [mul_assoc, hE]
  rw [key]
  calc (e k + I * k * ∫ t in (0:ℝ)..s, (L.qd t : ℂ) * cexp (A t)) * cexp (-A s)
      = e k * cexp (-A s) + I * k * ((∫ t in (0:ℝ)..s, (L.qd t : ℂ) * cexp (A t)) * cexp (-A s)) := by ring
    _ = _ := by rw [hint]

theorem v_minusM (k : ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    L.vm s k = -(I * k * ∫ t in (0:ℝ)..s, (L.qd t : ℂ) * cexp (Am M M t s k)) := by
  set A : ℝ → ℂ := fun s => Am M M 0 s k with hA
  have hAc : Continuous A := continuous_iff_continuousAt.2 fun s => (hasDerivAt_Am0 M M k s).continuousAt
  have hgc : Continuous fun t => (L.qd t : ℂ) * cexp (-A t) :=
    (continuous_ofReal.comp L.cqd).mul (Complex.continuous_exp.comp hAc.neg)
  set F : ℝ → ℂ := fun s => L.vm s k * cexp (-A s) + I * k * ∫ t in (0:ℝ)..s, (L.qd t : ℂ) * cexp (-A t)
  have hvk : Continuous fun s => L.vm s k := L.cvm k
  have hFc : Continuous F :=
    (hvk.mul (Complex.continuous_exp.comp hAc.neg)).add
      (continuous_const.mul (continuous_primitive (fun a b => hgc.intervalIntegrable a b) 0))
  have hF' : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt F 0 x := by
    intro x hx
    have h1 := HasDerivAt.mul (L.odem k x hx) (HasDerivAt.cexp (HasDerivAt.neg (hasDerivAt_Am0 M M k x)))
    have h2 := HasDerivAt.const_mul (I * (k : ℂ)) (hgc.integral_hasStrictDerivAt 0 x).hasDerivAt
    refine (HasDerivAt.add h1 h2).congr_deriv ?_
    simp only [A, Pi.neg_apply]; ring
  have hF0 : F s = F 0 := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hFc.continuousOn
      (fun x hx => hF' x ⟨hx.1, lt_of_lt_of_le hx.2 hs.2⟩) intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at this
    exact (sub_eq_zero.1 this.symm)
  have hFv : F 0 = 0 := by
    simp only [F, A, Am_zero, neg_zero, Complex.exp_zero, mul_one, intervalIntegral.integral_same,
      mul_zero, add_zero, L.initm]
  rw [hFv] at hF0
  simp only [F] at hF0
  have hE : ∀ t, cexp (-A t) * cexp (A s) = cexp (Am M M t s k) := fun t => by
    rw [← Complex.exp_add]; congr 1; simp only [A]; rw [Am_split M M k t s]; ring
  have h1 : L.vm s k * cexp (-A s) = -(I * k * ∫ t in (0:ℝ)..s, (L.qd t : ℂ) * cexp (-A t)) := by
    linear_combination hF0
  have key : L.vm s k = -(I * k * ∫ t in (0:ℝ)..s, (L.qd t : ℂ) * cexp (-A t)) * cexp (A s) := by
    rw [← h1, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hint : (∫ t in (0:ℝ)..s, (L.qd t : ℂ) * cexp (-A t)) * cexp (A s) =
      ∫ t in (0:ℝ)..s, (L.qd t : ℂ) * cexp (Am M M t s k) := by
    rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr fun t _ => by
      show (L.qd t : ℂ) * cexp (-A t) * cexp (A s) = _
      rw [mul_assoc, hE]
  rw [key]
  calc -(I * k * ∫ t in (0:ℝ)..s, (L.qd t : ℂ) * cexp (-A t)) * cexp (A s)
      = -(I * k * ((∫ t in (0:ℝ)..s, (L.qd t : ℂ) * cexp (-A t)) * cexp (A s))) := by ring
    _ = _ := by rw [hint]

/-- **(eq:replin)** for `LinSolM` -/
theorem rep_linM (he : DataOK e) : RepEq M e L.qd := fun x hx => by
  rw [L.trace x hx]
  exact rep_gen M he L.cqd (fun s hs k => v_plusM L k hs) (fun s hs k => v_minusM L k hs) hx

end sol

lemma int_even' {g : ℝ → ℝ} (hg : ∀ a b, IntervalIntegrable g volume a b) (he : ∀ k, g (-k) = g k)
    (a : ℝ) : ∫ k in -a..a, g k = 2 * ∫ k in (0:ℝ)..a, g k := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hg _ _) (hg _ _)]
  have h2 := intervalIntegral.integral_comp_neg (a := 0) (b := a) g
  simp only [neg_zero, he] at h2
  rw [← h2]; ring

/-- the data term for a bounded measurable symmetric perturbation -/
theorem data_boundM {M Mt : TS k0} {b B c1 c2 : ℝ} (hM : ChenBd M b B c1 c2) (hMt : ChenBd Mt b B c1 c2)
    (hb : 0 < b) (hc2 : 0 ≤ c2) (hk0 : 0 ≤ k0) {e : ℝ → ℂ} (he : DataOK e)
    (hes : ∀ k, e (-k) = (starRingEnd ℂ) (e k)) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖EdE M Mt e x‖ ≤ 2 * (Cosc b c1 c2 * Nk e k0) := by
  set g : ℝ → ℝ := fun k => Cosc b c1 c2 * (‖e k‖ * (1 / max 1 |k|))
  have hgi : ∀ a b, IntervalIntegrable g volume a b := fun a b => (ii_nw he a b).const_mul _
  have hge : ∀ k, g (-k) = g k := fun k => by simp only [g, hes, Complex.norm_conj, abs_neg]
  have h1 : ‖EdE M Mt e x‖ ≤ ∫ k in -k0..k0, g k := by
    unfold EdE
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Eventually.of_forall fun k hk => ?_) (hgi _ _)
    have hkI : k ∈ Icc (-k0) k0 := ⟨hk.1.le, hk.2⟩
    rw [norm_mul]
    have := osc_bound M Mt hM hMt hb hc2 hx hkI
    simp only [g]
    nlinarith [norm_nonneg (e k)]
  rw [int_even' hgi hge, intervalIntegral.integral_const_mul] at h1
  exact h1

section stab

variable {M : TS k0} {e : ℝ → ℂ}

/-- `‖𝓛_{k₀} ε‖_∞ ≤ Λ N_{k₀}(ε)` -/
theorem stab_of_rep {b B c1 c2 c5 n2 : ℝ} {m : ℕ} (hM : ChenBd M b B c1 c2) (hS : Symm M)
    (hC : Close M m c5) (hm : 4 ≤ m) (hk0 : 1 ≤ k0) (hc5 : 0 ≤ c5) (hb : 0 < b) (hc2 : 0 ≤ c2)
    (hn : ∀ x ∈ Icc (0:ℝ) 1, 1 + M.q x ≤ n2) (he : DataOK e)
    (hes : ∀ k, e (-k) = (starRingEnd ℂ) (e k)) {w : ℝ → ℝ} (hw : Continuous w)
    (hrep : RepEq M e w) :
    ∀ x ∈ Icc (0:ℝ) 1, |w x| ≤ Lam b c1 c2 c5 n2 * Nk e k0 := by
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hn2 : 0 ≤ n2 := ((M.pos 0 h01).le).trans (hn 0 h01)
  have hc1 : 0 ≤ c1 := le_trans (norm_nonneg _)
    (norm_exp_negAp M M hM hM h01 h01 (k := 0) ⟨by linarith, by linarith⟩)
  have hCo : 0 ≤ Cosc b c1 c2 := by unfold Cosc; positivity
  have hCK : 0 ≤ CK c1 c5 := by unfold CK; positivity
  have hN : 0 ≤ Nk e k0 := intervalIntegral.integral_nonneg (by linarith) fun k _ => by positivity
  have hpi : (0:ℝ) < 2 / π := by positivity
  set α := n2 * (2 / π) * (2 * (Cosc b c1 c2 * Nk e k0))
  set β := n2 * (2 / π) * CK c1 c5
  have key : ∀ x ∈ Icc (0:ℝ) 1, |w x| ≤ α + β * ∫ t in (0:ℝ)..x, |w t| := by
    intro x hx
    have hr := congrArg norm (hrep x hx)
    rw [Complex.norm_real, Real.norm_eq_abs] at hr
    have e1 : ‖(2:ℂ) / (π:ℂ)‖ = 2 / π := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]; simp
    have e2 : ‖(2:ℂ) * I / (π:ℂ)‖ = 2 / π := by
      rw [norm_div, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]; simp
    have hlog : |w x / (1 + M.q x)| ≤ 2 / π * (2 * (Cosc b c1 c2 * Nk e k0)) +
          2 / π * (CK c1 c5 * ∫ t in (0:ℝ)..x, |w t|) := by
      rw [hr]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, e1, e2]
      exact add_le_add (mul_le_mul_of_nonneg_left (data_boundM hM hM hb hc2 (by linarith) he hes hx) hpi.le)
        (mul_le_mul_of_nonneg_left (kterm_boundF hM hM hS hS hC hC hm hk0 hc5 hw hx) hpi.le)
    have hp := M.pos x hx
    have hq : |w x| ≤ n2 * |w x / (1 + M.q x)| := by
      rw [abs_div, abs_of_pos hp, mul_div_assoc', le_div_iff₀ hp]
      have := mul_le_mul_of_nonneg_left (hn x hx) (abs_nonneg (w x))
      linarith
    calc |w x| ≤ n2 * |w x / (1 + M.q x)| := hq
      _ ≤ n2 * (2 / π * (2 * (Cosc b c1 c2 * Nk e k0)) +
          2 / π * (CK c1 c5 * ∫ t in (0:ℝ)..x, |w t|)) := mul_le_mul_of_nonneg_left hlog hn2
      _ = α + β * ∫ t in (0:ℝ)..x, |w t| := by simp only [α, β]; ring
  have hα : 0 ≤ α := by positivity
  have hβ : 0 ≤ β := by positivity
  intro x hx
  have := gronwall01 hw.abs hα hβ key x hx
  have hexp : Real.exp (β * x) ≤ Real.exp β := Real.exp_le_exp.2 (by nlinarith [hx.2, hx.1])
  calc |w x| ≤ α * Real.exp (β * x) := this
    _ ≤ α * Real.exp β := mul_le_mul_of_nonneg_left hexp hα
    _ = Lam b c1 c2 c5 n2 * Nk e k0 := by simp only [α, β, Lam]; ring
theorem stab_linM {b B c1 c2 c5 n2 : ℝ} {m : ℕ} (hM : ChenBd M b B c1 c2) (hS : Symm M)
    (hC : Close M m c5) (hm : 4 ≤ m) (hk0 : 1 ≤ k0) (hc5 : 0 ≤ c5) (hb : 0 < b) (hc2 : 0 ≤ c2)
    (hn : ∀ x ∈ Icc (0:ℝ) 1, 1 + M.q x ≤ n2) (he : DataOK e)
    (hes : ∀ k, e (-k) = (starRingEnd ℂ) (e k)) (L : LinSolM M e) :
    ∀ x ∈ Icc (0:ℝ) 1, |L.qd x| ≤ Lam b c1 c2 c5 n2 * Nk e k0 :=
  stab_of_rep hM hS hC hm hk0 hc5 hb hc2 hn he hes L.cqd (rep_linM L he)

end stab

lemma cont_kin (M : TS k0) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun s => ∫ t in (0:ℝ)..s, (f t : ℂ) * Kker M M s t := by
  have hK : Continuous (Function.uncurry fun s t => (f t : ℂ) * Kker M M s t) :=
    (continuous_ofReal.comp (hf.comp continuous_snd)).mul (Chen.Lin.cont_Kker M)
  exact continuous_parametric_intervalIntegral_of_continuous (μ := volume) (a₀ := 0) hK continuous_id

lemma EdE_Jx (M : TS k0) (e : ℝ → ℂ) (x : ℝ) : EdE M M e x = ∫ k in -k0..k0, e k * Jx M M x k := rfl

lemma EdE_sub (M : TS k0) {e e' : ℝ → ℂ} (he : DataOK e) (he' : DataOK e') (x : ℝ) :
    EdE M M (fun k => e k - e' k) x = EdE M M e x - EdE M M e' x := by
  rw [EdE_Jx, EdE_Jx, EdE_Jx, ← intervalIntegral.integral_sub (ii_mul he (cont_Jx M M x) _ _)
    (ii_mul he' (cont_Jx M M x) _ _)]
  exact intervalIntegral.integral_congr fun k _ => by ring

set_option maxHeartbeats 1000000 in
/-- linearity of (eq:replin) -/
lemma rep_sub {M : TS k0} {e e' : ℝ → ℂ} (he : DataOK e) (he' : DataOK e') {w w' : ℝ → ℝ}
    (hw : Continuous w) (hw' : Continuous w') (h : RepEq M e w) (h' : RepEq M e' w') :
    RepEq M (fun k => e k - e' k) (fun x => w x - w' x) := by
  intro x hx
  show (((w x - w' x) / (1 + M.q x) : ℝ) : ℂ) = 2 / π * EdE M M (fun k => e k - e' k) x +
    2 * I / π * ∫ s in (0:ℝ)..x, ∫ t in (0:ℝ)..s, ((w t - w' t : ℝ) : ℂ) * Kker M M s t
  have hin : ∀ s, ∫ t in (0:ℝ)..s, ((w t - w' t : ℝ) : ℂ) * Kker M M s t =
      (∫ t in (0:ℝ)..s, (w t : ℂ) * Kker M M s t) - ∫ t in (0:ℝ)..s, (w' t : ℂ) * Kker M M s t := by
    intro s
    have hK : Continuous fun t => Kker M M s t :=
      Continuous.uncurry_left (f := fun s t => Kker M M s t) s (Chen.Lin.cont_Kker M)
    have i1 : IntervalIntegrable (fun t => (w t : ℂ) * Kker M M s t) volume 0 s :=
      ((continuous_ofReal.comp hw).mul hK).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun t => (w' t : ℂ) * Kker M M s t) volume 0 s :=
      ((continuous_ofReal.comp hw').mul hK).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub i1 i2]
    exact intervalIntegral.integral_congr fun t _ => by push_cast; ring
  have hout : ∫ s in (0:ℝ)..x, ∫ t in (0:ℝ)..s, ((w t - w' t : ℝ) : ℂ) * Kker M M s t =
      (∫ s in (0:ℝ)..x, ∫ t in (0:ℝ)..s, (w t : ℂ) * Kker M M s t) -
        ∫ s in (0:ℝ)..x, ∫ t in (0:ℝ)..s, (w' t : ℂ) * Kker M M s t := by
    simp_rw [hin]
    exact intervalIntegral.integral_sub ((cont_kin M hw).intervalIntegrable _ _)
      ((cont_kin M hw').intervalIntegrable _ _)
  rw [hout, EdE_sub M he he' x]
  have e1 := h x hx
  have e2 := h' x hx
  have : (((w x - w' x) / (1 + M.q x) : ℝ) : ℂ) =
      ((w x / (1 + M.q x) : ℝ) : ℂ) - ((w' x / (1 + M.q x) : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, e1, e2]; ring

/-- two solutions of (eq:replin) with data `e`, `e'`: `‖w - w'‖_∞ ≤ Λ N_K(e - e')` -/
theorem stab_diff {b B c1 c2 c5 n2 : ℝ} {m : ℕ} {M : TS k0} (hM : ChenBd M b B c1 c2) (hS : Symm M)
    (hC : Close M m c5) (hm : 4 ≤ m) (hk0 : 1 ≤ k0) (hc5 : 0 ≤ c5) (hb : 0 < b) (hc2 : 0 ≤ c2)
    (hn : ∀ x ∈ Icc (0:ℝ) 1, 1 + M.q x ≤ n2) {e e' : ℝ → ℂ} (he : DataOK e) (he' : DataOK e')
    (hes : ∀ k, e (-k) = (starRingEnd ℂ) (e k)) (hes' : ∀ k, e' (-k) = (starRingEnd ℂ) (e' k))
    {w w' : ℝ → ℝ} (hw : Continuous w) (hw' : Continuous w') (h : RepEq M e w) (h' : RepEq M e' w') :
    ∀ x ∈ Icc (0:ℝ) 1, |w x - w' x| ≤ Lam b c1 c2 c5 n2 * Nk (fun k => e k - e' k) k0 :=
  stab_of_rep hM hS hC hm hk0 hc5 hb hc2 hn (he.sub he') (fun k => by simp only [hes, hes', map_sub])
    (hw.sub hw') (rep_sub he he' hw hw' h h')

/-- `𝓛_K ε` is well defined: two solutions of (eq:lin) with the same data have the same `q̇` -/
theorem qd_unique {b B c1 c2 c5 n2 : ℝ} {m : ℕ} {M : TS k0} (hM : ChenBd M b B c1 c2) (hS : Symm M)
    (hC : Close M m c5) (hm : 4 ≤ m) (hk0 : 1 ≤ k0) (hc5 : 0 ≤ c5) (hb : 0 < b) (hc2 : 0 ≤ c2)
    (hn : ∀ x ∈ Icc (0:ℝ) 1, 1 + M.q x ≤ n2) {e : ℝ → ℂ} (he : DataOK e)
    (hes : ∀ k, e (-k) = (starRingEnd ℂ) (e k)) (L L' : LinSolM M e) :
    ∀ x ∈ Icc (0:ℝ) 1, L.qd x = L'.qd x := by
  intro x hx
  have h := stab_diff hM hS hC hm hk0 hc5 hb hc2 hn he he hes hes L.cqd L'.cqd (rep_linM L he)
    (rep_linM L' he) x hx
  have hN : Nk (fun k => e k - e k) k0 = 0 := by simp [Nk]
  rw [hN, mul_zero] at h
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h)

lemma cont_EdE_M (M : TS k0) {e : ℝ → ℂ} (he : DataOK e) : Continuous (EdE M M e) := by
  have h := cont_param he (G := fun x k => Jx M M x k) (cont_Jx2 M M) (-k0) k0
  exact h

lemma cont_linV_k (M : TS k0) (e : ℝ → ℂ) {qd : ℝ → ℝ} (hqd : Continuous qd) (k : ℝ) :
    Continuous fun s => Chen.Lin.linV M e qd s k := by
  have hsplit : (fun s => Chen.Lin.linV M e qd s k) =
      fun s => e k * cexp (-Ap M M 0 s k) + Chen.Lin.linV M (fun _ => 0) qd s k := by
    funext s; simp only [Chen.Lin.linV_def, zero_mul, zero_add]
  rw [hsplit]
  have c1 : Continuous fun s => Ap M M 0 s k :=
    Continuous.uncurry_right (f := fun s k => Ap M M 0 s k) k (cont_Ap_0 M M)
  have c2 : Continuous fun s => Chen.Lin.linV M (fun _ => 0) qd s k :=
    Continuous.uncurry_right (f := Chen.Lin.linV M (fun _ => 0) qd) k
      (Chen.Lin.cont_linV M qd hqd (e := fun _ => 0) continuous_const)
  exact (continuous_const.mul (Complex.continuous_exp.comp c1.neg)).add c2

lemma cont_linVm_k (M : TS k0) {qd : ℝ → ℝ} (hqd : Continuous qd) (k : ℝ) :
    Continuous fun s => Chen.Lin.linVm M qd s k :=
  Continuous.uncurry_right (f := Chen.Lin.linVm M qd) k (Chen.Lin.cont_linVm M qd hqd)

lemma linV_zero (M : TS k0) (e : ℝ → ℂ) (qd : ℝ → ℝ) (k : ℝ) : Chen.Lin.linV M e qd 0 k = e k := by
  simp [Chen.Lin.linV, Chen.Lin.Ap_zero M k]

lemma linVm_zero (M : TS k0) (qd : ℝ → ℝ) (k : ℝ) : Chen.Lin.linVm M qd 0 k = 0 := by
  simp [Chen.Lin.linVm]

/-- **existence** for (eq:lin) with bounded measurable symmetric data -/
theorem linSolM_exists (M : TS k0) (hS : Symm M) {e : ℝ → ℂ} (he : DataOK e)
    (hes : ∀ k, e (-k) = (starRingEnd ℂ) (e k)) : Nonempty (LinSolM M e) := by
  have hEd : Continuous (EdE M M e) := cont_EdE_M M he
  have hK := Chen.Lin.cont_Kker M
  obtain ⟨qd, hqd, hV⟩ := Chen.volterra_exists
    (f := fun x => (1 + M.q x) * (2 / π * EdE M M e x).re) (c := fun x => 1 + M.q x)
    (κ := fun s t => (2 * I / π * Kker M M s t).re)
    ((continuous_const.add M.cq).mul (Complex.continuous_re.comp (continuous_const.mul hEd)))
    (continuous_const.add M.cq)
    (Complex.continuous_re.comp (continuous_const.mul hK))
  refine ⟨⟨Chen.Lin.linV M e qd, Chen.Lin.linVm M qd, qd, cont_linV_k M e hqd,
    cont_linVm_k M hqd, hqd,
    fun k x _ => Chen.Lin.hasDerivAt_linV M qd hqd e k x,
    fun k x _ => Chen.Lin.hasDerivAt_linVm M qd hqd k x,
    linV_zero M e qd, linVm_zero M qd, fun x hx => ?_⟩⟩
  rw [rep_gen M he hqd (fun s _ k => Chen.Lin.linV_def M e qd s k)
    (fun s _ k => Chen.Lin.linVm_def M qd s k) hx]
  have hpos := M.pos x hx
  have hq : qd x / (1 + M.q x) = (2 / π * EdE M M e x).re +
      ∫ s in (0:ℝ)..x, ∫ t in (0:ℝ)..s, (2 * I / π * Kker M M s t).re * qd t := by
    rw [hV x hx]; field_simp
  rw [hq]
  have hE : (2 / π * EdE M M e x : ℂ) = (((2 / π * EdE M M e x).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [Chen.Lin.EdE_real M hS hes hx]
  have hsub : ∀ s ∈ uIcc (0:ℝ) x, s ∈ Icc (0:ℝ) 1 := fun s hs => by
    rw [uIcc_of_le hx.1] at hs; exact ⟨hs.1, hs.2.trans hx.2⟩
  have hKK : 2 * I / π * ∫ s in (0:ℝ)..x, ∫ t in (0:ℝ)..s, (qd t : ℂ) * Kker M M s t =
      ((∫ s in (0:ℝ)..x, ∫ t in (0:ℝ)..s, (2 * I / π * Kker M M s t).re * qd t : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
    refine integral_congr fun s hs => ?_
    have hs1 := hsub s hs
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
    refine integral_congr fun t ht => ?_
    have ht1 : t ∈ Icc (0:ℝ) 1 := by
      rw [uIcc_of_le hs1.1] at ht; exact ⟨ht.1, ht.2.trans hs1.2⟩
    have hr : (2 * I / π * Kker M M s t : ℂ) = (((2 * I / π * Kker M M s t).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [Chen.Lin.Kker_real M hS hs1 ht1]
    rw [ofReal_mul, ← hr]; ring
  rw [hKK]
  conv_rhs => rw [hE]
  push_cast; ring

/-! ### The perturbation `ε★` of prop:lower, with `sgn k` -/

lemma measurable_rsign : Measurable Real.sign := by
  have h : Real.sign = fun k => if k < 0 then -1 else if 0 < k then 1 else 0 := by
    funext k
    rcases lt_trichotomy k 0 with hk | hk | hk
    · rw [Real.sign_of_neg hk, if_pos hk]
    · rw [hk, Real.sign_zero]; simp
    · rw [Real.sign_of_pos hk, if_neg (not_lt.2 hk.le), if_pos hk]
  rw [h]
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

lemma abs_rsign_le (k : ℝ) : |Real.sign k| ≤ 1 := by
  rcases Real.sign_apply_eq k with h | h | h <;> simp [h]

lemma abs_rsign_of_ne {k : ℝ} (hk : k ≠ 0) : |Real.sign k| = 1 := by
  rcases lt_or_gt_of_ne hk with h | h
  · simp [Real.sign_of_neg h]
  · simp [Real.sign_of_pos h]

/-- **the perturbation of prop:lower as in the paper**: `ε★(k) = iδ sgn(k) P(0,k)/|P(0,k)|`,
`P = 2p₊` -/
noncomputable def estarS (M : TS k0) (δ : ℝ) (k : ℝ) : ℂ :=
  I * δ * (Real.sign k : ℂ) * (PP M M 0 k / ((‖PP M M 0 k‖ : ℝ) : ℂ))

section estarS

variable (M : TS k0) {b δ : ℝ}

lemma norm_PPdiv_le (k : ℝ) : ‖PP M M 0 k / ((‖PP M M 0 k‖ : ℝ) : ℂ)‖ ≤ 1 := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm]
  exact div_self_le_one _

lemma norm_estarS (k : ℝ) :
    ‖estarS M δ k‖ = |δ| * |Real.sign k| * ‖PP M M 0 k / ((‖PP M M 0 k‖ : ℝ) : ℂ)‖ := by
  unfold estarS
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, one_mul]

lemma norm_estarS_le (k : ℝ) : ‖estarS M δ k‖ ≤ |δ| := by
  rw [norm_estarS]
  have h1 := abs_rsign_le k
  have h2 := norm_PPdiv_le M k
  calc |δ| * |Real.sign k| * ‖PP M M 0 k / ((‖PP M M 0 k‖ : ℝ) : ℂ)‖ ≤ |δ| * 1 * 1 := by
        gcongr
    _ = |δ| := by ring

/-- `|ε★(k)| = δ` for `k ≠ 0` -/
lemma norm_estarS_eq {k : ℝ} (hk : k ≠ 0) (hP : PP M M 0 k ≠ 0) : ‖estarS M δ k‖ = |δ| := by
  rw [norm_estarS, abs_rsign_of_ne hk, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
    div_self (norm_ne_zero_iff.2 hP)]; ring

lemma dataOK_estarS : DataOK (estarS M δ) := by
  refine ⟨?_, |δ|, norm_estarS_le M⟩
  have m1 : Measurable fun k : ℝ => ((Real.sign k : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp measurable_rsign
  have m2 : Measurable fun k => PP M M 0 k := (cont_PP0 M).measurable
  have m3 : Measurable fun k => ((‖PP M M 0 k‖ : ℝ) : ℂ) := Complex.measurable_ofReal.comp m2.norm
  have m4 : Measurable fun k => I * (δ : ℂ) * ((Real.sign k : ℝ) : ℂ) * (PP M M 0 k / ((‖PP M M 0 k‖ : ℝ) : ℂ)) :=
    (measurable_const.mul m1).mul (m2.div m3)
  exact m4

/-- `ε★(-k) = conj ε★(k)` -/
lemma estarS_symm (hS : Symm M) (k : ℝ) : estarS M δ (-k) = (starRingEnd ℂ) (estarS M δ k) := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hP : PP M M 0 (-k) = (starRingEnd ℂ) (PP M M 0 k) := by
    simp only [PP, hS.p 0 h0, map_add]
  unfold estarS
  rw [hP, Real.sign_neg, Complex.norm_conj]
  simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, ofReal_neg]
  ring

/-- for `1 ≤ |k| ≤ K` the paper's `ε★` equals `Bao.estar` -/
lemma estarS_eq {B c1 c2 : ℝ} (hM : ChenBd M b B c1 c2) {k : ℝ} (hk1 : 1 ≤ |k|) (hk2 : |k| ≤ k0) :
    estarS M δ k = estar M b δ k := by
  have hP := PP_lower hM hM (s := 0) ⟨le_rfl, zero_le_one⟩ (kin hk1 hk2)
  have hmx : max ‖PP M M 0 k‖ (2 * b) = ‖PP M M 0 k‖ := max_eq_left hP
  have hcl : clampS k = Real.sign k := by
    unfold clampS
    rcases le_or_gt 0 k with h | h
    · rw [abs_of_nonneg h] at hk1
      rw [min_eq_left hk1, max_eq_right (by norm_num), Real.sign_of_pos (by linarith)]
    · rw [abs_of_neg h] at hk1
      rw [min_eq_right (by linarith), max_eq_left (by linarith), Real.sign_of_neg h]
  unfold estar estarS
  rw [hmx, hcl, div_eq_mul_inv]

lemma Nk_diff_le {B c1 c2 : ℝ} (hM : ChenBd M b B c1 c2) (hb : 0 < b) (hδ : 0 ≤ δ) (hk0 : 1 ≤ k0) :
    Nk (fun k => estarS M δ k - estar M b δ k) k0 ≤ 2 * δ := by
  have hd : DataOK fun k => estarS M δ k - estar M b δ k :=
    (dataOK_estarS M).sub (DataOK.of_cont (cont_estar M hb) (norm_estar_le M hb hδ))
  unfold Nk
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1) (ii_nw hd _ _) (ii_nw hd _ _)]
  have h2 : ∫ k in (1:ℝ)..k0, ‖estarS M δ k - estar M b δ k‖ * (1 / max 1 |k|) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun k hk => ?_]
    · simp
    · rw [uIcc_of_le hk0] at hk
      have hk1 : 1 ≤ |k| := by rw [abs_of_pos (by linarith [hk.1])]; exact hk.1
      have hk2 : |k| ≤ k0 := by rw [abs_of_pos (by linarith [hk.1])]; exact hk.2
      simp only [estarS_eq M (δ := δ) hM hk1 hk2, sub_self, norm_zero, zero_mul]
  have h1 : ∫ k in (0:ℝ)..1, ‖estarS M δ k - estar M b δ k‖ * (1 / max 1 |k|) ≤ 2 * δ := by
    have := intervalIntegral.integral_mono_on zero_le_one (ii_nw hd 0 1)
      (intervalIntegrable_const (c := 2 * δ)) fun k _ => by
        have hm : 0 < max 1 |k| := lt_of_lt_of_le one_pos (le_max_left _ _)
        have hw : 1 / max 1 |k| ≤ 1 := by rw [div_le_one hm]; exact le_max_left _ _
        have hw0 : 0 ≤ 1 / max 1 |k| := by positivity
        have hn : ‖estarS M δ k - estar M b δ k‖ ≤ 2 * δ := by
          have h1 := norm_estarS_le M (δ := δ) k
          have h2 := norm_estar_le M hb hδ k
          rw [abs_of_nonneg hδ] at h1
          linarith [norm_sub_le (estarS M δ k) (estar M b δ k)]
        calc ‖estarS M δ k - estar M b δ k‖ * (1 / max 1 |k|) ≤ 2 * δ * 1 :=
              mul_le_mul hn hw hw0 (by linarith)
          _ = 2 * δ := mul_one _
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at this
    exact this
  rw [h2, add_zero]; exact h1

end estarS

/-- `‖u - v‖_{L²(0,1)} ≤ ‖u‖_{L²(0,1)} + D` when `|v| ≤ D` -/
lemma l2_sub_le {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ x ∈ Icc (0:ℝ) 1, |v x| ≤ D) :
    Real.sqrt (∫ x in (0:ℝ)..1, (u x - v x) ^ 2) ≤ Real.sqrt (∫ x in (0:ℝ)..1, u x ^ 2) + D := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∫ x in (0:ℝ)..1, u x ^ 2 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ x in (0:ℝ)..1, |u x| := ⟨_, rfl⟩
  have hf2 : IntervalIntegrable (fun x => u x ^ 2) volume 0 1 := (hu.pow 2).intervalIntegrable _ _
  have hfa : IntervalIntegrable (fun x => |u x|) volume 0 1 := hu.abs.intervalIntegrable _ _
  have hS0 : 0 ≤ S := hS ▸ intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
  have hA0 : 0 ≤ A := hA ▸ intervalIntegral.integral_nonneg zero_le_one fun x _ => abs_nonneg _
  have hcs : A ^ 2 ≤ S := by
    have h0 : 0 ≤ ∫ x in (0:ℝ)..1, (|u x| - A) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
    have e1 : ∫ x in (0:ℝ)..1, (|u x| - A) ^ 2 = S - 2 * A * A + A ^ 2 := by
      rw [intervalIntegral.integral_congr (g := fun x => (u x ^ 2 - 2 * A * |u x|) + A ^ 2)
          fun x _ => by
            show (|u x| - A) ^ 2 = u x ^ 2 - 2 * A * |u x| + A ^ 2
            rw [sub_sq, sq_abs]; ring,
        intervalIntegral.integral_add (f := fun x => u x ^ 2 - 2 * A * |u x|) (g := fun _ => A ^ 2)
          (hf2.sub (hfa.const_mul _)) intervalIntegrable_const,
        intervalIntegral.integral_sub (f := fun x => u x ^ 2) (g := fun x => 2 * A * |u x|)
          hf2 (hfa.const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, ← hS, ← hA]
      simp only [sub_zero, smul_eq_mul, one_mul]
    nlinarith
  have hAS : A ≤ Real.sqrt S := by
    have := Real.abs_le_sqrt hcs
    rwa [abs_of_nonneg hA0] at this
  have hpt : ∀ x ∈ Icc (0:ℝ) 1, (u x - v x) ^ 2 ≤ u x ^ 2 + 2 * D * |u x| + D ^ 2 := by
    intro x hx
    have h1 := h x hx
    have h2 : -(u x * v x) ≤ |u x| * |v x| := by rw [← abs_mul]; exact neg_le_abs _
    have h3 : |u x| * |v x| ≤ |u x| * D := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have h4 : v x ^ 2 ≤ D ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith
  have hI : ∫ x in (0:ℝ)..1, (u x - v x) ^ 2 ≤ S + 2 * D * A + D ^ 2 := by
    have := intervalIntegral.integral_mono_on (f := fun x => (u x - v x) ^ 2)
      (g := fun x => u x ^ 2 + 2 * D * |u x| + D ^ 2) zero_le_one
      (((hu.sub hv).pow 2).intervalIntegrable _ _)
      ((hf2.add (hfa.const_mul (2 * D))).add intervalIntegrable_const) fun x hx => hpt x hx
    rw [intervalIntegral.integral_add (f := fun x => u x ^ 2 + 2 * D * |u x|) (g := fun _ => D ^ 2)
        (hf2.add (hfa.const_mul (2 * D))) intervalIntegrable_const,
      intervalIntegral.integral_add (f := fun x => u x ^ 2) (g := fun x => 2 * D * |u x|)
        hf2 (hfa.const_mul (2 * D)), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, ← hS, ← hA] at this
    simpa only [sub_zero, smul_eq_mul, one_mul] using this
  have hsq : S + 2 * D * A + D ^ 2 ≤ (Real.sqrt S + D) ^ 2 := by
    have := Real.sq_sqrt hS0
    nlinarith [mul_le_mul_of_nonneg_left hAS (by linarith : 0 ≤ 2 * D)]
  calc Real.sqrt (∫ x in (0:ℝ)..1, (u x - v x) ^ 2) ≤ Real.sqrt ((Real.sqrt S + D) ^ 2) :=
        Real.sqrt_le_sqrt (hI.trans hsq)
    _ = Real.sqrt S + D := Real.sqrt_sq (by positivity)
    _ = _ := by rw [hS]

/-- **transfer of the lower bound**: for the paper's `ε★` (with `sgn k`) and the continuous
`Bao.estar`, `‖𝓛 Bao.estar‖_{L²} ≤ ‖𝓛 ε★‖_{L²} + 2Λδ` -/
theorem lower_transfer {M : TS k0} {b δ B c1 c2 c5 n2 : ℝ} {m : ℕ} (hM : ChenBd M b B c1 c2)
    (hS : Symm M) (hC : Close M m c5) (hm : 4 ≤ m) (hk0 : 1 ≤ k0) (hc5 : 0 ≤ c5) (hb : 0 < b)
    (hc2 : 0 ≤ c2) (hn : ∀ x ∈ Icc (0:ℝ) 1, 1 + M.q x ≤ n2) (hδ : 0 ≤ δ)
    (L : LinSolM M (estarS M δ)) (L1 : LinSol M (estar M b δ)) :
    Real.sqrt (∫ x in (0:ℝ)..1, L1.qd x ^ 2) ≤
      Real.sqrt (∫ x in (0:ℝ)..1, L.qd x ^ 2) + 2 * Lam b c1 c2 c5 n2 * δ := by
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hn2 : 0 ≤ n2 := ((M.pos 0 h01).le).trans (hn 0 h01)
  have hc1 : 0 ≤ c1 := c1_nonneg' hM hM (by linarith)
  have hCo : 0 ≤ Cosc b c1 c2 := by unfold Cosc; positivity
  have hCK : 0 ≤ CK c1 c5 := by unfold CK; positivity
  have hΛ : 0 ≤ Lam b c1 c2 c5 n2 := by unfold Lam; positivity
  have he1 : DataOK (estar M b δ) := DataOK.of_cont (cont_estar M hb) (norm_estar_le M hb hδ)
  have hd := stab_diff hM hS hC hm hk0 hc5 hb hc2 hn (dataOK_estarS M) he1 (estarS_symm M hS)
    (estar_symm M hS) L.cqd L1.cqd (rep_linM L (dataOK_estarS M)) (rep_linM L1.toM he1)
  have hNd := Nk_diff_le M hM hb hδ hk0
  have hD : ∀ x ∈ Icc (0:ℝ) 1, |L.qd x - L1.qd x| ≤ 2 * Lam b c1 c2 c5 n2 * δ := fun x hx => by
    calc |L.qd x - L1.qd x| ≤ Lam b c1 c2 c5 n2 * Nk (fun k => estarS M δ k - estar M b δ k) k0 :=
          hd x hx
      _ ≤ Lam b c1 c2 c5 n2 * (2 * δ) := mul_le_mul_of_nonneg_left hNd hΛ
      _ = 2 * Lam b c1 c2 c5 n2 * δ := by ring
  have h : Real.sqrt (∫ x in (0:ℝ)..1, (L.qd x - (L.qd x - L1.qd x)) ^ 2) ≤
      Real.sqrt (∫ x in (0:ℝ)..1, L.qd x ^ 2) + 2 * Lam b c1 c2 c5 n2 * δ :=
    l2_sub_le L.cqd (L.cqd.sub L1.cqd) (mul_nonneg (mul_nonneg zero_le_two hΛ) hδ) hD
  have heq : ∫ x in (0:ℝ)..1, (L.qd x - (L.qd x - L1.qd x)) ^ 2 = ∫ x in (0:ℝ)..1, L1.qd x ^ 2 :=
    intervalIntegral.integral_congr fun x _ => by simp only [sub_sub_cancel]
  rw [heq] at h; exact h

end PaperVerify.Bao

#print axioms PaperVerify.Bao.linSolM_exists
#print axioms PaperVerify.Bao.qd_unique
#print axioms PaperVerify.Bao.lower_transfer
#print axioms PaperVerify.Bao.norm_estarS_eq
