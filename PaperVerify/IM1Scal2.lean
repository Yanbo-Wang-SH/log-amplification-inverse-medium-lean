import PaperVerify.IM1Scal1
import PaperVerify.IM1Ker8

/-!
# lem:scalar 的准备：表示公式取实部，prop:decomp 对精确数据实例化

* `decomp_exact`：`(∫₀¹‖E − ℓ‖^p)^{1/p} ≤ C_dec p δ`（`Bao.decomp_Lp_uc` 对 `T, T̃` 以精确数据为数据的情形，
  准备部分取自 `thm_Lp_ell_exact`）；
* `cont_Kker`、`cont_JK`：截断核 `𝒦_T(s,t)` 及 `∫ₜˣ𝒦_T(s,t)ds` 的连续性；
* `BKR x t = Re((2i/π)∫ₜˣ𝒦_T(u,t)du)`（论文的 `B_K`，取实部）；
* `rep_real`：`log(1+q_K) − log(1+q̃_K) = (2/π)Re E + ∫₀ˣ B_K(x,t)q̂(t)dt`。
-/

open Complex Real MeasureTheory Set Filter Topology intervalIntegral
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen PaperVerify.Chen.Obs

namespace PaperVerify.IM1

/-- prop:decomp 的常数（精确数据） -/
noncomputable def CdecX (μ Q K : ℝ) (m : ℕ) : ℝ :=
  Cdec (bC μ Q) (c1C μ Q K m) (c2C μ Q K m)
    (C3c (BC μ Q) (c3C μ Q K m) Q μ (1 + Q + cH μ Q K m) (cH μ Q K m) (cH' μ Q K m))
    (Crc (bC μ Q) (c3C μ Q K m) Q μ (1 + Q + cH μ Q K m)) (2 * Real.sqrt μ)

/-- **prop:decomp**（精确数据）：`‖E − ℓ‖_p ≤ C_dec p δ` -/
theorem decomp_exact {a μ Q K δ p : ℝ} {m : ℕ} {M Mt : Med} (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q)
    (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
    (hqt : ContDiff ℝ (m + 1) Mt.q) (hKt : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i Mt.q x| ≤ K)
    (hm : 4 ≤ m) (ha : a1 μ Q K m ≤ a) (T Tt : TS a)
    (hd : ∀ k, T.d k = pz M.q k 0) (hdt : ∀ k, Tt.d k = pz Mt.q k 0) (hp : 2 ≤ p)
    (hδ : ∀ k ∈ Icc (-a) a, ‖pz M.q k 0 - pz Mt.q k 0‖ ≤ δ) :
    (∫ x in (0:ℝ)..1, ‖Edata T Tt x - Bao.ell T Tt (eps T Tt)‖ ^ p) ^ (1 / p) ≤
      CdecX μ Q K m * p * δ := by
  have ha0 : a0 μ Q K m ≤ a := (le_max_left _ _).trans ha
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha0
  have hapos : 0 < a := by linarith
  obtain ⟨hB, hS, hC, E⟩ := chen_pkg T hZ hq hK hm ha hd
  obtain ⟨hBt, hSt, hCt, Et⟩ := chen_pkg Tt hZt hqt hKt hm ha hdt
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hk00 : (0:ℝ) ∈ Icc (-a) a := ⟨by linarith, by linarith⟩
  have hc2 : 0 ≤ c2C μ Q K m := (norm_nonneg _).trans (hB.der_p 0 h01 0 hk00)
  have hc5 : 0 ≤ c5C μ Q K m := (Cdec_nonneg hZ hq hK).trans (le_max_left _ _)
  have hE := Ebar_pos (M := M) hZ
  have hμ := hZ.hμ
  have hQ := hZ.hQ
  have hb : 0 < bC μ Q := by unfold bC; positivity
  have hcL := cL_nonneg hZ hq hK
  have hcH : 0 ≤ cH μ Q K m := by unfold cH; positivity
  have hcH' : 0 ≤ cH' μ Q K m := by
    have := cA_pos hZ hq hK; have := cTr_nonneg hZ hq hK
    have : 0 ≤ Q / μ := div_nonneg hQ hμ.le
    unfold cH'; positivity
  have hc3 : 0 ≤ c3C μ Q K m := by
    have : 0 ≤ c3C μ Q K m := (norm_nonneg _).trans
      (by have := E.exp 0 h01 1 (by simp) (by simpa using ha1); simpa using this)
    exact this
  set s := a ^ (m - 1) with hs_def
  have hs1 : 1 ≤ s := one_le_pow₀ ha1
  have hs2 : a ^ 2 ≤ s := pow_le_pow_right₀ ha1 (by omega)
  have hspos : 0 < s := by linarith
  -- bounds on `q_a - q` and `q_a' - q'`
  have hΔ : ∀ (N : Med) (U : TS a), N.InZ μ Q → ContDiff ℝ (m + 1) N.q →
      (∀ i ≤ m + 1, ∀ x, |iteratedDeriv i N.q x| ≤ K) → (∀ k, U.d k = pz N.q k 0) →
      ∀ x ∈ Icc (0:ℝ) 1, |U.q x - N.q x| ≤ cH μ Q K m / s := fun N U hN hNq hNK hUd x hx =>
    (prop24 U hN hNq hNK hm ha0 (fun k _ => hUd k) hx).1
  have hΔ1 : ∀ (N : Med) (U : TS a), N.InZ μ Q → ContDiff ℝ (m + 1) N.q →
      (∀ i ≤ m + 1, ∀ x, |iteratedDeriv i N.q x| ≤ K) → (∀ k, U.d k = pz N.q k 0) →
      ∀ x ∈ Icc (0:ℝ) 1, |qdF U x - N.q1 x| ≤ cH' μ Q K m / s := fun N U hN hNq hNK hUd x hx =>
    prop24_deriv U hN hNq hNK hm ha0 (fun k _ => hUd k) hx
  have hn : ∀ (N : Med) (U : TS a), N.InZ μ Q → ContDiff ℝ (m + 1) N.q →
      (∀ i ≤ m + 1, ∀ x, |iteratedDeriv i N.q x| ≤ K) → (∀ k, U.d k = pz N.q k 0) →
      ∀ x ∈ Icc (0:ℝ) 1, 1 + U.q x ≤ 1 + Q + cH μ Q K m := by
    intro N U hN hNq hNK hUd x hx
    have h1 := hΔ N U hN hNq hNK hUd x hx
    have h2 := hN.b0 x hx
    have h3 : cH μ Q K m / s ≤ cH μ Q K m := div_le_self hcH hs1
    linarith [(abs_le.1 h1).2, (abs_le.1 h2).2]
  have hn2 : ∀ (N : Med), N.InZ μ Q → ∀ x ∈ Icc (0:ℝ) 1, 1 + N.q x ≤ 1 + Q + cH μ Q K m :=
    fun N hN x hx => by linarith [(abs_le.1 (hN.b0 x hx)).2]
  have hD0 : a ^ 2 * (cH μ Q K m / s) ≤ cH μ Q K m := by
    rw [mul_div_assoc', div_le_iff₀ hspos]; nlinarith
  have hD1 : a * (cH' μ Q K m / s) ≤ cH' μ Q K m := by
    rw [mul_div_assoc', div_le_iff₀ hspos]
    have : a ≤ s := (le_self_pow₀ ha1 (by norm_num : (2:ℕ) ≠ 0)).trans hs2
    nlinarith
  have heps : ∀ k ∈ Icc (-a) a, ‖eps T Tt k‖ ≤ δ := fun k hk => by
    simp only [eps, hd, hdt]; exact hδ k hk
  set H := decHyp_of hB hBt hb E Et hμ hc3 hQ (hn2 M hZ) (hn2 Mt hZt)
    (hΔ M T hZ hq hK hd) (hΔ Mt Tt hZt hqt hKt hdt)
    (hΔ1 M T hZ hq hK hd) (hΔ1 Mt Tt hZt hqt hKt hdt) hD0 hD1
  obtain ⟨ha', hσ, hσd, hlow⟩ := side_of E Et hμ
  exact decomp_Lp_uc hB hBt H hb (cont_eps T Tt) ha1 hc2 hp heps ha' hσ hσd
    (by have := Real.sqrt_pos.2 hμ; linarith) hlow

section repR
variable {a : ℝ} (T Tt : TS a)

lemma cont_KfT3 : Continuous fun w : ℝ × ℝ × ℝ => KfT T Tt w.1 w.2.1 w.2.2 := by
  have hPT : Continuous fun p : ℝ × ℝ => T.p p.2 p.1 + Tt.p p.2 p.1 :=
    (T.cp.comp continuous_swap).add (Tt.cp.comp continuous_swap)
  have hPTm : Continuous fun p : ℝ × ℝ => T.pm p.2 p.1 + Tt.pm p.2 p.1 :=
    (T.cpm.comp continuous_swap).add (Tt.cpm.comp continuous_swap)
  have h1 := cont_int_tu (P := fun k τ => T.p τ k + Tt.p τ k) hPT
  have h2 := cont_int_tu (P := fun k τ => T.pm τ k + Tt.pm τ k) hPTm
  have hk : Continuous fun w : ℝ × ℝ × ℝ => ((w.2.2 : ℝ) : ℂ) :=
    continuous_ofReal.comp (continuous_snd.comp continuous_snd)
  unfold KfT Ap Am
  exact hk.mul (((continuous_const.mul hk).mul h1).neg.cexp.add
    ((continuous_const.mul hk).mul h2).cexp)

attribute [local irreducible] KfT in
lemma cont_Kker : Continuous fun p : ℝ × ℝ => Kker T Tt p.1 p.2 := by
  have h3 := cont_KfT3 T Tt
  have hmap : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.2, q.1.1, q.2) := by fun_prop
  have hF : Continuous fun q : (ℝ × ℝ) × ℝ => KfT T Tt q.1.2 q.1.1 q.2 := h3.comp hmap
  have e : (fun p : ℝ × ℝ => Kker T Tt p.1 p.2) =
      fun p => ∫ k in (-a)..a, KfT T Tt p.2 p.1 k := by
    funext p; unfold Kker KfT; rfl
  rw [e]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : ℝ × ℝ) k => KfT T Tt p.2 p.1 k) hF _ _

attribute [local irreducible] Kker KfT

lemma cont_JK : Continuous fun w : ℝ × ℝ => ∫ s in w.2..w.1, Kker T Tt s w.2 := by
  have hK := cont_Kker T Tt
  have hF : Continuous (Function.uncurry fun (w : ℝ × ℝ) (s : ℝ) => Kker T Tt s w.2) :=
    hK.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
  have h1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
    (a₀ := 0) hF (continuous_fst : Continuous fun w : ℝ × ℝ => w.1)
  have h2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
    (a₀ := 0) hF (continuous_snd : Continuous fun w : ℝ × ℝ => w.2)
  have e : (fun w : ℝ × ℝ => ∫ s in w.2..w.1, Kker T Tt s w.2) =
      fun w => (∫ s in (0:ℝ)..w.1, Kker T Tt s w.2) - ∫ s in (0:ℝ)..w.2, Kker T Tt s w.2 := by
    funext w
    have hc : Continuous fun s => Kker T Tt s w.2 := hK.comp (continuous_id.prodMk continuous_const)
    rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  rw [e]; exact h1.sub h2

/-- 论文的截断核 `B_K(x,t)`，取实部 -/
noncomputable def BKR (x t : ℝ) : ℝ := (2 * I / π * ∫ u in t..x, Kker T Tt u t).re

lemma cont_BKR : Continuous (Function.uncurry (BKR T Tt)) :=
  Complex.continuous_re.comp (continuous_const.mul (cont_JK T Tt))

/-- 表示公式（eq:rep）取实部 -/
theorem rep_real {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    Real.log (1 + T.q x) - Real.log (1 + Tt.q x) =
      2 / π * (Edata T Tt x).re + ∫ t in (0:ℝ)..x, BKR T Tt x t * (T.q t - Tt.q t) := by
  have hr := congrArg Complex.re (rep T Tt hx)
  rw [Complex.ofReal_re] at hr
  rw [hr]
  have hK := cont_Kker T Tt
  have hqc : Continuous fun t => ((qh T Tt t : ℝ) : ℂ) := continuous_ofReal.comp (cont_qh T Tt)
  have hH : Continuous (Function.uncurry fun s t : ℝ => ((qh T Tt t : ℝ) : ℂ) * Kker T Tt s t) :=
    (hqc.comp continuous_snd).mul hK
  have hJ : Continuous fun t => ∫ s in t..x, Kker T Tt s t := by
    have hF : Continuous (Function.uncurry fun (t : ℝ) (s : ℝ) => Kker T Tt s t) :=
      hK.comp continuous_swap
    have h1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hF 0 x
    have h2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (a₀ := 0) hF continuous_id
    have e : (fun t => ∫ s in t..x, Kker T Tt s t) =
        fun t => (∫ s in (0:ℝ)..x, Kker T Tt s t) - ∫ s in (0:ℝ)..id t, Kker T Tt s t := by
      funext t
      have hc : Continuous fun s => Kker T Tt s t :=
        hK.comp (continuous_id.prodMk continuous_const)
      rw [id, intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)]
    rw [e]; exact h1.sub h2
  have hsw : ∫ s in (0:ℝ)..x, ∫ t in (0:ℝ)..s, ((qh T Tt t : ℝ) : ℂ) * Kker T Tt s t =
      ∫ t in (0:ℝ)..x, ((qh T Tt t : ℝ) : ℂ) * ∫ s in t..x, Kker T Tt s t := by
    rw [tri_swap hH hx.1]
    congr 1; funext t; exact intervalIntegral.integral_const_mul _ _
  rw [hsw, ← intervalIntegral.integral_const_mul]
  have hint : IntervalIntegrable
      (fun t => 2 * I / π * (((qh T Tt t : ℝ) : ℂ) * ∫ s in t..x, Kker T Tt s t)) volume 0 x :=
    (continuous_const.mul (hqc.mul hJ)).intervalIntegrable _ _
  have h2 : (∫ t in (0:ℝ)..x, 2 * I / π * (((qh T Tt t : ℝ) : ℂ) * ∫ s in t..x, Kker T Tt s t)).re
      = ∫ t in (0:ℝ)..x, BKR T Tt x t * (T.q t - Tt.q t) := by
    have := Complex.reCLM.intervalIntegral_comp_comm hint
    simp only [Complex.reCLM_apply] at this
    rw [← this]
    congr 1; funext t
    simp only [BKR, qh]
    rw [mul_left_comm, Complex.re_ofReal_mul, mul_comm]
  have h1 : ((2:ℂ) / π * Edata T Tt x).re = 2 / π * (Edata T Tt x).re := by
    rw [show (2:ℂ) / π = ((2 / π : ℝ) : ℂ) by rw [Complex.ofReal_div, Complex.ofReal_ofNat],
      Complex.re_ofReal_mul]
  rw [Complex.add_re, h1, h2]

end repR

end PaperVerify.IM1

#print axioms PaperVerify.IM1.decomp_exact
#print axioms PaperVerify.IM1.rep_real
