import PaperVerify.IM1Ker7

/-!
# lem:kernels(iii)：组装

* `side_minus`：`e^{A₋}` 一侧；
* `int_KfT_sub`：`‖∫ₜˣ(K_T − K)(t,u,k)du‖ ≤ 2|k|C_sη`；
* `kernels_iii`：`0 ≤ t ≤ x ≤ 1` 时
  `‖(2i/π)∫ₜˣ 𝒦_T(u,t)du − Bᵉ(x,t)‖ ≤ (2/π)(4C_sηa² + 2C_K a^{3−m}/(m−3))`，
  `𝒦_T = Bao.Kker`（表示公式 `Bao.rep` 中的核），`η = c_D/a^{m−1}`。
-/

open Complex Set MeasureTheory intervalIntegral Filter Topology
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen PaperVerify.Chen.Obs
open scoped Real Interval

namespace PaperVerify.IM1

attribute [local irreducible] Kf Kim KimC Bex BexC

lemma cont_prim {f : ℝ → ℂ} (hf : Continuous f) (t : ℝ) :
    Continuous fun u => ∫ τ in t..u, f τ :=
  intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable a b) t

lemma pzE_refl_eq_pm {M : Med} (k : ℝ) {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1) :
    pzE (Med.refl M).q k (1 - τ) = pm M k τ := by
  simp only [pm, pzE_eq k (mem_refl hτ)]

section trunc
variable {a : ℝ} (T Tt : TS a) {M Mt : Med} {μ Q K : ℝ} {m : ℕ}
  (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q)
  (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
  (hqt : ContDiff ℝ (m + 1) Mt.q) (hKt : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i Mt.q x| ≤ K)
  (hm : 4 ≤ m) (ha0 : a0 μ Q K m ≤ a)
  (hd : ∀ k, |k| ≤ a → T.d k = pz M.q k 0) (hdt : ∀ k, |k| ≤ a → Tt.d k = pz Mt.q k 0)
include hZ hZt hq hK hqt hKt hm ha0 hd hdt

lemma side_minus {t x : ℝ} (ht0 : 0 ≤ t) (htx : t ≤ x) (hx1 : x ≤ 1) {k : ℝ} (hka : |k| ≤ a)
    (hkη : |k| * etaT μ Q K a m ≤ 1) :
    ‖∫ u in t..x, (cexp (Am T Tt t u k) - cexp (Ame M Mt t u k))‖ ≤
      Cside μ Q * etaT μ Q K a m := by
  have hsub : ∀ u ∈ Icc t x, u ∈ Icc (0:ℝ) 1 := fun u hu => ⟨ht0.trans hu.1, hu.2.trans hx1⟩
  set P : ℝ → ℂ := fun τ => pzE (Med.refl M).q k (1 - τ) + pzE (Med.refl Mt).q k (1 - τ)
    with hP
  set E : ℝ → ℂ := fun τ => (T.pm τ k + Tt.pm τ k) - P τ with hE
  have hPc : Continuous P := (pzE_refl_cont_τ hZ k).add (pzE_refl_cont_τ hZt k)
  have hTc : Continuous fun τ => T.pm τ k + Tt.pm τ k :=
    (T.cpm.comp (continuous_id.prodMk continuous_const)).add
      (Tt.cpm.comp (continuous_id.prodMk continuous_const))
  have hEc : Continuous E := hTc.sub hPc
  set P' : ℝ → ℂ := fun τ =>
    (-(I * k * ((1 + M.q τ : ℝ) : ℂ)) + I * k * pzE (Med.refl M).q k (1 - τ) ^ 2) +
    (-(I * k * ((1 + Mt.q τ : ℝ) : ℂ)) + I * k * pzE (Med.refl Mt).q k (1 - τ) ^ 2) with hP'
  have hqc : ∀ N : Med, Continuous fun x => (((1 + N.q x : ℝ)) : ℂ) := fun N =>
    continuous_ofReal.comp (continuous_const.add N.qc)
  have hP'c : Continuous P' :=
    ((continuous_const.mul (hqc M)).neg.add
        (continuous_const.mul ((pzE_refl_cont_τ hZ k).pow 2))).add
      ((continuous_const.mul (hqc Mt)).neg.add
        (continuous_const.mul ((pzE_refl_cont_τ hZt k).pow 2)))
  have hPd : ∀ u ∈ Ioo t x, HasDerivAt P (P' u) u := fun u hu => by
    have hu' : u ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_lt ht0 hu.1, lt_of_lt_of_le hu.2 hx1⟩
    exact (hasDerivAt_pmE hZ k hu').add (hasDerivAt_pmE hZt k hu')
  have hre : ∀ u ∈ Icc t x, 2 * (μ / Med.Ebar μ Q) ≤ ‖P u‖ := fun u hu => by
    have h1 := (pm_bound_real hZ k (hsub u hu)).2
    have h2 := (pm_bound_real hZt k (hsub u hu)).2
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [hP, Complex.add_re, pzE_refl_eq_pm k (hsub u hu)]
    linarith
  have hP'b : ∀ u ∈ Icc t x, ‖P' u‖ ≤ 2 * c2D μ Q := fun u hu => by
    have h1 := pm_deriv_bound_real hZ k (hsub u hu)
    have h2 := pm_deriv_bound_real hZt k (hsub u hu)
    simp only [hP', pzE_refl_eq_pm k (hsub u hu)]
    refine (norm_add_le _ _).trans ?_
    unfold c2D; linarith
  have hEb : ∀ u ∈ Icc t x, ‖E u‖ ≤ etaT μ Q K a m := fun u hu => by
    have h1 := ((Obs.prop24 T hZ hq hK hm ha0 hd (hsub u hu)).2 k hka).2
    have h2 := ((Obs.prop24 Tt hZt hqt hKt hm ha0 hdt (hsub u hu)).2 k hka).2
    have e : E u = (T.pm u k - pm M k u) + (Tt.pm u k - pm Mt k u) := by
      simp only [hE, hP, pzE_refl_eq_pm k (hsub u hu)]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    unfold etaT
    have : cD μ Q K m / 2 / a ^ (m - 1) + cD μ Q K m / 2 / a ^ (m - 1) =
      cD μ Q K m / a ^ (m - 1) := by ring
    linarith
  have hosc : ∀ u ∈ Icc t x, ‖cexp (I * k * ∫ τ in t..u, P τ)‖ ≤ c1D μ Q := fun u hu => by
    have := norm_exp_Ame hZ hZt (hsub t ⟨le_rfl, htx⟩) (hsub u hu) k
    unfold Ame at this
    exact this
  have hc : ‖I‖ = 1 := Complex.norm_I
  have hmain := side_gen hc htx (by linarith) hPc hPd hP'c.continuousOn hEc
    (Ebar_pos' hZ) hre hP'b hEb hkη hosc
  have e : ∫ u in t..x, (cexp (Am T Tt t u k) - cexp (Ame M Mt t u k)) =
      ∫ u in t..x, cexp (I * k * ∫ τ in t..u, P τ) *
        (cexp (I * k * ∫ τ in t..u, E τ) - 1) := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hsplit : ∫ τ in t..u, (T.pm τ k + Tt.pm τ k) =
        (∫ τ in t..u, P τ) + ∫ τ in t..u, E τ := by
      rw [← intervalIntegral.integral_add (hPc.intervalIntegrable _ _)
        (hEc.intervalIntegrable _ _)]
      congr 1; funext τ; simp only [hE]; ring
    have hA : Am T Tt t u k = I * k * (∫ τ in t..u, P τ) + I * k * ∫ τ in t..u, E τ := by
      rw [← mul_add, ← hsplit]; unfold Am; ring
    have hB : Ame M Mt t u k = I * k * ∫ τ in t..u, P τ := by
      unfold Ame; first | ring | (simp only [hP]; ring) | rfl
    rw [hA, hB, Complex.exp_add]; ring
  rw [e]
  refine hmain.trans (le_of_eq ?_)
  unfold Cside; ring

lemma int_KfT_sub {t x : ℝ} (ht0 : 0 ≤ t) (htx : t ≤ x) (hx1 : x ≤ 1) {k : ℝ} (hka : |k| ≤ a)
    (hkη : |k| * etaT μ Q K a m ≤ 1) :
    ‖∫ u in t..x, (KfT T Tt t u k - Kf M Mt t u k)‖ ≤ |k| * (2 * (Cside μ Q * etaT μ Q K a m)) := by
  have hp := side_plus T Tt hZ hZt hq hK hqt hKt hm ha0 hd hdt ht0 htx hx1 hka hkη
  have hmi := side_minus T Tt hZ hZt hq hK hqt hKt hm ha0 hd hdt ht0 htx hx1 hka hkη
  have cT : Continuous fun τ => T.p τ k + Tt.p τ k :=
    (T.cp.comp (continuous_id.prodMk continuous_const)).add
      (Tt.cp.comp (continuous_id.prodMk continuous_const))
  have cTm : Continuous fun τ => T.pm τ k + Tt.pm τ k :=
    (T.cpm.comp (continuous_id.prodMk continuous_const)).add
      (Tt.cpm.comp (continuous_id.prodMk continuous_const))
  have cP : Continuous fun τ => pzE M.q k τ + pzE Mt.q k τ :=
    (pzE_cont_τ hZ k).add (pzE_cont_τ hZt k)
  have cPm : Continuous fun τ => pzE (Med.refl M).q k (1 - τ) + pzE (Med.refl Mt).q k (1 - τ) :=
    (pzE_refl_cont_τ hZ k).add (pzE_refl_cont_τ hZt k)
  have hf : Continuous fun u => cexp (-Ap T Tt t u k) - cexp (-Ape M Mt t u k) := by
    unfold Ap Ape
    exact ((continuous_const.mul (cont_prim cT t)).neg.cexp).sub
      ((continuous_const.mul (cont_prim cP t)).neg.cexp)
  have hg : Continuous fun u => cexp (Am T Tt t u k) - cexp (Ame M Mt t u k) := by
    unfold Am Ame
    exact ((continuous_const.mul (cont_prim cTm t)).cexp).sub
      ((continuous_const.mul (cont_prim cPm t)).cexp)
  have e : ∀ u, KfT T Tt t u k - Kf M Mt t u k = (k : ℂ) *
      ((cexp (-Ap T Tt t u k) - cexp (-Ape M Mt t u k)) +
        (cexp (Am T Tt t u k) - cexp (Ame M Mt t u k))) := fun u => by
    unfold KfT Kf; ring
  rw [intervalIntegral.integral_congr (fun u _ => e u), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (abs_nonneg k)
  linarith

lemma cont_KfT2 (t : ℝ) : Continuous fun p : ℝ × ℝ => KfT T Tt t p.1 p.2 := by
  have hPT : Continuous fun p : ℝ × ℝ => T.p p.2 p.1 + Tt.p p.2 p.1 :=
    (T.cp.comp continuous_swap).add (Tt.cp.comp continuous_swap)
  have hPTm : Continuous fun p : ℝ × ℝ => T.pm p.2 p.1 + Tt.pm p.2 p.1 :=
    (T.cpm.comp continuous_swap).add (Tt.cpm.comp continuous_swap)
  have hmap : Continuous fun p : ℝ × ℝ => (t, p.1, p.2) := by fun_prop
  have h1 := (cont_int_tu (P := fun k τ => T.p τ k + Tt.p τ k) hPT).comp hmap
  have h2 := (cont_int_tu (P := fun k τ => T.pm τ k + Tt.pm τ k) hPTm).comp hmap
  have hk : Continuous fun p : ℝ × ℝ => ((p.2 : ℝ) : ℂ) := continuous_ofReal.comp continuous_snd
  unfold KfT Ap Am
  exact hk.mul (((continuous_const.mul hk).mul h1).neg.cexp.add
    ((continuous_const.mul hk).mul h2).cexp)

/-- **lem:kernels(iii)** -/
theorem kernels_iii (ha1 : 1 ≤ a) (hηa : a * etaT μ Q K a m ≤ 1) {t x : ℝ} (ht0 : 0 ≤ t)
    (htx : t ≤ x) (hx1 : x ≤ 1) :
    ‖2 * I / π * (∫ u in t..x, Kker T Tt u t) - (Bex M Mt x t : ℂ)‖ ≤
      2 / π * (4 * Cside μ Q * etaT μ Q K a m * a ^ 2 +
        2 * (CKf μ Q K m * (a ^ ((3:ℝ) - m) / ((m:ℝ) - 3)))) := by
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨ht0, htx.trans hx1⟩
  have hsub : ∀ u ∈ uIcc t x, u ∈ Icc (0:ℝ) 1 := fun u hu => by
    rw [uIcc_of_le htx] at hu; exact ⟨ht0.trans hu.1, hu.2.trans hx1⟩
  have hη0 : 0 ≤ etaT μ Q K a m := by
    unfold etaT
    exact div_nonneg (by unfold cD; positivity) (pow_nonneg (by linarith) _)
  have hCs : 0 ≤ Cside μ Q := by
    have h := (norm_nonneg _).trans (side_plus T Tt hZ hZt hq hK hqt hKt hm ha0 hd hdt ht0 htx hx1
      (k := 0) (by simp; linarith) (by simp))
    by_cases hη : etaT μ Q K a m = 0
    · unfold Cside
      have := hZ.hμ; have := hZ.hQ
      have hE : 0 < Med.Ebar μ Q := by unfold Med.Ebar; positivity
      have hc1 : 0 ≤ c1D μ Q := c1D_nonneg hZ
      have hc2 : 0 ≤ c2D μ Q := by
        unfold c2D
        exact (norm_nonneg _).trans (deriv_bound_real hZ 0 ht)
      positivity
    · exact nonneg_of_mul_nonneg_left h (lt_of_le_of_ne hη0 (Ne.symm hη))
  -- 连续性
  have hcT := cont_KfT2 T Tt hZ hZt hq hK hqt hKt hm ha0 hd hdt t
  have hmap : Continuous fun p : ℝ × ℝ => (t, p.1, p.2) := by fun_prop
  have hcK : Continuous fun p : ℝ × ℝ => Kf M Mt t p.1 p.2 := (cont_Kf3 hZ hZt).comp hmap
  have hF1 : Continuous fun u => ∫ k in (-a)..a, KfT T Tt t u k :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u k => KfT T Tt t u k) hcT _ _
  have hF2 : Continuous fun u => ∫ k in (-a)..a, Kf M Mt t u k :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u k => Kf M Mt t u k) hcK _ _
  have hF3 : ContinuousOn (fun u => 2 * I * (Kim M Mt t u : ℂ)) (uIcc t x) := by
    have h := (contOn_Kim hZ hZt hq hK hqt hKt hm).comp (continuousOn_const.prodMk continuousOn_id)
      (fun u hu => (⟨ht, hsub u hu⟩ : (t, u) ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1))
    exact continuousOn_const.mul (continuous_ofReal.comp_continuousOn h)
  have eK : (∫ u in t..x, Kker T Tt u t) = ∫ u in t..x, ∫ k in (-a)..a, KfT T Tt t u k := rfl
  rw [Bex_spec, ← mul_sub, norm_mul]
  have hn : ‖(2 * I / (π:ℂ))‖ = 2 / π := by
    rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    norm_num
  rw [hn]
  refine mul_le_mul_of_nonneg_left ?_ (div_pos (by norm_num) Real.pi_pos).le
  rw [eK]
  have hsplit : (∫ u in t..x, ∫ k in (-a)..a, KfT T Tt t u k) -
      ∫ u in t..x, 2 * I * (Kim M Mt t u : ℂ) =
      (∫ u in t..x, ((∫ k in (-a)..a, KfT T Tt t u k) - ∫ k in (-a)..a, Kf M Mt t u k)) +
      ∫ u in t..x, ((∫ k in (-a)..a, Kf M Mt t u k) - 2 * I * (Kim M Mt t u : ℂ)) := by
    rw [intervalIntegral.integral_sub (hF1.intervalIntegrable _ _) (hF2.intervalIntegrable _ _),
      intervalIntegral.integral_sub (hF2.intervalIntegrable _ _) hF3.intervalIntegrable]
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- 交换积分次序
    have hin : ∀ u, (∫ k in (-a)..a, KfT T Tt t u k) - ∫ k in (-a)..a, Kf M Mt t u k =
        ∫ k in (-a)..a, (KfT T Tt t u k - Kf M Mt t u k) := fun u => by
      exact (intervalIntegral.integral_sub (f := fun k => KfT T Tt t u k)
        (g := fun k => Kf M Mt t u k)
        ((hcT.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
        ((hcK.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)).symm
    simp_rw [hin]
    have hJ : Continuous (Function.uncurry fun u k => KfT T Tt t u k - Kf M Mt t u k) :=
      hcT.sub hcK
    rw [box_swap hJ htx (by linarith : -a ≤ a)]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := -a) (b := a)
      (f := fun k => ∫ u in t..x, (KfT T Tt t u k - Kf M Mt t u k))
      (C := a * (2 * (Cside μ Q * etaT μ Q K a m))) fun k hk => by
        have hk' : |k| ≤ a := by
          have := uIoc_subset_uIcc hk
          rw [uIcc_of_le (by linarith)] at this
          exact abs_le.2 this
        refine (int_KfT_sub T Tt hZ hZt hq hK hqt hKt hm ha0 hd hdt ht0 htx hx1 hk'
          ((mul_le_mul_of_nonneg_right hk' hη0).trans hηa)).trans ?_
        exact mul_le_mul_of_nonneg_right hk'
          (mul_nonneg zero_le_two (mul_nonneg hCs hη0))
    refine hb.trans (le_of_eq ?_)
    rw [show a - -a = 2 * a by ring, abs_of_nonneg (by linarith : (0:ℝ) ≤ 2 * a)]
    ring
  · have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := x)
      (f := fun u => (∫ k in (-a)..a, Kf M Mt t u k) - 2 * I * (Kim M Mt t u : ℂ))
      (C := 2 * (CKf μ Q K m * (a ^ ((3:ℝ) - m) / ((m:ℝ) - 3)))) fun u hu =>
        sym_int_tail hZ hZt hq hK hqt hKt hm ht (hsub u (uIoc_subset_uIcc hu)) ha1
    refine hb.trans ?_
    have hxt : |x - t| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    have hC0 : 0 ≤ 2 * (CKf μ Q K m * (a ^ ((3:ℝ) - m) / ((m:ℝ) - 3))) :=
      (norm_nonneg _).trans (sym_int_tail hZ hZt hq hK hqt hKt hm ht ht ha1)
    calc _ ≤ 2 * (CKf μ Q K m * (a ^ ((3:ℝ) - m) / ((m:ℝ) - 3))) * 1 :=
          mul_le_mul_of_nonneg_left hxt hC0
      _ = _ := mul_one _

end trunc

end PaperVerify.IM1

#print axioms PaperVerify.IM1.side_minus
#print axioms PaperVerify.IM1.kernels_iii
