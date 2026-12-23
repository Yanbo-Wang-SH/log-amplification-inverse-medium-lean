import PaperVerify.IM1Ker6

/-!
# lem:kernels(iii)：截断核与精确核之差 `≤ C K^{4−s}`

记截断层 `a`（论文的 `K`），`T, T̃ : TS a` 是以精确数据为数据的截断解（prop:obs）。
* `side_gen`：一侧指数之差在空间上积分，`≤ c₁e(3/β + c₂/β² + 1)η`（`|k| ≥ 1` 用 `osc_pert`，
  `|k| < 1` 直接估计）；
* `side_plus`、`side_minus`：对 `e^{−A₊}`、`e^{A₋}` 验证条件，`η = c_D/a^{m−1}`（`prop24`）；
* `int_KfT_sub`：`‖∫ₜˣ(K_T − K)(t,u,k)du‖ ≤ 2|k|C_s η`；
* `kernels_iii`：`‖(2i/π)∫ₜˣ𝒦_T(u,t)du − Bᵉ(x,t)‖ ≤ (2/π)(4C_s η a² + 2C_K a^{3−m}/(m−3))`，
  其中 `ηa² = c_D a^{3−m} = c_D K^{4−s}`。论文：先对空间积分。
-/

open Complex Set MeasureTheory intervalIntegral Filter Topology
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen
open PaperVerify.Chen.Obs
open scoped Real Interval

namespace PaperVerify.IM1

attribute [local irreducible] Kf Kim KimC Bex BexC

/-- 矩形上的 Fubini（连续被积函数） -/
theorem box_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ → ℝ → E} (hF : Continuous (Function.uncurry F)) {a b c d : ℝ} (hab : a ≤ b)
    (hcd : c ≤ d) :
    ∫ u in a..b, ∫ k in c..d, F u k = ∫ k in c..d, ∫ u in a..b, F u k := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  apply MeasureTheory.integral_integral_swap
  rw [Measure.prod_restrict]
  exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

/-- 一侧的统一估计 -/
lemma side_gen {P P' E : ℝ → ℂ} {c : ℂ} (hc : ‖c‖ = 1) {k t x c1 c2 β η : ℝ}
    (htx : t ≤ x) (hx1 : x - t ≤ 1)
    (hPc : Continuous P) (hPd : ∀ u ∈ Ioo t x, HasDerivAt P (P' u) u)
    (hP'c : ContinuousOn P' (Icc t x)) (hEc : Continuous E)
    (hβ : 0 < β) (hre : ∀ u ∈ Icc t x, β ≤ ‖P u‖) (hP' : ∀ u ∈ Icc t x, ‖P' u‖ ≤ c2)
    (hη : ∀ u ∈ Icc t x, ‖E u‖ ≤ η) (hkη : |k| * η ≤ 1)
    (hosc : ∀ u ∈ Icc t x, ‖cexp (c * k * ∫ τ in t..u, P τ)‖ ≤ c1) :
    ‖∫ u in t..x, cexp (c * k * ∫ τ in t..u, P τ) * (cexp (c * k * ∫ τ in t..u, E τ) - 1)‖ ≤
      c1 * Real.exp 1 * (3 / β + c2 / β ^ 2 + 1) * η := by
  have ht0 : t ∈ Icc t x := ⟨le_rfl, htx⟩
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη t ht0)
  have hc2 : 0 ≤ c2 := (norm_nonneg _).trans (hP' t ht0)
  have hc1 : 0 ≤ c1 := (norm_nonneg _).trans (hosc t ht0)
  have hce : 0 ≤ c1 * Real.exp 1 * η := mul_nonneg (mul_nonneg hc1 (Real.exp_pos 1).le) hη0
  by_cases hk : 1 ≤ |k|
  · refine (osc_pert hc htx hx1 hPc hPd hP'c hEc hβ hre hP' hη hk hkη hosc).trans ?_
    have e : c1 * (2 * (Real.exp 1 * η / β)) +
        c1 * (Real.exp 1 * η / β + Real.exp 1 * η * c2 / β ^ 2) =
        c1 * Real.exp 1 * η * (3 / β + c2 / β ^ 2) := by ring
    rw [e]
    calc c1 * Real.exp 1 * η * (3 / β + c2 / β ^ 2)
        ≤ c1 * Real.exp 1 * η * (3 / β + c2 / β ^ 2 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hce
      _ = _ := by ring
  · push_neg at hk
    have hb : ∀ u ∈ Ι t x, ‖cexp (c * k * ∫ τ in t..u, P τ) *
        (cexp (c * k * ∫ τ in t..u, E τ) - 1)‖ ≤ c1 * (η * Real.exp 1) := by
      intro u hu
      rw [uIoc_of_le htx] at hu
      have hu' : u ∈ Icc t x := ⟨hu.1.le, hu.2⟩
      have hD' : ‖c * k * ∫ τ in t..u, E τ‖ ≤ |k| * η := by
        rw [norm_mul, norm_mul, hc, one_mul, Complex.norm_real, Real.norm_eq_abs]
        have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := u) (f := E)
          (C := η) fun τ hτ => by
            have := uIoc_subset_uIcc hτ
            rw [uIcc_of_le hu'.1] at this
            exact hη τ ⟨this.1, this.2.trans hu'.2⟩
        have hut : |u - t| ≤ 1 := by
          rw [abs_of_nonneg (by linarith [hu'.1])]; linarith [hu'.2]
        exact mul_le_mul_of_nonneg_left (hI.trans (mul_le_of_le_one_right hη0 hut)) (abs_nonneg k)
      have hD : ‖c * k * ∫ τ in t..u, E τ‖ ≤ η := hD'.trans (mul_le_of_le_one_left hη0 hk.le)
      have hD1 : ‖c * k * ∫ τ in t..u, E τ‖ ≤ 1 := hD'.trans hkη
      rw [norm_mul]
      refine mul_le_mul (hosc u hu') ((norm_cexp_sub_one_le _).trans ?_) (norm_nonneg _) hc1
      exact mul_le_mul hD (Real.exp_le_exp.2 hD1) (Real.exp_pos _).le hη0
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb
    refine this.trans ?_
    have hxt : |x - t| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; exact hx1
    have h3 : 1 ≤ 3 / β + c2 / β ^ 2 + 1 := by
      have : 0 ≤ 3 / β := by positivity
      have : 0 ≤ c2 / β ^ 2 := div_nonneg hc2 (sq_nonneg β)
      linarith
    calc c1 * (η * Real.exp 1) * |x - t| ≤ c1 * Real.exp 1 * η * 1 := by
          rw [show c1 * (η * Real.exp 1) = c1 * Real.exp 1 * η by ring]
          exact mul_le_mul_of_nonneg_left hxt hce
      _ ≤ c1 * Real.exp 1 * η * (3 / β + c2 / β ^ 2 + 1) := mul_le_mul_of_nonneg_left h3 hce
      _ = _ := by ring

lemma Ebar_pos' {M : Med} {μ Q : ℝ} (hZ : M.InZ μ Q) : 0 < 2 * (μ / Med.Ebar μ Q) := by
  have := hZ.hμ; have := hZ.hQ
  have hE : 0 < Med.Ebar μ Q := by unfold Med.Ebar; positivity
  positivity

/-- 截断核的被积函数 -/
noncomputable def KfT {a : ℝ} (T Tt : TS a) (t u k : ℝ) : ℂ :=
  k * (cexp (-Ap T Tt t u k) + cexp (Am T Tt t u k))

/-- 一侧估计的常数 -/
noncomputable def Cside (μ Q : ℝ) : ℝ :=
  c1D μ Q * Real.exp 1 * (3 / (2 * (μ / Med.Ebar μ Q)) +
    2 * c2D μ Q / (2 * (μ / Med.Ebar μ Q)) ^ 2 + 1)

/-- 截断阻抗与精确阻抗之差的界 `η = c_D / a^{m−1}` -/
noncomputable def etaT (μ Q K a : ℝ) (m : ℕ) : ℝ := cD μ Q K m / a ^ (m - 1)

section trunc
variable {a : ℝ} (T Tt : TS a) {M Mt : Med} {μ Q K : ℝ} {m : ℕ}
  (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q)
  (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
  (hqt : ContDiff ℝ (m + 1) Mt.q) (hKt : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i Mt.q x| ≤ K)
  (hm : 4 ≤ m) (ha0 : a0 μ Q K m ≤ a)
  (hd : ∀ k, |k| ≤ a → T.d k = pz M.q k 0) (hdt : ∀ k, |k| ≤ a → Tt.d k = pz Mt.q k 0)
include hZ hZt hq hK hqt hKt hm ha0 hd hdt

lemma side_plus {t x : ℝ} (ht0 : 0 ≤ t) (htx : t ≤ x) (hx1 : x ≤ 1) {k : ℝ} (hka : |k| ≤ a)
    (hkη : |k| * etaT μ Q K a m ≤ 1) :
    ‖∫ u in t..x, (cexp (-Ap T Tt t u k) - cexp (-Ape M Mt t u k))‖ ≤
      Cside μ Q * etaT μ Q K a m := by
  have hsub : ∀ u ∈ Icc t x, u ∈ Icc (0:ℝ) 1 := fun u hu => ⟨ht0.trans hu.1, hu.2.trans hx1⟩
  set P : ℝ → ℂ := fun τ => pzE M.q k τ + pzE Mt.q k τ with hP
  set E : ℝ → ℂ := fun τ => (T.p τ k + Tt.p τ k) - P τ with hE
  have hPc : Continuous P := (pzE_cont_τ hZ k).add (pzE_cont_τ hZt k)
  have hTc : Continuous fun τ => T.p τ k + Tt.p τ k :=
    (T.cp.comp (continuous_id.prodMk continuous_const)).add
      (Tt.cp.comp (continuous_id.prodMk continuous_const))
  have hEc : Continuous E := hTc.sub hPc
  set P' : ℝ → ℂ := fun τ => (I * k * ((1 + M.q τ : ℝ) : ℂ) - I * k * pzE M.q k τ ^ 2) +
    (I * k * ((1 + Mt.q τ : ℝ) : ℂ) - I * k * pzE Mt.q k τ ^ 2) with hP'
  have hqc : ∀ N : Med, Continuous fun x => (((1 + N.q x : ℝ)) : ℂ) := fun N =>
    continuous_ofReal.comp (continuous_const.add N.qc)
  have hP'c : Continuous P' :=
    ((continuous_const.mul (hqc M)).sub (continuous_const.mul ((pzE_cont_τ hZ k).pow 2))).add
      ((continuous_const.mul (hqc Mt)).sub (continuous_const.mul ((pzE_cont_τ hZt k).pow 2)))
  have hPd : ∀ u ∈ Ioo t x, HasDerivAt P (P' u) u := fun u hu => by
    have hu' : u ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_lt ht0 hu.1, lt_of_lt_of_le hu.2 hx1⟩
    exact (hasDerivAt_pzE hZ k hu').add (hasDerivAt_pzE hZt k hu')
  have hre : ∀ u ∈ Icc t x, 2 * (μ / Med.Ebar μ Q) ≤ ‖P u‖ := fun u hu => by
    have h1 := (pz_bound_real hZ k (hsub u hu)).2
    have h2 := (pz_bound_real hZt k (hsub u hu)).2
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [hP, Complex.add_re, pzE_eq k (hsub u hu)]
    linarith
  have hP'b : ∀ u ∈ Icc t x, ‖P' u‖ ≤ 2 * c2D μ Q := fun u hu => by
    have h1 := deriv_bound_real hZ k (hsub u hu)
    have h2 := deriv_bound_real hZt k (hsub u hu)
    simp only [hP', pzE_eq k (hsub u hu)]
    refine (norm_add_le _ _).trans ?_
    unfold c2D; linarith
  have hEb : ∀ u ∈ Icc t x, ‖E u‖ ≤ etaT μ Q K a m := fun u hu => by
    have h1 := ((Obs.prop24 T hZ hq hK hm ha0 hd (hsub u hu)).2 k hka).1
    have h2 := ((Obs.prop24 Tt hZt hqt hKt hm ha0 hdt (hsub u hu)).2 k hka).1
    have e : E u = (T.p u k - pz M.q k u) + (Tt.p u k - pz Mt.q k u) := by
      simp only [hE, hP, pzE_eq k (hsub u hu)]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    unfold etaT
    have : cD μ Q K m / 2 / a ^ (m - 1) + cD μ Q K m / 2 / a ^ (m - 1) =
      cD μ Q K m / a ^ (m - 1) := by ring
    linarith
  have hosc : ∀ u ∈ Icc t x, ‖cexp (-I * k * ∫ τ in t..u, P τ)‖ ≤ c1D μ Q := fun u hu => by
    have := norm_exp_negApe hZ hZt (hsub t ⟨le_rfl, htx⟩) (hsub u hu) k
    unfold Ape at this
    rwa [show -(I * (k:ℂ) * ∫ τ in t..u, (pzE M.q k τ + pzE Mt.q k τ)) =
      -I * k * ∫ τ in t..u, P τ by ring] at this
  have hc : ‖-I‖ = 1 := by rw [norm_neg, Complex.norm_I]
  have hmain := side_gen hc htx (by linarith) hPc hPd hP'c.continuousOn hEc
    (Ebar_pos' hZ) hre hP'b hEb hkη hosc
  have e : ∫ u in t..x, (cexp (-Ap T Tt t u k) - cexp (-Ape M Mt t u k)) =
      ∫ u in t..x, cexp (-I * k * ∫ τ in t..u, P τ) *
        (cexp (-I * k * ∫ τ in t..u, E τ) - 1) := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hsplit : ∫ τ in t..u, (T.p τ k + Tt.p τ k) =
        (∫ τ in t..u, P τ) + ∫ τ in t..u, E τ := by
      rw [← intervalIntegral.integral_add (hPc.intervalIntegrable _ _)
        (hEc.intervalIntegrable _ _)]
      congr 1; funext τ; simp only [hE]; ring
    have hA : -Ap T Tt t u k = -I * k * (∫ τ in t..u, P τ) + -I * k * ∫ τ in t..u, E τ := by
      rw [← mul_add, ← hsplit]; unfold Ap; ring
    have hB : -Ape M Mt t u k = -I * k * ∫ τ in t..u, P τ := by
      unfold Ape; first | ring | (simp only [hP]; ring)
    rw [hA, hB, Complex.exp_add]; ring
  rw [e]
  refine hmain.trans (le_of_eq ?_)
  unfold Cside; ring

end trunc

end PaperVerify.IM1

#print axioms PaperVerify.IM1.side_gen
#print axioms PaperVerify.IM1.side_plus
