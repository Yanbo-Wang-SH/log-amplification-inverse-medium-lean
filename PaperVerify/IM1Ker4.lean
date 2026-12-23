import PaperVerify.IM1Ker3

/-!
# lem:kernels(i)：精确核 `Bᵉ` 的定义、连续性与有界性

* `tri_swap`：三角形上的 Fubini，`∫₀ᵀ∫₀ˢ H(s,t)dtds = ∫₀ᵀ∫ₜᵀ H(s,t)dsdt`；
* `cont_Kf3`：`Kf` 对 `(t,u,k)` 联合连续；
* `contOn_Kim`：`Kim` 在 `[0,1]²` 上连续（`∫₀ᵃ Im Kf` 一致逼近，由 `Kim_tail`）；
* `Bex x t = −(4/π)∫ₜˣ Kim(t,u)du`，即 `(2i/π)∫ₜˣ 𝒦ᵉ(u,t)du`（`𝒦ᵉ = 2i Kim`）：实值，
  `abs_Bex_le`：`|Bᵉ| ≤ (4/π) C_Kim`；
* `int_Bex_swap`：`∫₀ˣ∫₀ˢ κ(s,t)f(t)dtds = ∫₀ˣ Bᵉ(x,t)f(t)dt`，`κ(s,t) = −(4/π)Kim(t,s)`。
-/

open Complex Set MeasureTheory intervalIntegral Filter Topology
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen
open scoped ComplexConjugate Real

namespace PaperVerify.IM1

/-- 三角形上的 Fubini -/
theorem tri_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : ℝ → ℝ → E} (hH : Continuous (Function.uncurry H)) {T : ℝ} (hT : 0 ≤ T) :
    ∫ s in (0:ℝ)..T, ∫ t in (0:ℝ)..s, H s t = ∫ t in (0:ℝ)..T, ∫ s in t..T, H s t := by
  set μ : Measure ℝ := volume.restrict (Ioc (0:ℝ) T) with hμ
  set S : Set (ℝ × ℝ) := {p | p.2 ≤ p.1} with hS
  have hSm : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  set F : ℝ × ℝ → E := S.indicator (Function.uncurry H) with hF
  have hHint : Integrable (Function.uncurry H) (μ.prod μ) := by
    rw [hμ, Measure.prod_restrict]
    exact (hH.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hFint : Integrable F (μ.prod μ) := hHint.indicator hSm
  have hswap := integral_integral_swap (f := fun s r => F (s, r)) hFint
  have hL : ∀ s ∈ Ioc (0:ℝ) T, ∫ r, F (s, r) ∂μ = ∫ r in (0:ℝ)..s, H s r := by
    intro s hs
    have e : (fun r => F (s, r)) = fun r => (Iic s).indicator (fun r => H s r) r := by
      funext r
      simp only [hF, Set.indicator_apply, hS, Set.mem_setOf_eq, Set.mem_Iic,
        Function.uncurry_apply_pair]
    rw [e, intervalIntegral.integral_of_le hs.1.le, hμ,
      setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right hs.2]
  have hR : ∀ r ∈ Ioc (0:ℝ) T, ∫ s, F (s, r) ∂μ = ∫ s in r..T, H s r := by
    intro r hr
    have e : (fun s => F (s, r)) = fun s => (Ici r).indicator (fun s => H s r) s := by
      funext s
      simp only [hF, Set.indicator_apply, hS, Set.mem_setOf_eq, Set.mem_Ici,
        Function.uncurry_apply_pair]
    have hset : Ioc (0:ℝ) T ∩ Ici r = Icc r T := by
      ext x
      simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨lt_of_lt_of_le hr.1 h1, h2⟩, h1⟩
    rw [e, hμ, setIntegral_indicator measurableSet_Ici, hset, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hr.2]
  calc ∫ s in (0:ℝ)..T, ∫ t in (0:ℝ)..s, H s t
      = ∫ s, ∫ r, F (s, r) ∂μ ∂μ := by
        rw [intervalIntegral.integral_of_le hT, hμ]
        exact setIntegral_congr_fun measurableSet_Ioc (fun s hs => (hL s hs).symm)
    _ = ∫ r, ∫ s, F (s, r) ∂μ ∂μ := hswap
    _ = ∫ t in (0:ℝ)..T, ∫ s in t..T, H s t := by
        rw [intervalIntegral.integral_of_le hT, hμ]
        exact setIntegral_congr_fun measurableSet_Ioc hR

/-- `(t,u,k) ↦ ∫ₜᵘ P(k,τ)dτ` 连续 -/
lemma cont_int_tu {P : ℝ → ℝ → ℂ} (hP : Continuous fun p : ℝ × ℝ => P p.1 p.2) :
    Continuous fun w : ℝ × ℝ × ℝ => ∫ τ in w.1..w.2.1, P w.2.2 τ := by
  have hF : Continuous (Function.uncurry fun (w : ℝ × ℝ × ℝ) (τ : ℝ) => P w.2.2 τ) :=
    hP.comp ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
  have h1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
    (a₀ := 0) hF (continuous_fst.comp continuous_snd : Continuous fun w : ℝ × ℝ × ℝ => w.2.1)
  have h2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
    (a₀ := 0) hF (continuous_fst : Continuous fun w : ℝ × ℝ × ℝ => w.1)
  have e : (fun w : ℝ × ℝ × ℝ => ∫ τ in w.1..w.2.1, P w.2.2 τ) =
      fun w => (∫ τ in (0:ℝ)..w.2.1, P w.2.2 τ) - ∫ τ in (0:ℝ)..w.1, P w.2.2 τ := by
    funext w
    have hc : Continuous fun τ => P w.2.2 τ := hP.comp (continuous_const.prodMk continuous_id)
    rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  rw [e]; exact h1.sub h2

variable {M Mt : Med} {μ Q K : ℝ} {m : ℕ}

attribute [local irreducible] Kf Kim

lemma cont_Kf3 (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q) :
    Continuous fun w : ℝ × ℝ × ℝ => Kf M Mt w.1 w.2.1 w.2.2 := by
  have hk : Continuous fun w : ℝ × ℝ × ℝ => ((w.2.2 : ℝ) : ℂ) :=
    continuous_ofReal.comp (continuous_snd.comp continuous_snd)
  have hA : Continuous fun w : ℝ × ℝ × ℝ => Ape M Mt w.1 w.2.1 w.2.2 := by
    unfold Ape
    exact (continuous_const.mul hk).mul
      (cont_int_tu (P := fun k τ => pzE M.q k τ + pzE Mt.q k τ)
        ((continuous_pzE hZ).add (continuous_pzE hZt)))
  have hB : Continuous fun w : ℝ × ℝ × ℝ => Ame M Mt w.1 w.2.1 w.2.2 := by
    unfold Ame
    have hr : ∀ {N : Med}, N.InZ μ Q →
        Continuous fun p : ℝ × ℝ => pzE (Med.refl N).q p.1 (1 - p.2) := fun hN =>
      (continuous_pzE hN.refl).comp (continuous_fst.prodMk (continuous_const.sub continuous_snd))
    exact (continuous_const.mul hk).mul
      (cont_int_tu (P := fun k τ => pzE (Med.refl M).q k (1 - τ) + pzE (Med.refl Mt).q k (1 - τ))
        ((hr hZ).add (hr hZt)))
  unfold Kf
  exact hk.mul (hA.neg.cexp.add hB.cexp)

section bounds
variable (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q)
    (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
    (hqt : ContDiff ℝ (m + 1) Mt.q) (hKt : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i Mt.q x| ≤ K)
    (hm : 4 ≤ m)
include hZ hZt hq hK hqt hKt hm

/-- `Kim` 在 `[0,1]²` 上连续 -/
lemma contOn_Kim :
    ContinuousOn (fun w : ℝ × ℝ => Kim M Mt w.1 w.2) (Icc 0 1 ×ˢ Icc 0 1) := by
  set F : ℕ → ℝ × ℝ → ℝ := fun n w => ∫ k in (0:ℝ)..((n:ℝ) + 1), (Kf M Mt w.1 w.2 k).im
    with hFdef
  have hFc : ∀ n, Continuous (F n) := fun n => by
    have h3 := cont_Kf3 hZ hZt
    have hmap : Continuous fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.1.2, p.2) := by fun_prop
    have h4 : Continuous fun p : (ℝ × ℝ) × ℝ => Kf M Mt p.1.1 p.1.2 p.2 := h3.comp hmap
    have h5 : Continuous fun p : (ℝ × ℝ) × ℝ => (Kf M Mt p.1.1 p.1.2 p.2).im :=
      Complex.continuous_im.comp h4
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (w : ℝ × ℝ) (k : ℝ) => (Kf M Mt w.1 w.2 k).im) h5 _ _
  have hm3 : (0:ℝ) < m - 3 := by
    have : (4:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hlim : Tendsto (fun n : ℕ => CKf μ Q K m * (((n:ℝ) + 1) ^ ((3:ℝ) - m) / ((m:ℝ) - 3)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n:ℝ) + 1)) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have h2 := (tendsto_rpow_neg_atTop hm3).comp h1
    have h3 := (h2.div_const ((m:ℝ) - 3)).const_mul (CKf μ Q K m)
    simp only [zero_div, mul_zero] at h3
    refine h3.congr fun n => ?_
    simp only [Function.comp_apply, neg_sub]
  refine TendstoUniformlyOn.continuousOn (F := F) (p := atTop) ?_
    ((Eventually.of_forall (f := atTop) fun n => (hFc n).continuousOn).frequently)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_order.1 hlim).2 ε hε] with n hn
  intro w hw
  rw [Real.dist_eq, abs_sub_comm]
  have hn1 : (1:ℝ) ≤ (n:ℝ) + 1 := by have := n.cast_nonneg (α := ℝ); linarith
  exact lt_of_le_of_lt (Kim_tail hZ hZt hq hK hqt hKt hm hw.1 hw.2 (a := (n:ℝ) + 1) hn1) hn

end bounds

/-- 把 `Kim` 用 `projIcc` 延拓到全平面 -/
noncomputable def KimC (M Mt : Med) (t u : ℝ) : ℝ :=
  Kim M Mt (projIcc 0 1 zero_le_one t) (projIcc 0 1 zero_le_one u)

attribute [local irreducible] KimC

lemma KimC_eq {t u : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    KimC M Mt t u = Kim M Mt t u := by
  simp only [KimC, projIcc_of_mem zero_le_one ht, projIcc_of_mem zero_le_one hu]

/-- `|Kim|` 的界 -/
noncomputable def CKim (μ Q K : ℝ) (m : ℕ) : ℝ := 2 * c1D μ Q + CKf μ Q K m / ((m:ℝ) - 3)

/-- 精确核 `Bᵉ(x,t) = −(4/π)∫ₜˣ Kim(t,u)du = (2i/π)∫ₜˣ 𝒦ᵉ(u,t)du` -/
noncomputable def Bex (M Mt : Med) (x t : ℝ) : ℝ := -(4 / π) * ∫ u in t..x, Kim M Mt t u

/-- `Bᵉ` 与论文 (eq:Bexact) 的写法一致：`(2i/π)∫ₜˣ 2i·Kim` -/
lemma Bex_spec (x t : ℝ) :
    ((Bex M Mt x t : ℝ) : ℂ) = 2 * I / π * ∫ u in t..x, 2 * I * (Kim M Mt t u : ℂ) := by
  have e : ∫ u in t..x, 2 * I * (Kim M Mt t u : ℂ) =
      2 * I * ((∫ u in t..x, Kim M Mt t u : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  rw [e]
  unfold Bex
  rw [ofReal_mul, ofReal_neg, ofReal_div, ofReal_ofNat]
  set J : ℂ := ((∫ u in t..x, Kim M Mt t u : ℝ) : ℂ)
  have hI : I * I = -1 := I_mul_I
  have h2 : 2 * I / (π:ℂ) * (2 * I * J) = (I * I) * (4 / π * J) := by ring
  rw [h2, hI]; ring

section bounds2
variable (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q)
    (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
    (hqt : ContDiff ℝ (m + 1) Mt.q) (hKt : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i Mt.q x| ≤ K)
    (hm : 4 ≤ m)
include hZ hZt hq hK hqt hKt hm

lemma continuous_KimC : Continuous fun w : ℝ × ℝ => KimC M Mt w.1 w.2 := by
  have hp : Continuous fun w : ℝ × ℝ =>
      ((projIcc (0:ℝ) 1 zero_le_one w.1 : ℝ), (projIcc (0:ℝ) 1 zero_le_one w.2 : ℝ)) :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
  unfold KimC
  exact (contOn_Kim hZ hZt hq hK hqt hKt hm).comp_continuous hp
    (fun w => ⟨(projIcc (0:ℝ) 1 zero_le_one w.1).2, (projIcc (0:ℝ) 1 zero_le_one w.2).2⟩)

lemma abs_KimC_le (t u : ℝ) : |KimC M Mt t u| ≤ CKim μ Q K m := by
  unfold KimC
  exact abs_Kim_le hZ hZt hq hK hqt hKt hm (projIcc 0 1 zero_le_one t).2 (projIcc 0 1 zero_le_one u).2

lemma CKim_nonneg : 0 ≤ CKim μ Q K m := (abs_nonneg _).trans (abs_KimC_le hZ hZt hq hK hqt hKt hm 0 0)

/-- **lem:kernels(i)**：`|Bᵉ(x,t)| ≤ (4/π) C_Kim`（`t, x ∈ [0,1]`） -/
theorem abs_Bex_le {x t : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    |Bex M Mt x t| ≤ 4 / π * CKim μ Q K m := by
  unfold Bex
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := x)
    (f := fun u => Kim M Mt t u) (C := CKim μ Q K m) fun u hu => by
      have hu' : u ∈ Icc (0:ℝ) 1 := uIcc_subset_Icc ht hx (uIoc_subset_uIcc hu)
      rw [Real.norm_eq_abs, ← KimC_eq ht hu']
      exact abs_KimC_le hZ hZt hq hK hqt hKt hm t u
  rw [Real.norm_eq_abs] at h
  have hxt : |x - t| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, ht.1, ht.2]
  have hC := CKim_nonneg hZ hZt hq hK hqt hKt hm
  have hπ : 0 < 4 / π := div_pos (by norm_num) Real.pi_pos
  rw [abs_mul, abs_neg, abs_of_pos hπ]
  refine mul_le_mul_of_nonneg_left (h.trans ?_) hπ.le
  calc CKim μ Q K m * |x - t| ≤ CKim μ Q K m * 1 := mul_le_mul_of_nonneg_left hxt hC
    _ = _ := mul_one _

/-- 双重积分形式 ⇔ `Bᵉ` 形式 -/
theorem int_Bex_swap {f : ℝ → ℝ} (hf : Continuous f) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∫ s in (0:ℝ)..x, ∫ t in (0:ℝ)..s, -(4 / π) * KimC M Mt t s * f t =
      ∫ t in (0:ℝ)..x, Bex M Mt x t * f t := by
  have hc := continuous_KimC hZ hZt hq hK hqt hKt hm
  have hH : Continuous (Function.uncurry fun s t : ℝ => -(4 / π) * KimC M Mt t s * f t) :=
    (continuous_const.mul (hc.comp continuous_swap)).mul (hf.comp continuous_snd)
  rw [tri_swap hH hx.1]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hx.1] at ht
  have ht1 : t ∈ Icc (0:ℝ) 1 := ⟨ht.1, ht.2.trans hx.2⟩
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  have e2 : ∫ s in t..x, KimC M Mt t s = ∫ s in t..x, Kim M Mt t s :=
    intervalIntegral.integral_congr fun u hu => KimC_eq ht1 (uIcc_subset_Icc ht1 hx hu)
  rw [e2]
  unfold Bex
  rfl

end bounds2

end PaperVerify.IM1

#print axioms PaperVerify.IM1.abs_Bex_le
#print axioms PaperVerify.IM1.int_Bex_swap
#print axioms PaperVerify.IM1.Bex_spec
