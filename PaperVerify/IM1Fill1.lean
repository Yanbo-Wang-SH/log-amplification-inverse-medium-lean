import PaperVerify.IM1Thresh
import PaperVerify.IM1Global

/-!
# 补齐（一）：cor:global 的 `ε₀ = 0`；prop:lower 的“特别地”

* `cor_global_zero`：`d_q = d_{q̃}`（`k ≥ 0`）⇒ `q = q̃`（cor:bias 中令 `K → ∞`）；
  `cor_global_all`：`0 ≤ ε₀ ≤ ε̄` 时 `‖q − q̃‖_∞ ≤ Cε₀(1 + log(1/ε₀))`（`ε₀ = 0` 时右边为 0）。
* `prop_lower_two_sided`：同一个截断解上，对一切连续、共轭对称、`|ε| ≤ δ` 的数据，
  `‖𝓛_Kε‖_∞ ≤ Λδ(1 + log K)`；对 `ε⋆` 有 `‖𝓛_Kε⋆‖_{L²} ≥ cδ log K − Cδ`。
  `prop_lower_asymp`：`K` 充分大时两边都是 `δ log K` 的常数倍（`r = 2` 与 `r = ∞`）。
-/

open Complex Real MeasureTheory Set Filter Topology intervalIntegral
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen PaperVerify.Chen.Obs
open scoped ENNReal ComplexConjugate

namespace PaperVerify.IM1

variable {n0 Mq K0 : ℝ} {m : ℕ} {q0 q qt : ℝ → ℝ}

/-- **cor:global，`ε₀ = 0`**：数据在 `k ≥ 0` 上相同则介质相同 -/
theorem cor_global_zero (h : InQ n0 Mq (m + 1) q0 q) (ht : InQ n0 Mq (m + 1) q0 qt)
    (hn0 : 0 < n0) (hm : 4 ≤ m)
    (hq0 : ContDiff ℝ ((m + 1 : ℕ)) q0) (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0)
    (hd : ∀ k : ℝ, 0 ≤ k → dq q k = dq qt k) : ∀ x ∈ Icc (0:ℝ) 1, q x = qt x := by
  intro x hx
  by_contra hne
  have hpos : 0 < |q x - qt x| := abs_pos.2 (sub_ne_zero.2 hne)
  set a1v := max (Obs.a1 n0 (Mq + K0) (Mq + K0) m) (Ex.a6 n0 (Mq + K0) (Mq + K0) m)
  set c := 2 * Obs.cH n0 (Mq + K0) (Mq + K0) m
  have hm1 : (0:ℝ) < (m:ℝ) - 1 := by
    have : (4:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have ht0 : Tendsto (fun a : ℝ => c * a ^ (-((m:ℝ) - 1))) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop hm1).const_mul c
    rwa [mul_zero] at this
  obtain ⟨A, hA⟩ := eventually_atTop.1 ((tendsto_order.1 ht0).2 _ hpos)
  set a := max (max a1v 1) A
  have ha : a1v ≤ a := (le_max_left _ _).trans (le_max_left _ _)
  have ha1 : (1:ℝ) ≤ a := (le_max_right _ _).trans (le_max_left _ _)
  have hb := cor_bias h ht hn0 hm hq0 hK0 ha x hx
  have hcont : Continuous fun k : ℝ => dq q k - dq qt k :=
    (cont_dq h hn0 hm hq0 hK0).sub (cont_dq ht hn0 hm hq0 hK0)
  have hN := Nk_le hcont ha1 (ε0 := 0) (fun k hk => by rw [hd k hk.1, sub_self, norm_zero])
  have hN0 : 0 ≤ Nk (fun k : ℝ => dq q k - dq qt k) a := by
    unfold Nk; exact intervalIntegral.integral_nonneg (by linarith) fun k _ => by positivity
  have hNz : Nk (fun k : ℝ => dq q k - dq qt k) a = 0 := le_antisymm (by linarith) hN0
  rw [hNz, mul_zero, zero_add] at hb
  have e : (1:ℝ) - m = -((m:ℝ) - 1) := by ring
  rw [e] at hb
  have := hA a (le_max_right _ _)
  linarith

/-- **cor:global**，含 `ε₀ = 0` -/
theorem cor_global_all {ε0 : ℝ} (h : InQ n0 Mq (m + 1) q0 q) (ht : InQ n0 Mq (m + 1) q0 qt)
    (hn0 : 0 < n0) (hm : 4 ≤ m)
    (hq0 : ContDiff ℝ ((m + 1 : ℕ)) q0) (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0)
    (hε : 0 ≤ ε0) (hε' : ε0 ≤ kQ n0 (Mq + K0) (Mq + K0) m ^ (-((m:ℝ) - 1)))
    (hd : ∀ k : ℝ, 0 ≤ k → ‖dq q k - dq qt k‖ ≤ ε0) :
    ∀ x ∈ Icc (0:ℝ) 1, |q x - qt x| ≤
      CglobQ n0 (Mq + K0) (Mq + K0) m * (ε0 * (1 + Real.log (1 / ε0))) := by
  rcases eq_or_lt_of_le hε with h0 | hpos
  · subst h0
    intro x hx
    have hz := cor_global_zero h ht hn0 hm hq0 hK0 (fun k hk => by
      have := hd k hk; rw [norm_le_zero_iff, sub_eq_zero] at this; exact this) x hx
    rw [hz, sub_self, abs_zero]; simp
  · exact cor_global h ht hn0 hm hq0 hK0 hpos hε' hd

/-- **prop:lower** 的两边：同一个截断解上的上界（一切数据）与下界（`ε⋆`） -/
theorem prop_lower_two_sided {a δ : ℝ} (h : InQ n0 Mq (m + 1) q0 q) (hn0 : 0 < n0) (hm : 4 ≤ m)
    (hq0 : ContDiff ℝ ((m + 1 : ℕ)) q0) (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0)
    (ha : max (Obs.a2 n0 (Mq + K0) (Mq + K0) m) (Ex.a6 n0 (Mq + K0) (Mq + K0) m) ≤ a) (hδ : 0 ≤ δ) :
    ∃ T : TS a, (∀ k, T.d k = dq q k) ∧
      (∀ e : ℝ → ℂ, Continuous e → (∀ k, e (-k) = conj (e k)) → (∀ k ∈ Icc (0:ℝ) a, ‖e k‖ ≤ δ) →
        Nonempty (LinSol T e) ∧ ∀ L : LinSol T e, ∀ x ∈ Icc (0:ℝ) 1,
          |L.qd x| ≤ Lam (bC n0 (Mq + K0)) (c1C n0 (Mq + K0) (Mq + K0) m) (c2C n0 (Mq + K0) (Mq + K0) m)
            (c5C n0 (Mq + K0) (Mq + K0) m) (1 + (Mq + K0) + cH n0 (Mq + K0) (Mq + K0) m) *
            (δ * (1 + Real.log a))) ∧
      (∀ k, ‖estar T (bC n0 (Mq + K0)) δ k‖ ≤ δ) ∧
      ∃ L : LinSol T (estar T (bC n0 (Mq + K0)) δ),
        cLQ n0 (Mq + K0) m * δ * Real.log a - CLQ n0 (Mq + K0) m * δ ≤
          Real.sqrt (∫ x in (0:ℝ)..1, L.qd x ^ 2) := by
  have hs : 3 ≤ m + 1 := by omega
  set M := toMed h hn0 hs
  have hZ : M.InZ n0 (Mq + K0) := toMed_InZ h hn0 hs hq0 hK0
  have hq : ContDiff ℝ (m + 1) M.q := by exact_mod_cast h.1
  have hK := h.deriv_bound hq0 hK0
  obtain ⟨T, hT⟩ := Ex.ts_exists4 hZ hq hK hm ((le_max_right _ _).trans ha)
  have ha2 : Obs.a2 n0 (Mq + K0) (Mq + K0) m ≤ a := (le_max_left _ _).trans ha
  have haA : Obs.a1 n0 (Mq + K0) (Mq + K0) m ≤ a := (le_max_left _ _).trans ha2
  have ha0 : Obs.a0 n0 (Mq + K0) (Mq + K0) m ≤ a := (le_max_left _ _).trans haA
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha0
  obtain ⟨hB, hS, hC, -⟩ := chen_pkg T hZ hq hK hm haA hT
  have hμ := hZ.hμ
  have hQ := hZ.hQ
  have hE := Ebar_pos (M := M) hZ
  have hb : 0 < bC n0 (Mq + K0) := by unfold bC; positivity
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hk00 : (0:ℝ) ∈ Icc (-a) a := ⟨by linarith, by linarith⟩
  have hc2 : 0 ≤ c2C n0 (Mq + K0) (Mq + K0) m := (norm_nonneg _).trans (hB.der_p 0 h01 0 hk00)
  have hc5 : 0 ≤ c5C n0 (Mq + K0) (Mq + K0) m := (Cdec_nonneg hZ hq hK).trans (le_max_left _ _)
  have hcL := cL_nonneg hZ hq hK
  have hcH : 0 ≤ cH n0 (Mq + K0) (Mq + K0) m := by unfold cH; positivity
  have hs1 : 1 ≤ a ^ (m - 1) := one_le_pow₀ ha1
  have hn : ∀ x ∈ Icc (0:ℝ) 1, 1 + T.q x ≤ 1 + (Mq + K0) + cH n0 (Mq + K0) (Mq + K0) m := by
    intro x hx
    have hΔ := (prop24 T hZ hq hK hm ha0 (fun k _ => hT k) hx).1
    have h3 : cH n0 (Mq + K0) (Mq + K0) m / a ^ (m - 1) ≤ cH n0 (Mq + K0) (Mq + K0) m :=
      div_le_self hcH hs1
    linarith [(abs_le.1 hΔ).2, (abs_le.1 (hZ.b0 x hx)).2]
  refine ⟨T, fun k => hT k, fun e he hes heδ => ⟨linSol_exists T hS he hes, fun L x hx => ?_⟩,
    norm_estar_le T hb hδ, ?_⟩
  · have h1 := stab_lin L hB hS hC hm ha1 hc5 hb hc2 hn he hes x hx
    have h2 := Nk_le he ha1 heδ
    have hc1 : 0 ≤ c1C n0 (Mq + K0) (Mq + K0) m := by unfold c1C; positivity
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Lam_nonneg hb hc1 hc2 (by linarith)))
  · obtain ⟨L, hL⟩ := thm_lower_exists hZ hq hK hm ha2 T hT hδ
    exact ⟨L, by unfold cLQ CLQ; exact hL⟩

/-- `sqrt(∫₀¹ f²) ≤ B` 若 `|f| ≤ B`；连续函数在 `[0,1]` 上取到 `|f|` 的最大值 -/
lemma sqrt_int_sq_le {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ B) : Real.sqrt (∫ x in (0:ℝ)..1, f x ^ 2) ≤ B := by
  have h1 : ∫ x in (0:ℝ)..1, f x ^ 2 ≤ ∫ x in (0:ℝ)..1, B ^ 2 :=
    intervalIntegral.integral_mono_on zero_le_one ((hf.pow 2).intervalIntegrable _ _)
      intervalIntegrable_const fun x hx => by
        have := h x hx
        rw [← sq_abs (f x)]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  simp only [intervalIntegral.integral_const, sub_zero, one_smul, smul_eq_mul, one_mul] at h1
  calc Real.sqrt (∫ x in (0:ℝ)..1, f x ^ 2) ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt h1
    _ = B := Real.sqrt_sq hB

lemma exists_sup_ge {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ x ∈ Icc (0:ℝ) 1, Real.sqrt (∫ x in (0:ℝ)..1, f x ^ 2) ≤ |f x| := by
  obtain ⟨x0, hx0, hmax⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, ⟨le_rfl, zero_le_one⟩⟩ (continuous_abs.comp hf).continuousOn
  exact ⟨x0, hx0, sqrt_int_sq_le hf (abs_nonneg _) fun x hx => hmax hx⟩

/-- **prop:lower，“特别地”**：`K` 充分大时 `sup_{|ε|≤δ}‖𝓛_Kε‖_r ≍ δ log K`（`r = 2, ∞`）。
上界对一切连续、共轭对称、`|ε| ≤ δ` 的数据成立；下界由 `ε⋆` 达到。 -/
theorem prop_lower_asymp (h : InQ n0 Mq (m + 1) q0 q) (hn0 : 0 < n0) (hm : 4 ≤ m)
    (hq0 : ContDiff ℝ ((m + 1 : ℕ)) q0) (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0) :
    ∃ c C a1 : ℝ, 0 < c ∧ ∀ a, a1 ≤ a → ∀ δ, 0 < δ →
      ∃ T : TS a, (∀ k, T.d k = dq q k) ∧
        (∀ e : ℝ → ℂ, Continuous e → (∀ k, e (-k) = conj (e k)) → (∀ k ∈ Icc (0:ℝ) a, ‖e k‖ ≤ δ) →
          Nonempty (LinSol T e) ∧ ∀ L : LinSol T e,
            (∀ x ∈ Icc (0:ℝ) 1, |L.qd x| ≤ C * δ * Real.log a) ∧
            Real.sqrt (∫ x in (0:ℝ)..1, L.qd x ^ 2) ≤ C * δ * Real.log a) ∧
        (∀ k, ‖estar T (bC n0 (Mq + K0)) δ k‖ ≤ δ) ∧
        ∃ L : LinSol T (estar T (bC n0 (Mq + K0)) δ),
          c * δ * Real.log a ≤ Real.sqrt (∫ x in (0:ℝ)..1, L.qd x ^ 2) ∧
          ∃ x ∈ Icc (0:ℝ) 1, c * δ * Real.log a ≤ |L.qd x| := by
  have hs : 3 ≤ m + 1 := by omega
  set M := toMed h hn0 hs
  have hZ : M.InZ n0 (Mq + K0) := toMed_InZ h hn0 hs hq0 hK0
  have hq : ContDiff ℝ (m + 1) M.q := by exact_mod_cast h.1
  have hK := h.deriv_bound hq0 hK0
  set aR := max (Obs.a2 n0 (Mq + K0) (Mq + K0) m) (Ex.a6 n0 (Mq + K0) (Mq + K0) m)
  -- 常数的符号（借助一个参考截断解）
  obtain ⟨T0, hT0⟩ := Ex.ts_exists4 hZ hq hK hm (le_max_right _ _ : Ex.a6 n0 (Mq + K0) (Mq + K0) m ≤ aR)
  have haR1 : Obs.a1 n0 (Mq + K0) (Mq + K0) m ≤ aR := (le_max_left _ _).trans (le_max_left _ _)
  have haR0 : 1 ≤ aR := (le_max_left _ _).trans ((le_max_left _ _).trans haR1)
  obtain ⟨hB0, -, -, -⟩ := chen_pkg T0 hZ hq hK hm haR1 hT0
  have hμ := hZ.hμ
  have hQ := hZ.hQ
  have hE := Ebar_pos (M := M) hZ
  have hb : 0 < bC n0 (Mq + K0) := by unfold bC; positivity
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hc2 : 0 ≤ c2C n0 (Mq + K0) (Mq + K0) m :=
    (norm_nonneg _).trans (hB0.der_p 0 h01 0 ⟨by linarith, by linarith⟩)
  have hc5 : 0 ≤ c5C n0 (Mq + K0) (Mq + K0) m := (Cdec_nonneg hZ hq hK).trans (le_max_left _ _)
  have hcL := cL_nonneg hZ hq hK
  have hcH : 0 ≤ cH n0 (Mq + K0) (Mq + K0) m := by unfold cH; positivity
  have hc1 : 0 ≤ c1C n0 (Mq + K0) (Mq + K0) m := by unfold c1C; positivity
  set Λ := Lam (bC n0 (Mq + K0)) (c1C n0 (Mq + K0) (Mq + K0) m) (c2C n0 (Mq + K0) (Mq + K0) m)
    (c5C n0 (Mq + K0) (Mq + K0) m) (1 + (Mq + K0) + cH n0 (Mq + K0) (Mq + K0) m) with hΛd
  have hΛ : 0 ≤ Λ := Lam_nonneg hb hc1 hc2 (by linarith)
  have hBC : 0 < BC n0 (Mq + K0) := by unfold BC; linarith
  have hCK : 0 ≤ CK (c1C n0 (Mq + K0) (Mq + K0) m) (c5C n0 (Mq + K0) (Mq + K0) m) := by
    unfold CK; positivity
  have hcLQ : 0 < cLQ n0 (Mq + K0) m := by
    unfold cLQ Bao.cL x0L
    have : 0 < 1 / (1 + 2 * BC n0 (Mq + K0) * CK (c1C n0 (Mq + K0) (Mq + K0) m)
        (c5C n0 (Mq + K0) (Mq + K0) m) * Λ) := by positivity
    have := Real.sqrt_pos.2 this
    positivity
  set cc := cLQ n0 (Mq + K0) m / 2
  set CC := CLQ n0 (Mq + K0) m
  refine ⟨cc, 2 * Λ, max aR (max (Real.exp 1) (Real.exp (CC / cc))), by positivity,
    fun a ha δ hδ => ?_⟩
  have haR : aR ≤ a := (le_max_left _ _).trans ha
  have hae : Real.exp 1 ≤ a := (le_max_left _ _).trans ((le_max_right _ _).trans ha)
  have haC : Real.exp (CC / cc) ≤ a := (le_max_right _ _).trans ((le_max_right _ _).trans ha)
  have hapos : 0 < a := lt_of_lt_of_le (Real.exp_pos 1) hae
  have hlog1 : 1 ≤ Real.log a := by rw [← Real.exp_le_exp, Real.exp_log hapos]; exact hae
  have hlogC : CC / cc ≤ Real.log a := by rw [← Real.exp_le_exp, Real.exp_log hapos]; exact haC
  obtain ⟨T, hT, hup, hest, L, hL⟩ := prop_lower_two_sided h hn0 hm hq0 hK0 haR hδ.le
  have hcc : 0 < cc := by positivity
  refine ⟨T, hT, fun e he hes heδ => ⟨(hup e he hes heδ).1, fun L' => ?_⟩, hest, L, ?_⟩
  · have hb' : Λ * (δ * (1 + Real.log a)) ≤ 2 * Λ * δ * Real.log a := by
      have : δ * (1 + Real.log a) ≤ δ * (2 * Real.log a) :=
        mul_le_mul_of_nonneg_left (by linarith) hδ.le
      calc Λ * (δ * (1 + Real.log a)) ≤ Λ * (δ * (2 * Real.log a)) :=
            mul_le_mul_of_nonneg_left this hΛ
        _ = 2 * Λ * δ * Real.log a := by ring
    have hpt : ∀ x ∈ Icc (0:ℝ) 1, |L'.qd x| ≤ 2 * Λ * δ * Real.log a := fun x hx =>
      ((hup e he hes heδ).2 L' x hx).trans hb'
    exact ⟨hpt, sqrt_int_sq_le L'.cqd (by positivity) hpt⟩
  · have hlow : cc * δ * Real.log a ≤ Real.sqrt (∫ x in (0:ℝ)..1, L.qd x ^ 2) := by
      have h1 : CC ≤ cc * Real.log a := by rwa [div_le_iff₀ hcc, mul_comm] at hlogC
      have h2 : CC * δ ≤ cc * δ * Real.log a := by
        have := mul_le_mul_of_nonneg_right h1 hδ.le; linarith [show cc * Real.log a * δ = cc * δ * Real.log a by ring]
      have h3 : cLQ n0 (Mq + K0) m = 2 * cc := by simp only [cc]; ring
      rw [h3] at hL
      linarith
    obtain ⟨x, hx, hxs⟩ := exists_sup_ge L.cqd
    exact ⟨hlow, x, hx, hlow.trans hxs⟩

end PaperVerify.IM1

#print axioms PaperVerify.IM1.cor_global_zero
#print axioms PaperVerify.IM1.cor_global_all
#print axioms PaperVerify.IM1.prop_lower_two_sided
#print axioms PaperVerify.IM1.prop_lower_asymp
