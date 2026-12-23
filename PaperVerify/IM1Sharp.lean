import PaperVerify.IM1Linf

/-!
# IM1 v11：cor:sharp（上下界匹配）

对 `K = a ≥ k_𝒬`，`Θ K^{2-s} ≤ δ ≤ δ̄`（`K^{2-s} = 1/a^{m-1}`）：
* `sharp_upper`：任一对 `q, q̃ ∈ 𝒬`，`sup_{|k|≤K}|d_q - d_{q̃}| ≤ δ`，其截断解满足
  `‖q_K - q̃_K‖_{L^p} ≤ C δ min(p, log 1/δ)`（`2 ≤ p < ∞`）与 `‖q_K - q̃_K‖_∞ ≤ C δ log(1/δ)`；
* `cor_sharp`：再加上由 prop:Linf 构造的一对，使下界 `c δ min(p, log 1/δ)` 成立。
于是 v11 中的上确界夹在两者之间。
-/

open Complex Set MeasureTheory intervalIntegral
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen PaperVerify.Chen.Obs

namespace PaperVerify.IM1

lemma pow_root {x : ℝ} {n : ℕ} (hx : 0 ≤ x) (hn : n ≠ 0) : (x ^ n) ^ ((n:ℝ)⁻¹) = x := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_rpow_inv hx (by exact_mod_cast hn)

lemma root_pow {x : ℝ} {n : ℕ} (hx : 0 ≤ x) (hn : n ≠ 0) : (x ^ ((n:ℝ)⁻¹)) ^ n = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, inv_mul_cancel₀ (by exact_mod_cast hn), Real.rpow_one]

/-- 任一以 `d_q` 为数据的截断解：`|q_K - q| ≤ c K^{2-s}` -/
lemma trunc_close {n0 Mq K0 a : ℝ} {m : ℕ} {q0 q : ℝ → ℝ} (h : InQ n0 Mq (m + 1) q0 q)
    (hn0 : 0 < n0) (hm : 4 ≤ m) (hq0 : ContDiff ℝ ((m + 1 : ℕ)) q0)
    (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0)
    (ha : Obs.a1 n0 (Mq + K0) (Mq + K0) m ≤ a) (T : TS a) (hd : ∀ k, T.d k = dq q k) :
    ∀ x ∈ Icc (0:ℝ) 1, |T.q x - q x| ≤ cH n0 (Mq + K0) (Mq + K0) m / a ^ (m - 1) := fun x hx => by
  have hs : 3 ≤ m + 1 := by omega
  exact (Obs.prop24 (M := toMed h hn0 hs) T (toMed_InZ h hn0 hs hq0 hK0) (by exact_mod_cast h.1)
    (h.deriv_bound hq0 hK0) hm ((le_max_left _ _).trans ha) (fun k _ => hd k) hx).1

/-- prop:stab 的常数 `Λ` -/
noncomputable def LamQ (μ R : ℝ) (m : ℕ) : ℝ :=
  Lam (bC μ R) (c1C μ R R m) (c2C μ R R m) (c5C μ R R m) (1 + R + cH μ R R m)
/-- `L^∞` 上界的常数 -/
noncomputable def CinfQ (μ R : ℝ) (m : ℕ) : ℝ := 4 * cH μ R R m + 2 * LamQ μ R m
/-- cor:sharp 上界的常数（再乘 `3/2`） -/
noncomputable def Cu0 (μ R : ℝ) (m : ℕ) : ℝ := max (max (CLpQ μ R m) (CinfQ μ R m)) 1

set_option maxHeartbeats 800000 in
/-- **cor:sharp，上界** -/
theorem sharp_upper {n0 Mq K0 a δ : ℝ} {m : ℕ} {q0 q qt : ℝ → ℝ}
    (h : InQ n0 Mq (m + 1) q0 q) (ht : InQ n0 Mq (m + 1) q0 qt) (hn0 : 0 < n0) (hm : 4 ≤ m)
    (hq0 : ContDiff ℝ ((m + 1 : ℕ)) q0) (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0)
    (ha : kQ n0 (Mq + K0) (Mq + K0) m ≤ a) (hΘ : 1 / a ^ (m - 1) ≤ δ)
    (hδe : δ ≤ Real.exp (-2)) (hδk : δ ≤ 1 / kQ n0 (Mq + K0) (Mq + K0) m ^ (m - 1))
    (T Tt : TS a) (hd : ∀ k, T.d k = dq q k) (hdt : ∀ k, Tt.d k = dq qt k)
    (hδ : ∀ k ∈ Icc (-a) a, ‖dq q k - dq qt k‖ ≤ δ) :
    (∀ p : ℝ, 2 ≤ p → (∫ x in (0:ℝ)..1, |T.q x - Tt.q x| ^ p) ^ (1 / p) ≤
        3 / 2 * Cu0 n0 (Mq + K0) m * δ * min p (Real.log (1 / δ))) ∧
    ∀ x ∈ Icc (0:ℝ) 1, |T.q x - Tt.q x| ≤ 3 / 2 * Cu0 n0 (Mq + K0) m * δ * Real.log (1 / δ) := by
  have hs : 3 ≤ m + 1 := by omega
  have hZ := toMed_InZ h hn0 hs hq0 hK0
  have hZt := toMed_InZ ht hn0 hs hq0 hK0
  have hkQ1 : (1:ℝ) ≤ kQ n0 (Mq + K0) (Mq + K0) m := le_max_left _ _
  have hk16 : max (Obs.a1 n0 (Mq + K0) (Mq + K0) m) (Ex.a6 n0 (Mq + K0) (Mq + K0) m) ≤
      kQ n0 (Mq + K0) (Mq + K0) m := le_max_right _ _
  have ha1 : (1:ℝ) ≤ a := hkQ1.trans ha
  have hapos : 0 < a := by linarith
  have haA : Obs.a1 n0 (Mq + K0) (Mq + K0) m ≤ a := ((le_max_left _ _).trans hk16).trans ha
  have hapow : 0 < a ^ (m - 1) := pow_pos hapos _
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hΘ
  have hL : 2 ≤ Real.log (1 / δ) := by
    have h1 : Real.log δ ≤ -2 := by
      have := Real.log_le_log hδ0 hδe
      rwa [Real.log_exp] at this
    rw [one_div, Real.log_inv]
    linarith
  have he2 : Real.exp (-2) ≤ 1 := by
    have := Real.exp_le_exp.2 (show (-2:ℝ) ≤ 0 by norm_num)
    rwa [Real.exp_zero] at this
  -- 常数的符号
  obtain ⟨hB, -, -, -⟩ := Obs.chen_pkg (M := toMed h hn0 hs) T hZ (by exact_mod_cast h.1)
    (h.deriv_bound hq0 hK0) hm haA hd
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hk00 : (0:ℝ) ∈ Icc (-a) a := ⟨by linarith, by linarith⟩
  have hc2 : 0 ≤ Obs.c2C n0 (Mq + K0) (Mq + K0) m := (norm_nonneg _).trans (hB.der_p 0 h01 0 hk00)
  have hμ := hZ.hμ
  have hQ := hZ.hQ
  have hb : 0 < Obs.bC n0 (Mq + K0) := by unfold Obs.bC Med.Ebar; positivity
  have hc1 : 0 ≤ Obs.c1C n0 (Mq + K0) (Mq + K0) m := by unfold Obs.c1C Med.Ebar; positivity
  have hcH : 0 ≤ Obs.cH n0 (Mq + K0) (Mq + K0) m := by
    have := Obs.cL_nonneg hZ (by exact_mod_cast h.1) (h.deriv_bound hq0 hK0)
    unfold Obs.cH
    positivity
  have hΛ : 0 ≤ LamQ n0 (Mq + K0) m := Lam_nonneg hb hc1 hc2 (by positivity)
  have hCinf : 0 ≤ CinfQ n0 (Mq + K0) m := by unfold CinfQ; linarith
  have hCu1 : (1:ℝ) ≤ Cu0 n0 (Mq + K0) m := le_max_right _ _
  have hCinfCu : CinfQ n0 (Mq + K0) m ≤ Cu0 n0 (Mq + K0) m := (le_max_right _ _).trans (le_max_left _ _)
  have hCLpCu : CLpQ n0 (Mq + K0) m ≤ Cu0 n0 (Mq + K0) m := (le_max_left _ _).trans (le_max_left _ _)
  -- `K' = δ^{-1/(m-1)}`
  have hn : m - 1 ≠ 0 := by omega
  set K' : ℝ := (1 / δ) ^ (((m - 1 : ℕ) : ℝ)⁻¹) with hK'def
  have hK'le : K' ≤ a := by
    have h1 : 1 / δ ≤ a ^ (m - 1) := by
      have h0 := hΘ
      rw [div_le_iff₀ hapow] at h0
      rw [div_le_iff₀ hδ0]
      linarith
    have := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0:ℝ) ≤ ((m - 1 : ℕ) : ℝ)⁻¹)
    rwa [pow_root hapos.le hn] at this
  have hK'ge : kQ n0 (Mq + K0) (Mq + K0) m ≤ K' := by
    have hkpos : 0 < kQ n0 (Mq + K0) (Mq + K0) m := by linarith
    have hkp : 0 < kQ n0 (Mq + K0) (Mq + K0) m ^ (m - 1) := pow_pos hkpos _
    have h1 : kQ n0 (Mq + K0) (Mq + K0) m ^ (m - 1) ≤ 1 / δ := by
      have h0 := hδk
      rw [le_div_iff₀ hkp] at h0
      rw [le_div_iff₀ hδ0]
      linarith
    have := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0:ℝ) ≤ ((m - 1 : ℕ) : ℝ)⁻¹)
    rwa [pow_root hkpos.le hn] at this
  have hK'1 : 1 ≤ K' := hkQ1.trans hK'ge
  have hK'pos : 0 < K' := by linarith
  have hK'pow : K' ^ ((1:ℝ) - m) = δ := by
    have e : (1:ℝ) - m = -(((m - 1 : ℕ) : ℝ)) := by
      rw [Nat.cast_sub (by omega : 1 ≤ m)]
      push_cast
      ring
    rw [e, Real.rpow_neg hK'pos.le, Real.rpow_natCast, hK'def, root_pow (by positivity) hn, one_div, inv_inv]
  have hlogK' : Real.log K' = Real.log (1 / δ) / ((m - 1 : ℕ) : ℝ) := by
    rw [hK'def, Real.log_rpow (by positivity), inv_mul_eq_div]
  -- `L^∞` 上界
  have hsup : ∀ x ∈ Icc (0:ℝ) 1, |T.q x - Tt.q x| ≤ CinfQ n0 (Mq + K0) m * δ * Real.log (1 / δ) := by
    intro x hx
    have hT := trunc_close h hn0 hm hq0 hK0 haA T hd x hx
    have hTt := trunc_close ht hn0 hm hq0 hK0 haA Tt hdt x hx
    have hcb := cor_bias h ht hn0 hm hq0 hK0 (hk16.trans hK'ge) x hx
    have hcont : Continuous fun k : ℝ => dq q k - dq qt k := by
      have c1 := (data_continuousOn hZ).comp_continuous continuous_ofReal (fun k => by
        show (0:ℝ) ≤ ((k : ℂ)).im
        simp)
      have c2 := (data_continuousOn hZt).comp_continuous continuous_ofReal (fun k => by
        show (0:ℝ) ≤ ((k : ℂ)).im
        simp)
      exact c1.sub c2
    have hN := Nk_le hcont hK'1 (fun k hk => hδ k ⟨by linarith [hk.1], hk.2.trans hK'le⟩)
    rw [hK'pow] at hcb
    rw [hlogK'] at hN
    have hnn : (1:ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 1)
    have hLn : Real.log (1 / δ) / ((m - 1 : ℕ) : ℝ) ≤ Real.log (1 / δ) := div_le_self (by linarith) hnn
    have hNb : Nk (fun k : ℝ => dq q k - dq qt k) K' ≤ 3 / 2 * (δ * Real.log (1 / δ)) := by
      have : δ * (1 + Real.log (1 / δ) / ((m - 1 : ℕ) : ℝ)) ≤
          δ * (Real.log (1 / δ) / 2 + Real.log (1 / δ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hδ0.le
      linarith
    have hΛN := mul_le_mul_of_nonneg_left hNb hΛ
    have hpow1 : Obs.cH n0 (Mq + K0) (Mq + K0) m / a ^ (m - 1) ≤ Obs.cH n0 (Mq + K0) (Mq + K0) m * δ := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hΘ hcH
    have hA : |T.q x - q x| ≤ Obs.cH n0 (Mq + K0) (Mq + K0) m * δ := hT.trans hpow1
    have hB' : |qt x - Tt.q x| ≤ Obs.cH n0 (Mq + K0) (Mq + K0) m * δ := by
      rw [abs_sub_comm]
      exact hTt.trans hpow1
    have e : T.q x - Tt.q x = (T.q x - q x) + (q x - qt x) + (qt x - Tt.q x) := by ring
    rw [e]
    have h3 := abs_add_le (T.q x - q x + (q x - qt x)) (qt x - Tt.q x)
    have h4 := abs_add_le (T.q x - q x) (q x - qt x)
    have hδL : δ ≤ δ * Real.log (1 / δ) / 2 := by
      have := mul_le_mul_of_nonneg_left hL hδ0.le
      linarith
    have hcδ := mul_le_mul_of_nonneg_left hδL hcH
    have hδLnn : 0 ≤ δ * Real.log (1 / δ) := mul_nonneg hδ0.le (by linarith)
    have hp1 := mul_nonneg hcH hδLnn
    have hp2 := mul_nonneg hΛ hδLnn
    unfold CinfQ
    unfold LamQ at hΛN hp2 ⊢
    linarith
  refine ⟨fun p hp => ?_, fun x hx => ?_⟩
  · have hX1 := prop_Lp_obs h ht hn0 hm hq0 hK0 haA T Tt hd hdt hp hδ
    have ht1 : 1 / a ^ m ≤ δ :=
      le_trans (one_div_le_one_div_of_le hapow (pow_le_pow_right₀ ha1 (by omega))) hΘ
    have hpt : 0 ≤ p * δ + 1 / a ^ m := add_nonneg (mul_nonneg (by linarith) hδ0.le) (by positivity)
    have hX1' : (∫ x in (0:ℝ)..1, |T.q x - Tt.q x| ^ p) ^ (1 / p) ≤
        Cu0 n0 (Mq + K0) m * (p * δ + 1 / a ^ m) :=
      hX1.trans (mul_le_mul_of_nonneg_right hCLpCu hpt)
    have hX2 : (∫ x in (0:ℝ)..1, |T.q x - Tt.q x| ^ p) ^ (1 / p) ≤
        Cu0 n0 (Mq + K0) m * δ * Real.log (1 / δ) := by
      refine (Lp_le_sup (T.cq.sub Tt.cq) (by positivity) (by linarith) hsup).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCinfCu hδ0.le) (by linarith)
    exact cor_sharp_upper (by linarith) hδ0 (hδe.trans he2) hp ht1 hX1' hX2
  · refine (hsup x hx).trans ?_
    have hδLnn : 0 ≤ δ * Real.log (1 / δ) := mul_nonneg hδ0.le (by linarith)
    have := mul_le_mul_of_nonneg_right (hCinfCu.trans (by linarith : Cu0 n0 (Mq + K0) m ≤
      3 / 2 * Cu0 n0 (Mq + K0) m)) hδLnn
    linarith

/-- **cor:sharp（v11 的类）**：设 `𝒬` 满足内部条件，`χ` 为固定的截断函数，`s = m + 1 ≥ 5`。
存在 `Θ ≥ 1` 与 `δ̄, c, C > 0`，使对 `K = a ≥ k_𝒬`、`Θ K^{2-s} ≤ δ ≤ δ̄`：
上界对一切容许对及其截断解成立；且有一对容许介质，数据差 `≤ δ`，其截断解满足下界。 -/
theorem cor_sharp {n0 Mq K0 Kχ a0 xs : ℝ} {m : ℕ} {q0 χ : ℝ → ℝ}
    (hn0 : 0 < n0) (hMq : 0 < Mq) (hm : 4 ≤ m)
    (hq0 : ContDiff ℝ ((m + 1 : ℕ)) q0) (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0)
    (hI : Interior n0 Mq (m + 1) q0)
    (hχ : ContDiff ℝ ((m + 1 : ℕ)) χ) (hχ1 : ∀ x, |x - xs| ≤ a0 → χ x = 1)
    (hχb : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i χ x| ≤ Kχ)
    (hχs : ∀ i ≤ m + 1, ∀ x, x ∉ Icc (0:ℝ) 1 → iteratedDeriv i χ x = 0)
    (hχ0 : ∀ x, 0 ≤ χ x) (hχle : ∀ x, χ x ≤ 1) (hKχ : 0 < Kχ)
    (ha0 : 0 < a0) (ha1 : a0 < 1 / 2) (hxa : 0 ≤ xs - a0) (hxb : xs + a0 ≤ 1) :
    ∃ Θ ≥ (1:ℝ), ∃ δb > 0, ∃ c > 0, ∃ C > 0, ∀ a : ℝ, kQ n0 (Mq + K0) (Mq + K0) m ≤ a →
      ∀ δ : ℝ, Θ / a ^ (m - 1) ≤ δ → δ ≤ δb →
      (∀ q qt : ℝ → ℝ, InQ n0 Mq (m + 1) q0 q → InQ n0 Mq (m + 1) q0 qt →
        ∀ T Tt : TS a, (∀ k, T.d k = dq q k) → (∀ k, Tt.d k = dq qt k) →
        (∀ k ∈ Icc (-a) a, ‖dq q k - dq qt k‖ ≤ δ) →
        (∀ p : ℝ, 2 ≤ p → (∫ x in (0:ℝ)..1, |T.q x - Tt.q x| ^ p) ^ (1 / p) ≤
            C * δ * min p (Real.log (1 / δ))) ∧
        ∀ x ∈ Icc (0:ℝ) 1, |T.q x - Tt.q x| ≤ C * δ * Real.log (1 / δ)) ∧
      (∃ q qt : ℝ → ℝ, InQ n0 Mq (m + 1) q0 q ∧ InQ n0 Mq (m + 1) q0 qt ∧
        (∀ k : ℝ, ‖dq q k - dq qt k‖ ≤ δ) ∧ ∃ T Tt : TS a, (∀ k, T.d k = dq q k) ∧
        (∀ k, Tt.d k = dq qt k) ∧
        (∀ p : ℝ, 2 ≤ p → c * δ * min p (Real.log (1 / δ)) ≤
          (∫ x in (0:ℝ)..1, |T.q x - Tt.q x| ^ p) ^ (1 / p)) ∧
        ∃ x ∈ Icc (0:ℝ) 1, c * δ * Real.log (1 / δ) ≤ |T.q x - Tt.q x|) := by
  obtain ⟨cL, hcL, δbL, hδbL, hLinf⟩ :=
    prop_Linf hn0 hMq (by omega) hq0 hK0 hI hχ hχ1 hχb hχs hχ0 hχle hKχ ha0 ha1 hxa hxb
  set Θ := max 1 (8 * Obs.cH n0 (Mq + K0) (Mq + K0) m / cL) with hΘdef
  have hkQ1 : (1:ℝ) ≤ kQ n0 (Mq + K0) (Mq + K0) m := le_max_left _ _
  have hkQpos : 0 < kQ n0 (Mq + K0) (Mq + K0) m := by linarith
  have hCu1 : (1:ℝ) ≤ Cu0 n0 (Mq + K0) m := le_max_right _ _
  refine ⟨Θ, le_max_left _ _,
    min (min (δbL / 2) (Real.exp (-2))) (1 / kQ n0 (Mq + K0) (Mq + K0) m ^ (m - 1)),
    lt_min (lt_min (by linarith) (Real.exp_pos _)) (by positivity), cL / 4, by positivity,
    3 / 2 * Cu0 n0 (Mq + K0) m, by positivity, fun a ha δ hΘδ hδb => ?_⟩
  have ha1' : (1:ℝ) ≤ a := hkQ1.trans ha
  have hapos : 0 < a := by linarith
  have hapow : 0 < a ^ (m - 1) := pow_pos hapos _
  have hΘ1 : 1 / a ^ (m - 1) ≤ δ :=
    le_trans (div_le_div_of_nonneg_right (le_max_left _ _) hapow.le) hΘδ
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hΘ1
  have hδe : δ ≤ Real.exp (-2) := hδb.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδk : δ ≤ 1 / kQ n0 (Mq + K0) (Mq + K0) m ^ (m - 1) := hδb.trans (min_le_right _ _)
  have hδL : δ < δbL := by
    have := hδb.trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  have hL : 2 ≤ Real.log (1 / δ) := by
    have h1 : Real.log δ ≤ -2 := by
      have := Real.log_le_log hδ0 hδe
      rwa [Real.log_exp] at this
    rw [one_div, Real.log_inv]
    linarith
  refine ⟨?_, ?_⟩
  · intro q qt hq hqt T Tt hd hdt hδ
    exact sharp_upper hq hqt hn0 hm hq0 hK0 ha hΘ1 hδe hδk T Tt hd hdt hδ
  · obtain ⟨q, qt, hq, hqt, hdata, hLp, hxs, hsup⟩ := hLinf δ hδ0 hδL
    have hs : 3 ≤ m + 1 := by omega
    have hZ := toMed_InZ hq hn0 hs hq0 hK0
    have hcH : 0 ≤ Obs.cH n0 (Mq + K0) (Mq + K0) m := by
      have := Obs.cL_nonneg hZ (by exact_mod_cast hq.1) (hq.deriv_bound hq0 hK0)
      have := hZ.hQ
      unfold Obs.cH
      positivity
    have hk16 : max (Obs.a1 n0 (Mq + K0) (Mq + K0) m) (Ex.a6 n0 (Mq + K0) (Mq + K0) m) ≤ a :=
      (le_max_right _ _).trans ha
    have haO : max (Obs.a0 n0 (Mq + K0) (Mq + K0) m) (Ex.a6 n0 (Mq + K0) (Mq + K0) m) ≤ a :=
      (max_le_max (le_max_left _ _) le_rfl).trans hk16
    obtain ⟨T, hT, hTc⟩ := prop_obs hq hn0 hm hq0 hK0 haO
    obtain ⟨Tt, hTt, hTtc⟩ := prop_obs hqt hn0 hm hq0 hK0 haO
    have hΘs : Θ * (1 / a ^ (m - 1)) ≤ δ := by rw [mul_one_div]; exact hΘδ
    have h8 : 8 * Obs.cH n0 (Mq + K0) (Mq + K0) m * (1 / a ^ (m - 1)) ≤ δ * cL := by
      have h8' : 8 * Obs.cH n0 (Mq + K0) (Mq + K0) m / cL * (1 / a ^ (m - 1)) ≤ δ :=
        le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hΘs
      rw [div_mul_eq_mul_div, div_le_iff₀ hcL] at h8'
      exact h8'
    refine ⟨q, qt, hq, hqt, hdata, T, Tt, hT, hTt, fun p hp => ?_, xs, hxs, ?_⟩
    · have hY := hLp p hp
      have hYZ := thm_Lp_true (M := T) (Mt := Tt) (m := m) (p := p) (qT := q) (qTt := qt)
        hq.1.continuous hqt.1.continuous hcH hapos (by linarith)
        (fun x hx => by rw [abs_sub_comm]; exact hTc x hx)
        (fun x hx => by rw [abs_sub_comm]; exact hTtc x hx)
      have hM : 2 ≤ min p (Real.log (1 / δ)) := le_min hp hL
      exact cor_sharp_lower (s := 1 / a ^ (m - 1)) (K0 := Θ) hcL hδ0.le hM hcH (by positivity)
        (le_max_right _ _) hΘs hY
        (by
          have e : 2 * (2 * (Obs.cH n0 (Mq + K0) (Mq + K0) m / a ^ (m - 1))) =
              4 * Obs.cH n0 (Mq + K0) (Mq + K0) m * (1 / a ^ (m - 1)) := by ring
          linarith)
    · have hT1 := hTc xs hxs
      have hT2 := hTtc xs hxs
      rw [div_eq_mul_one_div] at hT1 hT2
      rw [abs_sub_comm] at hT1
      have e : q xs - qt xs = (q xs - T.q xs) + (T.q xs - Tt.q xs) + (Tt.q xs - qt xs) := by ring
      rw [e] at hsup
      have h3 := abs_add_le (q xs - T.q xs + (T.q xs - Tt.q xs)) (Tt.q xs - qt xs)
      have h4 := abs_add_le (q xs - T.q xs) (T.q xs - Tt.q xs)
      have hcLδ : cL * δ * 2 ≤ cL * δ * Real.log (1 / δ) :=
        mul_le_mul_of_nonneg_left hL (by positivity)
      have hcLδ0 : 0 < cL * δ := mul_pos hcL hδ0
      linarith

end PaperVerify.IM1

#print axioms PaperVerify.IM1.sharp_upper
#print axioms PaperVerify.IM1.cor_sharp
