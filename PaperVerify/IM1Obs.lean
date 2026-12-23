import PaperVerify.IM1Class

/-!
# IM1 v11：prop:obs 的唯一性，prop:Lp 与 prop:lower 对类 `𝒬(n₀,s,M)` 的陈述

* `ts_unique`、`obs_unique`、`isObs_unique`：以 `d_q` 为数据的截断系统的解在 `[0,1]` 上唯一
  （`q_K` 由 `Bao.thm_stab` 取 `ε = 0` 得到，`p_{K,±}` 由 Riccati 方程的唯一性 `Chen.uniq_lin` 得到）。
* `prop_Lp_obs`、`prop_Lp`：prop:Lp 的两个不等式。
* `prop_lower`：prop:lower。
-/

open Complex Set
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen PaperVerify.Chen.Obs

namespace PaperVerify.IM1

/-- 旧类上的唯一性：两个以 `p₊(0,·)` 为数据的截断解在 `[0,1]` 上相等 -/
theorem ts_unique {a μ Q K : ℝ} {m : ℕ} {M : Med} (hZ : M.InZ μ Q)
    (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
    (hm : 4 ≤ m) (ha : Obs.a1 μ Q K m ≤ a) (T T' : TS a)
    (hd : ∀ k, T.d k = pz M.q k 0) (hd' : ∀ k, T'.d k = pz M.q k 0) :
    ∀ x ∈ Icc (0:ℝ) 1, T.q x = T'.q x ∧ ∀ k : ℝ, T.p x k = T'.p x k ∧ T.pm x k = T'.pm x k := by
  obtain ⟨hB, hS, hC, -⟩ := Obs.chen_pkg T hZ hq hK hm ha hd
  obtain ⟨hB', hS', hC', -⟩ := Obs.chen_pkg T' hZ hq hK hm ha hd'
  have ha0 : Obs.a0 μ Q K m ≤ a := (le_max_left _ _).trans ha
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha0
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hk00 : (0:ℝ) ∈ Icc (-a) a := ⟨by linarith, by linarith⟩
  have hc2 : 0 ≤ Obs.c2C μ Q K m := (norm_nonneg _).trans (hB.der_p 0 h01 0 hk00)
  have hc5 : 0 ≤ Obs.c5C μ Q K m := (Obs.Cdec_nonneg hZ hq hK).trans (le_max_left _ _)
  have hb : 0 < Obs.bC μ Q := by
    have := hZ.hμ
    unfold Obs.bC Med.Ebar
    positivity
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn (T.cq.continuousOn (s := Icc (0:ℝ) 1))
  obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn (T'.cq.continuousOn (s := Icc (0:ℝ) 1))
  have hn : ∀ x ∈ Icc (0:ℝ) 1, 1 + T.q x ≤ 1 + |C1| + |C2| := fun x hx => by
    have := hC1 x hx
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self (T.q x), le_abs_self C1, abs_nonneg C2]
  have hn' : ∀ x ∈ Icc (0:ℝ) 1, 1 + T'.q x ≤ 1 + |C1| + |C2| := fun x hx => by
    have := hC2 x hx
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self (T'.q x), le_abs_self C2, abs_nonneg C1]
  have hq0 : ∀ x ∈ Icc (0:ℝ) 1, T.q x = T'.q x := fun x hx => by
    have h := thm_stab T T' hB hB' hS hS' hC hC' hm ha1 hc5 hb hc2 hn hn' x hx
    have hN : Nk (eps T T') a = 0 := by
      have e : eps T T' = fun _ => 0 := by funext k; simp [eps, hd, hd']
      rw [e]; simp [Nk]
    rw [hN, mul_zero] at h
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h)
  have cp : ∀ (U : TS a) (k : ℝ), Continuous fun x => U.p x k := fun U k =>
    U.cp.comp (continuous_id.prodMk continuous_const)
  have cpm : ∀ (U : TS a) (k : ℝ), Continuous fun x => U.pm x k := fun U k =>
    U.cpm.comp (continuous_id.prodMk continuous_const)
  intro x hx
  refine ⟨hq0 x hx, fun k => ⟨?_, ?_⟩⟩
  · refine uniq_lin (f := fun x => T.p x k) (g := fun x => T'.p x k)
      (F := fun x => I * k * (1 + T.q x) - I * k * T.p x k ^ 2)
      (G := fun x => I * k * (1 + T'.q x) - I * k * T'.p x k ^ 2)
      (c := fun x => -(I * k * (T.p x k + T'.p x k))) (cp T k) (cp T' k)
      ((continuous_const.mul ((cp T k).add (cp T' k))).neg) ?_
      (fun y hy => T.ric k y hy) (fun y hy => T'.ric k y hy) (fun y hy => ?_) x hx
    · show T.p 0 k = T'.p 0 k
      rw [T.init, T'.init, hd, hd']
    · show I * k * (1 + T.q y) - I * k * T.p y k ^ 2 - (I * k * (1 + T'.q y) - I * k * T'.p y k ^ 2) =
        -(I * k * (T.p y k + T'.p y k)) * (T.p y k - T'.p y k)
      rw [hq0 y (Ioo_subset_Icc_self hy)]
      ring
  · refine uniq_lin (f := fun x => T.pm x k) (g := fun x => T'.pm x k)
      (F := fun x => -(I * k * (1 + T.q x)) + I * k * T.pm x k ^ 2)
      (G := fun x => -(I * k * (1 + T'.q x)) + I * k * T'.pm x k ^ 2)
      (c := fun x => I * k * (T.pm x k + T'.pm x k)) (cpm T k) (cpm T' k)
      (continuous_const.mul ((cpm T k).add (cpm T' k))) ?_
      (fun y hy => T.ricm k y hy) (fun y hy => T'.ricm k y hy) (fun y hy => ?_) x hx
    · show T.pm 0 k = T'.pm 0 k
      rw [T.initm, T'.initm]
    · show -(I * k * (1 + T.q y)) + I * k * T.pm y k ^ 2 - (-(I * k * (1 + T'.q y)) + I * k * T'.pm y k ^ 2) =
        I * k * (T.pm y k + T'.pm y k) * (T.pm y k - T'.pm y k)
      rw [hq0 y (Ioo_subset_Icc_self hy)]
      ring

variable {n0 Mq K0 : ℝ} {q0 q qt : ℝ → ℝ} {m : ℕ} {a : ℝ}

/-- **prop:obs（唯一性）**：`q ∈ 𝒬(n₀,m+1,M)`，`m ≥ 4`，`K = a` 充分大时，
以 `d_q` 为数据的截断系统的解 `(p_{K,+}, p_{K,-}, q_K)` 在 `[0,1]` 上唯一。 -/
theorem obs_unique (h : InQ n0 Mq (m + 1) q0 q) (hn0 : 0 < n0) (hm : 4 ≤ m)
    (hq0 : ContDiff ℝ ((m + 1 : ℕ)) q0) (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0)
    (ha : Obs.a1 n0 (Mq + K0) (Mq + K0) m ≤ a) (T T' : TS a)
    (hd : ∀ k, T.d k = dq q k) (hd' : ∀ k, T'.d k = dq q k) :
    ∀ x ∈ Icc (0:ℝ) 1, T.q x = T'.q x ∧ ∀ k : ℝ, T.p x k = T'.p x k ∧ T.pm x k = T'.pm x k := by
  have hs : 3 ≤ m + 1 := by omega
  exact ts_unique (M := toMed h hn0 hs) (toMed_InZ h hn0 hs hq0 hK0) (by exact_mod_cast h.1)
    (h.deriv_bound hq0 hK0) hm ha T T' (fun k => hd k) (fun k => hd' k)

/-- `𝓡_K(d_q)` 是良定义的：`IsObs` 在 `[0,1]` 上至多确定一个函数 -/
theorem isObs_unique (h : InQ n0 Mq (m + 1) q0 q) (hn0 : 0 < n0) (hm : 4 ≤ m)
    (hq0 : ContDiff ℝ ((m + 1 : ℕ)) q0) (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0)
    (ha : Obs.a1 n0 (Mq + K0) (Mq + K0) m ≤ a) {qK qK' : ℝ → ℝ}
    (h1 : IsObs a (dq q) qK) (h2 : IsObs a (dq q) qK') : ∀ x ∈ Icc (0:ℝ) 1, qK x = qK' x := by
  obtain ⟨T, hd, hT⟩ := h1
  obtain ⟨T', hd', hT'⟩ := h2
  intro x hx
  rw [← hT x hx, ← hT' x hx]
  exact (obs_unique h hn0 hm hq0 hK0 ha T T' hd hd' x hx).1

/-- prop:Lp 的常数（只依赖 `n₀`、`R = M + ‖q₀‖_{C^s}`、`m`） -/
noncomputable def CLpQ (μ R : ℝ) (m : ℕ) : ℝ :=
  CLp (bC μ R) (c1C μ R R m) (c2C μ R R m)
    (C3c (BC μ R) (c3C μ R R m) R μ (1 + R + cH μ R R m) (cH μ R R m) (cH' μ R R m))
    (c5C μ R R m) (1 + R + cH μ R R m) (Crc (bC μ R) (c3C μ R R m) R μ (1 + R + cH μ R R m))
    (2 * Real.sqrt μ) (Decay.Cr0 μ R m * (1 + Med.Ebar μ R))

/-- **prop:Lp，第一个不等式（v11 的类）**：`‖q_K - q̃_K‖_{L^p} ≤ C (p δ + K^{1-s})` -/
theorem prop_Lp_obs {δ p : ℝ} (h : InQ n0 Mq (m + 1) q0 q) (ht : InQ n0 Mq (m + 1) q0 qt)
    (hn0 : 0 < n0) (hm : 4 ≤ m)
    (hq0 : ContDiff ℝ ((m + 1 : ℕ)) q0) (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0)
    (ha : Obs.a1 n0 (Mq + K0) (Mq + K0) m ≤ a) (T Tt : TS a)
    (hd : ∀ k, T.d k = dq q k) (hdt : ∀ k, Tt.d k = dq qt k) (hp : 2 ≤ p)
    (hδ : ∀ k ∈ Icc (-a) a, ‖dq q k - dq qt k‖ ≤ δ) :
    (∫ x in (0:ℝ)..1, |T.q x - Tt.q x| ^ p) ^ (1 / p) ≤ CLpQ n0 (Mq + K0) m * (p * δ + 1 / a ^ m) := by
  have hs : 3 ≤ m + 1 := by omega
  have key := Obs.thm_Lp_exact (M := toMed h hn0 hs) (Mt := toMed ht hn0 hs)
    (toMed_InZ h hn0 hs hq0 hK0) (toMed_InZ ht hn0 hs hq0 hK0)
    (by exact_mod_cast h.1) (h.deriv_bound hq0 hK0) (by exact_mod_cast ht.1) (ht.deriv_bound hq0 hK0)
    hm ha T Tt (fun k => hd k) (fun k => hdt k) hp hδ
  unfold CLpQ
  exact key

/-- **prop:Lp，第二个不等式（v11 的类）**：`‖q - q̃‖_{L^p} ≤ C (p δ + K^{2-s})` -/
theorem prop_Lp {δ p : ℝ} (h : InQ n0 Mq (m + 1) q0 q) (ht : InQ n0 Mq (m + 1) q0 qt)
    (hn0 : 0 < n0) (hm : 4 ≤ m)
    (hq0 : ContDiff ℝ ((m + 1 : ℕ)) q0) (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0)
    (ha : max (Obs.a1 n0 (Mq + K0) (Mq + K0) m) (Ex.a6 n0 (Mq + K0) (Mq + K0) m) ≤ a) (hp : 2 ≤ p)
    (hδ : ∀ k ∈ Icc (-a) a, ‖dq q k - dq qt k‖ ≤ δ) :
    (∫ x in (0:ℝ)..1, |q x - qt x| ^ p) ^ (1 / p) ≤
      2 * (CLpQ n0 (Mq + K0) m * (p * δ + 1 / a ^ m)) +
        2 * (2 * (cH n0 (Mq + K0) (Mq + K0) m / a ^ (m - 1))) := by
  have hs : 3 ≤ m + 1 := by omega
  have key := Ex.Lp_uncond (M := toMed h hn0 hs) (Mt := toMed ht hn0 hs)
    (toMed_InZ h hn0 hs hq0 hK0) (toMed_InZ ht hn0 hs hq0 hK0)
    (by exact_mod_cast h.1) (h.deriv_bound hq0 hK0) (by exact_mod_cast ht.1) (ht.deriv_bound hq0 hK0)
    hm ha hp hδ
  simp only [toMed_q] at key
  unfold CLpQ
  exact key

/-- prop:lower 的两个常数 -/
noncomputable def cLQ (μ R : ℝ) (m : ℕ) : ℝ :=
  Bao.cL (bC μ R) (BC μ R) (c1C μ R R m) (c2C μ R R m) (c5C μ R R m) (1 + R + cH μ R R m) (μ / 2)

noncomputable def CLQ (μ R : ℝ) (m : ℕ) : ℝ :=
  CLc (bC μ R) (BC μ R) (c1C μ R R m) (c2C μ R R m)
    (C3c (BC μ R) (c3C μ R R m) R (μ / 2) (1 + R + cH μ R R m) (cH μ R R m) (cH' μ R R m))
    (c5C μ R R m) (1 + R + cH μ R R m) (μ / 2)
    (Crc (bC μ R) (c3C μ R R m) R (μ / 2) (1 + R + cH μ R R m)) (2 * Real.sqrt (μ / 2))

/-- **prop:lower（v11 的类）**：截断解与以 `ε⋆` 为数据的线性化系统的解存在，且
`‖𝓛_K ε⋆‖_{L²} ≥ c δ log K - C δ`。这里 `ε⋆` 是 `Bao.estar`（`sgn k` 换成连续截断）。 -/
theorem prop_lower {δ : ℝ} (h : InQ n0 Mq (m + 1) q0 q) (hn0 : 0 < n0) (hm : 4 ≤ m)
    (hq0 : ContDiff ℝ ((m + 1 : ℕ)) q0) (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0)
    (ha : max (Obs.a2 n0 (Mq + K0) (Mq + K0) m) (Ex.a6 n0 (Mq + K0) (Mq + K0) m) ≤ a) (hδ : 0 ≤ δ) :
    ∃ T : TS a, (∀ k, T.d k = dq q k) ∧ ∃ L : LinSol T (estar T (bC n0 (Mq + K0)) δ),
      cLQ n0 (Mq + K0) m * δ * Real.log a - CLQ n0 (Mq + K0) m * δ ≤
        Real.sqrt (∫ x in (0:ℝ)..1, L.qd x ^ 2) := by
  have hs : 3 ≤ m + 1 := by omega
  obtain ⟨T, hT, L, hL⟩ := Ex.lower_uncond (M := toMed h hn0 hs) (toMed_InZ h hn0 hs hq0 hK0)
    (by exact_mod_cast h.1) (h.deriv_bound hq0 hK0) hm ha hδ
  refine ⟨T, fun k => hT k, L, ?_⟩
  unfold cLQ CLQ
  exact hL

end PaperVerify.IM1

#print axioms PaperVerify.IM1.ts_unique
#print axioms PaperVerify.IM1.obs_unique
#print axioms PaperVerify.IM1.isObs_unique
#print axioms PaperVerify.IM1.prop_Lp_obs
#print axioms PaperVerify.IM1.prop_Lp
#print axioms PaperVerify.IM1.prop_lower
