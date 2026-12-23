import PaperVerify.IM1Obs

/-!
# IM1 v11：cor:global 对类 `𝒬(n₀,s,M)` 的陈述

`Bao.cor_global` 是抽象的算术不等式；这里用 `Ex.stab_uncond`（cor:bias）和 `Nk_le`
把它实例化：`ε₀ = sup_{k ≥ 0} |d_q - d_{q̃}|` 充分小时，`‖q - q̃‖_∞ ≤ C ε₀ (1 + log(1/ε₀))`。
-/

open Complex Set
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen PaperVerify.Chen.Obs

namespace PaperVerify.IM1

lemma Lam_nonneg {b c1 c2 c5 n2 : ℝ} (hb : 0 < b) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hn2 : 0 ≤ n2) :
    0 ≤ Lam b c1 c2 c5 n2 := by
  unfold Lam Cosc
  positivity

/-- cor:global 的阈值 `k_𝒬` -/
noncomputable def kQ (μ Q K : ℝ) (m : ℕ) : ℝ := max 1 (max (Obs.a1 μ Q K m) (Ex.a6 μ Q K m))

/-- cor:global 的常数 -/
noncomputable def CglobQ (μ Q K : ℝ) (m : ℕ) : ℝ :=
  Lam (bC μ Q) (c1C μ Q K m) (c2C μ Q K m) (c5C μ Q K m) (1 + Q + cH μ Q K m) + 2 * cH μ Q K m

/-- cor:global，旧类 `Med.InZ` 上的形式 -/
theorem cor_global_med {μ Q K ε0 : ℝ} {m : ℕ} {M Mt : Med} (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q)
    (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
    (hqt : ContDiff ℝ (m + 1) Mt.q) (hKt : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i Mt.q x| ≤ K)
    (hm : 4 ≤ m) (hε : 0 < ε0) (hε' : ε0 ≤ kQ μ Q K m ^ (-((m:ℝ) - 1)))
    (hd : ∀ k : ℝ, 0 ≤ k → ‖pz M.q k 0 - pz Mt.q k 0‖ ≤ ε0) :
    ∀ x ∈ Icc (0:ℝ) 1, |M.q x - Mt.q x| ≤ CglobQ μ Q K m * (ε0 * (1 + Real.log (1 / ε0))) := by
  intro x hx
  have hk1 : max (Obs.a1 μ Q K m) (Ex.a6 μ Q K m) ≤ kQ μ Q K m := le_max_right _ _
  have hkQ1 : (1:ℝ) ≤ kQ μ Q K m := le_max_left _ _
  obtain ⟨T, hT⟩ := Ex.ts_exists4 hZ hq hK hm ((le_max_right _ _).trans hk1)
  obtain ⟨hB, -, -, -⟩ := Obs.chen_pkg T hZ hq hK hm ((le_max_left _ _).trans hk1) hT
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hk00 : (0:ℝ) ∈ Icc (-kQ μ Q K m) (kQ μ Q K m) := ⟨by linarith, by linarith⟩
  have hc2 : 0 ≤ Obs.c2C μ Q K m := (norm_nonneg _).trans (hB.der_p 0 h01 0 hk00)
  have hμ := hZ.hμ
  have hQ := hZ.hQ
  have hb : 0 < Obs.bC μ Q := by unfold Obs.bC Med.Ebar; positivity
  have hc1 : 0 ≤ Obs.c1C μ Q K m := by unfold Obs.c1C Med.Ebar; positivity
  have hcH : 0 ≤ Obs.cH μ Q K m := by
    have := Obs.cL_nonneg hZ hq hK
    unfold Obs.cH
    positivity
  have hΛ : 0 ≤ Lam (bC μ Q) (c1C μ Q K m) (c2C μ Q K m) (c5C μ Q K m) (1 + Q + cH μ Q K m) :=
    Lam_nonneg hb hc1 hc2 (by positivity)
  have hcont : ∀ {N : Med}, N.InZ μ Q → Continuous fun k : ℝ => pz N.q (k : ℂ) 0 := fun {N} hN =>
    (data_continuousOn hN).comp_continuous continuous_ofReal (fun k => by
      show (0:ℝ) ≤ ((k : ℂ)).im
      simp)
  have he : Continuous fun k : ℝ => pz M.q k 0 - pz Mt.q k 0 := (hcont hZ).sub (hcont hZt)
  exact Bao.cor_global (D := |M.q x - Mt.q x|)
    (N := fun k0 => Nk (fun k : ℝ => pz M.q k 0 - pz Mt.q k 0) k0) (by omega) hkQ1 hΛ hcH
    (fun k0 hk0 => Ex.stab_uncond hZ hZt hq hK hqt hKt hm (hk1.trans hk0) x hx)
    (fun k0 hk0 => Nk_le he hk0 (fun k hk => hd k hk.1)) hε hε'

variable {n0 Mq K0 : ℝ} {q0 q qt : ℝ → ℝ} {m : ℕ}

/-- **cor:global（v11 的类）**：`q, q̃ ∈ 𝒬(n₀,m+1,M)`，`m ≥ 4`，
`0 < ε₀ ≤ k_𝒬^{-(m-1)}`，`sup_{k ≥ 0} |d_q - d_{q̃}| ≤ ε₀`，则
`‖q - q̃‖_{L^∞(0,1)} ≤ C ε₀ (1 + log(1/ε₀))`。 -/
theorem cor_global {ε0 : ℝ} (h : InQ n0 Mq (m + 1) q0 q) (ht : InQ n0 Mq (m + 1) q0 qt)
    (hn0 : 0 < n0) (hm : 4 ≤ m)
    (hq0 : ContDiff ℝ ((m + 1 : ℕ)) q0) (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0)
    (hε : 0 < ε0) (hε' : ε0 ≤ kQ n0 (Mq + K0) (Mq + K0) m ^ (-((m:ℝ) - 1)))
    (hd : ∀ k : ℝ, 0 ≤ k → ‖dq q k - dq qt k‖ ≤ ε0) :
    ∀ x ∈ Icc (0:ℝ) 1, |q x - qt x| ≤
      CglobQ n0 (Mq + K0) (Mq + K0) m * (ε0 * (1 + Real.log (1 / ε0))) := by
  have hs : 3 ≤ m + 1 := by omega
  intro x hx
  have key := cor_global_med (M := toMed h hn0 hs) (Mt := toMed ht hn0 hs)
    (toMed_InZ h hn0 hs hq0 hK0) (toMed_InZ ht hn0 hs hq0 hK0)
    (by exact_mod_cast h.1) (h.deriv_bound hq0 hK0) (by exact_mod_cast ht.1) (ht.deriv_bound hq0 hK0)
    hm hε hε' hd x hx
  simp only [toMed_q] at key
  exact key

end PaperVerify.IM1

#print axioms PaperVerify.IM1.cor_global_med
#print axioms PaperVerify.IM1.cor_global
