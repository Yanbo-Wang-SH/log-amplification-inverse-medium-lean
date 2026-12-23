import PaperVerify.IM1Lead2
import PaperVerify.IM1Fej3
import PaperVerify.IM1Step3b

/-!
# thm:lead（三）：取到首项常数（固定的平坦背景）

`lead_lower`：`q_b` 严格容许、在 `[0, r₀]` 上平坦。对每个 `ε > 0` 存在 `X₀`，
`K, L ≥ X₀` 时 `W_p(K,δ) ≥ ((2/π)‖U_{q_b}‖_p − ε) δ D`。
与论文 Step 2 的差别：取 `N = ⌊λ min(K,L)⌋`（`λ` 依赖于 `ε`）而不是 `⌊M₁/log M₁⌋`；
这时 `log N = D + O_λ(1)`，`N/K ≤ λ`，`V_b(λ,λ) ≤ 1 + ε₁` 由 `V_b` 在 0 处的连续性得到。
-/

open Complex Real MeasureTheory Set Filter Topology intervalIntegral
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen PaperVerify.Chen.Obs
open scoped ENNReal

namespace PaperVerify.IM1

variable {n0 Mq K0 : ℝ} {m : ℕ} {q0 : ℝ → ℝ}

lemma ell_norm_swap {a : ℝ} (T Tt : TS a) {M Mt : Med} (ha : 1 ≤ a)
    (hd : ∀ k, T.d k = pz M.q k 0) (hdt : ∀ k, Tt.d k = pz Mt.q k 0) :
    ‖Bao.ell T Tt (eps T Tt)‖ = ‖Bao.ell Tt T (eps Tt T)‖ := by
  rw [ell_eq_gam T Tt ha hd hdt, ell_eq_gam Tt T ha hdt hd]
  have hg : ∀ z, gam Mt M z = -gam M Mt z := fun z => by
    unfold gam; rw [← neg_div, neg_sub, add_comm]
  simp_rw [hg, neg_div, intervalIntegral.integral_neg, ← neg_add, norm_neg]

lemma Vb_ge_one {E Cd t : ℝ} (hCd : 0 ≤ Cd) (ht : 0 ≤ t) : 1 ≤ Vb E Cd t t := by
  unfold Vb
  refine le_trans ?_ (le_max_right _ _)
  have hc : 0 ≤ Cd * t / 2 := by positivity
  have h1 : 1 ≤ (1 + Cd * t / 2) ^ 2 := by nlinarith
  have h2 : 1 ≤ (1 + Cd * t / 2) ^ 2 * (1 + t) := by nlinarith
  have h3 : 0 ≤ 2 * (1 + Cd * t / 2) * (Cd * t / 2) := by positivity
  have h4 : 0 ≤ (Cd * t / 2) ^ 2 * (1 + t) := by positivity
  linarith

lemma Vb_small {E Cd ε1 : ℝ} (hε1 : 0 < ε1) :
    ∃ t0 : ℝ, 0 < t0 ∧ t0 ≤ 1 ∧ Vb E Cd t0 t0 ≤ 1 + ε1 := by
  have hc : Continuous fun t : ℝ => Vb E Cd t t := by
    unfold Vb
    exact (continuous_const.mul Real.continuous_sqrt).max (by fun_prop)
  have h0 : Vb E Cd 0 0 = 1 := by simp [Vb]
  have hev : ∀ᶠ t in 𝓝 (0:ℝ), Vb E Cd t t < 1 + ε1 := by
    have := hc.tendsto 0
    rw [h0] at this
    exact (tendsto_order.1 this).2 _ (by linarith)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min (r / 2) 1, lt_min (by linarith) one_pos, min_le_right _ _, (hball ?_).le⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (by linarith) one_pos)]
  exact (min_le_left _ _).trans_lt (by linarith)

/-- `d_B ≤ G₁/K + (4/π)C_H ρ^θ` 与 `d_B ≥ 0` -/
lemma dBnd_le2 {μ Q Kc K ρ : ℝ} (hm : 4 ≤ m) (hK : 1 ≤ K) (hCs : 0 ≤ Cside μ Q)
    (hcD : 0 ≤ cD μ Q Kc m) (hCK : 0 ≤ CKf μ Q Kc m) (hCH : 0 ≤ CHol μ Q Kc m) (hρ : 0 ≤ ρ) :
    0 ≤ dBnd μ Q Kc K ρ m ∧
      dBnd μ Q Kc K ρ m ≤ 2 / π * (4 * Cside μ Q * cD μ Q Kc m + 2 * (CKf μ Q Kc m / ((m:ℝ) - 3))) / K +
        4 / π * CHol μ Q Kc m * ρ ^ (((m:ℝ) - 3) / ((m:ℝ) + 1)) := by
  have hK0 : 0 < K := by linarith
  have hm4 : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hm3 : (0:ℝ) < (m:ℝ) - 3 := by linarith
  have hπ : (0:ℝ) ≤ 2 / π := (div_pos two_pos Real.pi_pos).le
  have hπ4 : (0:ℝ) ≤ 4 / π := (div_pos (by norm_num) Real.pi_pos).le
  have hpow : K ^ (m - 1) = K ^ (m - 3) * K ^ 2 := by rw [← pow_add]; congr 1; omega
  have hK3 : K ≤ K ^ (m - 3) := le_self_pow₀ hK (by omega)
  have h1 : 4 * Cside μ Q * (cD μ Q Kc m / K ^ (m - 1)) * K ^ 2 =
      4 * Cside μ Q * cD μ Q Kc m * (1 / K ^ (m - 3)) := by
    rw [hpow]; field_simp
  have h1' : 1 / K ^ (m - 3) ≤ 1 / K := one_div_le_one_div_of_le hK0 hK3
  have h2 : K ^ ((3:ℝ) - m) ≤ 1 / K := by
    have := Real.rpow_le_rpow_of_exponent_le hK (show (3:ℝ) - m ≤ -1 by linarith)
    rwa [Real.rpow_neg_one, ← one_div] at this
  have hA : 0 ≤ 4 * Cside μ Q * cD μ Q Kc m := mul_nonneg (mul_nonneg (by norm_num) hCs) hcD
  have t1 : 0 ≤ 4 * Cside μ Q * cD μ Q Kc m * (1 / K ^ (m - 3)) := mul_nonneg hA (by positivity)
  have t2 : 0 ≤ CKf μ Q Kc m * (K ^ ((3:ℝ) - m) / ((m:ℝ) - 3)) :=
    mul_nonneg hCK (div_nonneg (Real.rpow_nonneg hK0.le _) hm3.le)
  have t3 : 0 ≤ 4 / π * CHol μ Q Kc m * ρ ^ (((m:ℝ) - 3) / ((m:ℝ) + 1)) :=
    mul_nonneg (mul_nonneg hπ4 hCH) (Real.rpow_nonneg hρ _)
  unfold dBnd etaT
  rw [h1]
  refine ⟨add_nonneg (mul_nonneg hπ (by linarith)) t3, ?_⟩
  have u1 : 4 * Cside μ Q * cD μ Q Kc m * (1 / K ^ (m - 3)) ≤ 4 * Cside μ Q * cD μ Q Kc m * (1 / K) :=
    mul_le_mul_of_nonneg_left h1' hA
  have u2 : CKf μ Q Kc m * (K ^ ((3:ℝ) - m) / ((m:ℝ) - 3)) ≤ CKf μ Q Kc m * (1 / K / ((m:ℝ) - 3)) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 hm3.le) hCK
  have u3 : 4 * Cside μ Q * cD μ Q Kc m * (1 / K ^ (m - 3)) +
      2 * (CKf μ Q Kc m * (K ^ ((3:ℝ) - m) / ((m:ℝ) - 3))) ≤
      4 * Cside μ Q * cD μ Q Kc m * (1 / K) + 2 * (CKf μ Q Kc m * (1 / K / ((m:ℝ) - 3))) := by
    linarith
  have := mul_le_mul_of_nonneg_left u3 hπ
  have e : 2 / π * (4 * Cside μ Q * cD μ Q Kc m * (1 / K) + 2 * (CKf μ Q Kc m * (1 / K / ((m:ℝ) - 3)))) =
      2 / π * (4 * Cside μ Q * cD μ Q Kc m + 2 * (CKf μ Q Kc m / ((m:ℝ) - 3))) / K := by
    field_simp
  linarith

/-- 最后的算术 -/
lemma lower_arith {P u ς δ D LM C2 ε ε1 ε2 S Cs CU Cl CX p ell r : ℝ}
    (hP : 0 ≤ P) (hu : 0 ≤ u) (hδ : 0 < δ) (hε1 : 0 ≤ ε1) (hε1h : 2 * ε1 ≤ 1)
    (hςδ : δ ≤ ς * (1 + 2 * ε1)) (hell : ς * (D - C2) ≤ ell) (hDC : C2 ≤ D) (hC2 : 0 ≤ C2)
    (hD1 : 1 ≤ D) (hLM : LM ≤ D) (hS0 : 0 ≤ S) (hS : S ≤ ε2) (hCs : 0 ≤ Cs) (hCU : 0 ≤ CU)
    (hCl : 0 ≤ Cl) (hp : 0 ≤ p)
    (h1 : P * u * (2 * ε1) ≤ ε / 3) (h2 : Cs * P * CU * (1 + Cl) * ε2 ≤ ε / 3)
    (h3 : P * u * C2 + Cs * P * |CX| * p ≤ ε / 3 * D)
    (hr : P * ell * u - Cs * (P * (CX * p * δ) + P * (δ * LM + Cl * δ) * CU * S) ≤ r) :
    (P * u - ε) * δ * D ≤ r := by
  have hpos : 0 < 1 + 2 * ε1 := by linarith
  have hς' : δ * (1 - 2 * ε1) ≤ ς := by
    have : δ * (1 - 2 * ε1) * (1 + 2 * ε1) ≤ ς * (1 + 2 * ε1) := by
      nlinarith [mul_nonneg hδ.le (sq_nonneg ε1)]
    exact le_of_mul_le_mul_right this hpos
  have hell2 : δ * (1 - 2 * ε1) * (D - C2) ≤ ell :=
    le_trans (mul_le_mul_of_nonneg_right hς' (by linarith)) hell
  have hA : P * u * (δ * (1 - 2 * ε1) * (D - C2)) ≤ P * ell * u := by
    have := mul_le_mul_of_nonneg_left hell2 (mul_nonneg hP hu)
    linarith [show P * u * ell = P * ell * u by ring]
  have hX1 : P * (CX * p * δ) ≤ P * (|CX| * p * δ) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self CX) hp) hδ.le) hP
  have hX2 : (δ * LM + Cl * δ) * (CU * S) ≤ (δ * D * (1 + Cl)) * (CU * ε2) := by
    have a1 : δ * LM + Cl * δ ≤ δ * D * (1 + Cl) := by
      have := mul_le_mul_of_nonneg_left hLM hδ.le
      have : Cl * δ ≤ δ * D * Cl := by nlinarith [mul_nonneg hCl hδ.le]
      nlinarith
    have a2 : CU * S ≤ CU * ε2 := mul_le_mul_of_nonneg_left hS hCU
    have a3 : 0 ≤ δ * D * (1 + Cl) := by positivity
    exact mul_le_mul a1 a2 (mul_nonneg hCU hS0) a3
  have hB : Cs * (P * (CX * p * δ) + P * (δ * LM + Cl * δ) * CU * S) ≤
      Cs * P * |CX| * p * δ + Cs * P * CU * (1 + Cl) * ε2 * (δ * D) := by
    have e1 : P * (δ * LM + Cl * δ) * CU * S = P * ((δ * LM + Cl * δ) * (CU * S)) := by ring
    have hX2' := mul_le_mul_of_nonneg_left hX2 hP
    have hsum : P * (CX * p * δ) + P * (δ * LM + Cl * δ) * CU * S ≤
        P * (|CX| * p * δ) + P * ((δ * D * (1 + Cl)) * (CU * ε2)) := by rw [e1]; linarith
    have := mul_le_mul_of_nonneg_left hsum hCs
    calc _ ≤ Cs * (P * (|CX| * p * δ) + P * ((δ * D * (1 + Cl)) * (CU * ε2))) := this
      _ = _ := by ring
  have k1 : P * u * (2 * ε1) * (δ * D) ≤ ε / 3 * (δ * D) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  have k2 : Cs * P * CU * (1 + Cl) * ε2 * (δ * D) ≤ ε / 3 * (δ * D) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  have k3 : (P * u * C2 + Cs * P * |CX| * p) * δ ≤ ε / 3 * D * δ :=
    mul_le_mul_of_nonneg_right h3 hδ.le
  have k4 : 0 ≤ P * u * (2 * ε1) * δ * C2 := by
    have := mul_nonneg (mul_nonneg hP hu) (mul_nonneg (by linarith : (0:ℝ) ≤ 2 * ε1) hδ.le)
    nlinarith
  nlinarith [hA, hB, hr, k1, k2, k3, k4]

end PaperVerify.IM1

#print axioms PaperVerify.IM1.ell_norm_swap
#print axioms PaperVerify.IM1.Vb_small
#print axioms PaperVerify.IM1.dBnd_le2
#print axioms PaperVerify.IM1.lower_arith
