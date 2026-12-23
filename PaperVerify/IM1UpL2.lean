import PaperVerify.IM1UpL1

/-!
# lem:upper（二）：渐近整理

`κ = (m−1)(m−3)/(m+1)`，`ρ = R₀/K^{m−1}`（cor:bias 与 `N_K(ε) ≤ δ(1+log K)`）。
对 `K ≥ 1`：`d_B ≤ D₀K^{−κ}`（`dBnd_le`），`log K · K^{−κ} ≤ 1/κ`，于是 `pair_upper` 的余项 `≤ C p δ`。
**lem:upper**：`K ≥ K_*`，`0 < δ ≤ K^{−s}`，`2 ≤ p` 时 `W_p(K,δ) ≤ δ(𝔄_p log min(K,L) + C p)`。
-/

open Complex Real MeasureTheory Set Filter Topology intervalIntegral
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen PaperVerify.Chen.Obs
open scoped ENNReal

namespace PaperVerify.IM1

variable {n0 Mq K0 : ℝ} {m : ℕ} {q0 : ℝ → ℝ}

/-- `κ = (m−1)(m−3)/(m+1)` -/
noncomputable def κc (m : ℕ) : ℝ := ((m:ℝ) - 1) * (((m:ℝ) - 3) / ((m:ℝ) + 1))

/-- `D₀ = (2/π)(4C_side c_D + 2C_K/(m−3)) + (4/π) C_Höl R₀^θ` -/
noncomputable def D0c (μ Q Kc R0 : ℝ) (m : ℕ) : ℝ :=
  2 / π * (4 * Cside μ Q * cD μ Q Kc m + 2 * (CKf μ Q Kc m / ((m:ℝ) - 3))) +
    4 / π * CHol μ Q Kc m * R0 ^ (((m:ℝ) - 3) / ((m:ℝ) + 1))

lemma κc_pos (hm : 4 ≤ m) : 0 < κc m := by
  have : (4:ℝ) ≤ m := by exact_mod_cast hm
  unfold κc
  exact mul_pos (by linarith) (div_pos (by linarith) (by linarith))

lemma κc_le (hm : 4 ≤ m) : κc m ≤ (m:ℝ) - 3 := by
  have : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (0:ℝ) < (m:ℝ) + 1 := by linarith
  unfold κc
  rw [mul_div_assoc', div_le_iff₀ hm1]
  nlinarith

lemma inv_pow_le_e {K κ : ℝ} (hK : 1 ≤ K) {n : ℕ} (h : κ ≤ n) : 1 / K ^ n ≤ K ^ (-κ) := by
  rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hK (by linarith)

lemma log_mul_e {K κ : ℝ} (hK : 1 ≤ K) (hκ : 0 < κ) : Real.log K * K ^ (-κ) ≤ 1 / κ := by
  have hK0 : 0 < K := by linarith
  have h := Real.log_le_rpow_div hK0.le hκ
  have hp : 0 < K ^ κ := Real.rpow_pos_of_pos hK0 κ
  calc Real.log K * K ^ (-κ) ≤ K ^ κ / κ * K ^ (-κ) :=
        mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hK0.le _)
    _ = 1 / κ := by
        rw [Real.rpow_neg hK0.le]
        field_simp

lemma e_le_one {K κ : ℝ} (hK : 1 ≤ K) (hκ : 0 < κ) : K ^ (-κ) ≤ 1 := by
  have := Real.rpow_le_rpow_of_exponent_le hK (show -κ ≤ 0 by linarith)
  rwa [Real.rpow_zero] at this

/-- `0 ≤ d_B ≤ D₀ K^{−κ}`（`ρ = R₀/K^{m−1}`） -/
lemma dBnd_le {μ Q Kc K R0 : ℝ} (hm : 4 ≤ m) (hK : 1 ≤ K) (hCs : 0 ≤ Cside μ Q)
    (hcD : 0 ≤ cD μ Q Kc m) (hCK : 0 ≤ CKf μ Q Kc m) (hCH : 0 ≤ CHol μ Q Kc m) (hR0 : 0 ≤ R0) :
    0 ≤ dBnd μ Q Kc K (R0 / K ^ (m - 1)) m ∧
      dBnd μ Q Kc K (R0 / K ^ (m - 1)) m ≤ D0c μ Q Kc R0 m * K ^ (-κc m) ∧
      0 ≤ D0c μ Q Kc R0 m := by
  have hK0 : 0 < K := by linarith
  have hm4 : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hm3 : (0:ℝ) < (m:ℝ) - 3 := by linarith
  have hκm3 := κc_le hm
  have hπ : (0:ℝ) ≤ 2 / π := (div_pos two_pos Real.pi_pos).le
  have hπ4 : (0:ℝ) ≤ 4 / π := (div_pos (by norm_num) Real.pi_pos).le
  have hpow : K ^ (m - 1) = K ^ (m - 3) * K ^ 2 := by rw [← pow_add]; congr 1; omega
  have hc3 : (((m - 3 : ℕ)) : ℝ) = (m:ℝ) - 3 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have h1 : 4 * Cside μ Q * (cD μ Q Kc m / K ^ (m - 1)) * K ^ 2 =
      4 * Cside μ Q * (cD μ Q Kc m * (1 / K ^ (m - 3))) := by
    rw [hpow]; field_simp
  have h1' : 1 / K ^ (m - 3) ≤ K ^ (-κc m) := inv_pow_le_e hK (by rw [hc3]; exact hκm3)
  have h2 : K ^ ((3:ℝ) - m) ≤ K ^ (-κc m) := Real.rpow_le_rpow_of_exponent_le hK (by linarith)
  have h3 : (R0 / K ^ (m - 1)) ^ (((m:ℝ) - 3) / ((m:ℝ) + 1)) =
      R0 ^ (((m:ℝ) - 3) / ((m:ℝ) + 1)) * K ^ (-κc m) := by
    rw [Real.div_rpow hR0 (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hK0.le,
      Real.rpow_neg hK0.le, div_eq_mul_inv]
    congr 2
    unfold κc
    push_cast [Nat.cast_sub (show 1 ≤ m by omega)]
    ring
  set e := K ^ (-κc m) with he
  have he0 : 0 ≤ e := Real.rpow_nonneg hK0.le _
  have t1 : 0 ≤ 4 * Cside μ Q * (cD μ Q Kc m * (1 / K ^ (m - 3))) := by
    have : 0 ≤ 1 / K ^ (m - 3) := by positivity
    exact mul_nonneg (mul_nonneg (by norm_num) hCs) (mul_nonneg hcD this)
  have t2 : 0 ≤ CKf μ Q Kc m * (K ^ ((3:ℝ) - m) / ((m:ℝ) - 3)) :=
    mul_nonneg hCK (div_nonneg (Real.rpow_nonneg hK0.le _) hm3.le)
  have hR : 0 ≤ R0 ^ (((m:ℝ) - 3) / ((m:ℝ) + 1)) := Real.rpow_nonneg hR0 _
  have t3 : 0 ≤ 4 / π * CHol μ Q Kc m * (R0 ^ (((m:ℝ) - 3) / ((m:ℝ) + 1)) * e) :=
    mul_nonneg (mul_nonneg hπ4 hCH) (mul_nonneg hR he0)
  have hT1 : 4 * Cside μ Q * (cD μ Q Kc m * (1 / K ^ (m - 3))) ≤ 4 * Cside μ Q * (cD μ Q Kc m * e) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1' hcD) (mul_nonneg (by norm_num) hCs)
  have hT2 : CKf μ Q Kc m * (K ^ ((3:ℝ) - m) / ((m:ℝ) - 3)) ≤ CKf μ Q Kc m * (e / ((m:ℝ) - 3)) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 hm3.le) hCK
  have hD : 0 ≤ D0c μ Q Kc R0 m := by
    unfold D0c
    have a1 : 0 ≤ 4 * Cside μ Q * cD μ Q Kc m := mul_nonneg (mul_nonneg (by norm_num) hCs) hcD
    have a2 : 0 ≤ CKf μ Q Kc m / ((m:ℝ) - 3) := div_nonneg hCK hm3.le
    exact add_nonneg (mul_nonneg hπ (by linarith)) (mul_nonneg (mul_nonneg hπ4 hCH) hR)
  refine ⟨?_, ?_, hD⟩
  · unfold dBnd etaT
    rw [h1, h3]
    exact add_nonneg (mul_nonneg hπ (by linarith)) t3
  · unfold dBnd etaT
    rw [h1, h3]
    have hle : 4 * Cside μ Q * (cD μ Q Kc m * (1 / K ^ (m - 3))) +
        2 * (CKf μ Q Kc m * (K ^ ((3:ℝ) - m) / ((m:ℝ) - 3))) ≤
        4 * Cside μ Q * (cD μ Q Kc m * e) + 2 * (CKf μ Q Kc m * (e / ((m:ℝ) - 3))) := by linarith
    have := mul_le_mul_of_nonneg_left hle hπ
    calc _ ≤ 2 / π * (4 * Cside μ Q * (cD μ Q Kc m * e) + 2 * (CKf μ Q Kc m * (e / ((m:ℝ) - 3)))) +
          4 / π * CHol μ Q Kc m * (R0 ^ (((m:ℝ) - 3) / ((m:ℝ) + 1)) * e) := by linarith
      _ = D0c μ Q Kc R0 m * e := by unfold D0c; ring

lemma cont_dq {q : ℝ → ℝ} (h : InQ n0 Mq (m + 1) q0 q) (hn0 : 0 < n0) (hm : 4 ≤ m)
    (hq0 : ContDiff ℝ ((m + 1 : ℕ)) q0) (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0) :
    Continuous fun k : ℝ => dq q k := by
  have hZ := toMed_InZ h hn0 (by omega : 3 ≤ m + 1) hq0 hK0
  have hc := (continuous_pzE hZ).comp
    (continuous_id.prodMk continuous_const : Continuous fun k : ℝ => (k, (0:ℝ)))
  refine hc.congr fun k => ?_
  simp only [Function.comp_apply, toMed_q, id_eq]
  rw [pzE_eq k ⟨le_rfl, zero_le_one⟩]
  rfl

lemma Cell3_nn {M : Med} {μ Q : ℝ} (hG : Good μ Q Q m M) : 0 ≤ Cell3 μ Q Q (m + 1) Q m := by
  obtain ⟨hZ, hq, hK⟩ := hG
  have hμ := hZ.hμ
  have hE : 0 < Med.Ebar μ Q := by have := hZ.hQ; unfold Med.Ebar; positivity
  have hb0 : 0 < μ / Med.Ebar μ Q := div_pos hμ hE
  have hcd := Cdec_nonneg hZ hq hK
  have hl : 0 ≤ Real.log (4 * (1 + Real.log (max 1 (C2Q μ Q Q (m + 1))))) := by
    apply Real.log_nonneg
    have := Real.log_nonneg (le_max_left 1 (C2Q μ Q Q (m + 1)))
    linarith
  unfold Cell3
  have h1 : 0 ≤ π * (4 / 3) ^ (m + 1 + 1) * Real.exp 1 / (μ / Med.Ebar μ Q) := by positivity
  have h3 : 0 ≤ 2 * (1 + 1 / (μ / Med.Ebar μ Q)) * Decay.Cdec μ Q Q m :=
    mul_nonneg (by positivity) hcd
  linarith

lemma upper_arith {δ A LM CU Cl Cs1 Cd p lK S D1 κ r : ℝ} (hδ : 0 ≤ δ) (hCU : 0 ≤ CU)
    (hCl : 0 ≤ Cl) (hCs : 0 ≤ Cs1) (hD1 : 0 ≤ D1) (hκ : 0 < κ) (hp : 1 ≤ p)
    (hlS : lK * S ≤ D1 / κ) (hS1 : S ≤ D1)
    (hpu : r ≤ δ * A * LM + 2 / π * CU * Cl * δ +
      Cs1 * (2 / π * (Cd * p * δ) + 2 / π * (δ * lK + Cl * δ) * CU * S)) :
    r ≤ δ * (A * LM + (2 / π * CU * Cl + Cs1 * (2 / π * CU * (D1 / κ + Cl * D1)) +
      Cs1 * (2 / π * Cd)) * p) := by
  have hπ : (0:ℝ) ≤ 2 / π := (div_pos two_pos Real.pi_pos).le
  have hXS : (δ * lK + Cl * δ) * S ≤ δ * (D1 / κ + Cl * D1) := by
    have h2 : Cl * S ≤ Cl * D1 := mul_le_mul_of_nonneg_left hS1 hCl
    have := mul_le_mul_of_nonneg_left (add_le_add hlS h2) hδ
    calc (δ * lK + Cl * δ) * S = δ * (lK * S + Cl * S) := by ring
      _ ≤ _ := this
  have hY : 2 / π * (δ * lK + Cl * δ) * CU * S ≤ 2 / π * CU * (δ * (D1 / κ + Cl * D1)) := by
    have := mul_le_mul_of_nonneg_left hXS (mul_nonneg hπ hCU)
    calc 2 / π * (δ * lK + Cl * δ) * CU * S = 2 / π * CU * ((δ * lK + Cl * δ) * S) := by ring
      _ ≤ _ := this
  have hZ2 := mul_le_mul_of_nonneg_left (add_le_add_left hY (2 / π * (Cd * p * δ))) hCs
  set B := 2 / π * CU * Cl + Cs1 * (2 / π * CU * (D1 / κ + Cl * D1)) with hB
  have hB0 : 0 ≤ B := by
    have : 0 ≤ D1 / κ + Cl * D1 := add_nonneg (div_nonneg hD1 hκ.le) (mul_nonneg hCl hD1)
    exact add_nonneg (mul_nonneg (mul_nonneg hπ hCU) hCl) (mul_nonneg hCs (mul_nonneg (mul_nonneg hπ hCU) this))
  have hBp : δ * B ≤ δ * B * p := by
    have := mul_nonneg (mul_nonneg hδ hB0) (show (0:ℝ) ≤ p - 1 by linarith)
    nlinarith
  have e1 : 2 / π * CU * Cl * δ + Cs1 * (2 / π * (Cd * p * δ) + 2 / π * CU * (δ * (D1 / κ + Cl * D1))) =
      δ * B + δ * (Cs1 * (2 / π * Cd)) * p := by rw [hB]; ring
  have e2 : δ * (A * LM + (B + Cs1 * (2 / π * Cd)) * p) =
      δ * A * LM + δ * B * p + δ * (Cs1 * (2 / π * Cd)) * p := by ring
  rw [e2]
  linarith

attribute [local irreducible] Cell3 Cscal CU CdecX dBnd D0c Ap

/-- **lem:upper** -/
theorem lem_upper (cd : ClassData n0 Mq (m + 1) q0) (hm : 4 ≤ m)
    (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0) :
    ∃ Kst Cup : ℝ, 2 ≤ Kst ∧ ∀ K : ℝ, Kst ≤ K → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / K ^ (m + 1) →
      ∀ p : ℝ, 2 ≤ p →
        BddAbove (WpSet n0 Mq (m + 1) q0 K δ (ENNReal.ofReal p)) ∧
        Wp n0 Mq (m + 1) q0 K δ (ENNReal.ofReal p) ≤
          δ * (Ap cd p * Real.log (min K (Lamp (m + 1) K δ)) + Cup * p) := by
  have hn0 := cd.n0_pos
  have hs3 := cd_s3 cd
  have hq0 : ContDiff ℝ ((m + 1 : ℕ)) q0 := cd.q0_smooth
  have h00 : InQ n0 Mq (m + 1) q0 q0 := by
    refine ⟨cd.q0_smooth, cd.q0_supp, fun j _ x => ?_, cd.q0_lb⟩
    rw [show (fun y => q0 y - q0 y) = fun _ => (0:ℝ) from funext fun y => sub_self _,
      iteratedDeriv_const]
    split_ifs <;> simp [cd.M_pos.le]
  obtain ⟨hZ0, hq0', hK0'⟩ := good_of_InQ cd h00 hK0
  have hμ := hZ0.hμ
  have hQ := hZ0.hQ
  have hm4 : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hm3 : (0:ℝ) < (m:ℝ) - 3 := by linarith
  have hπ : (0:ℝ) ≤ 2 / π := (div_pos two_pos Real.pi_pos).le
  have hκ0 := κc_pos hm
  have hκm3 := κc_le hm
  -- 常数的非负性
  have hcH0 : 0 ≤ cH n0 (Mq + K0) (Mq + K0) m := by
    have := cL_nonneg hZ0 hq0' hK0'; unfold cH; positivity
  have hcD0 : 0 ≤ cD n0 (Mq + K0) (Mq + K0) m := by unfold cD; positivity
  have hCs : 0 ≤ Cside n0 (Mq + K0) := by
    unfold Cside
    have hE : 0 < Med.Ebar n0 (Mq + K0) := by unfold Med.Ebar; positivity
    have hc1 : 0 ≤ c1D n0 (Mq + K0) := c1D_nonneg hZ0
    have hc2 : 0 ≤ c2D n0 (Mq + K0) := by
      unfold c2D
      exact (norm_nonneg _).trans (deriv_bound_real hZ0 0 ⟨le_rfl, zero_le_one⟩)
    positivity
  have hCK : 0 ≤ CKf n0 (Mq + K0) (Mq + K0) m := CKf_nonneg hZ0 hZ0 hq0' hK0' hq0' hK0' hm (t := 0) (u := 0)
    ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩
  have hCH : 0 ≤ CHol n0 (Mq + K0) (Mq + K0) m := by
    unfold CHol
    have h2 : 0 ≤ c1D n0 (Mq + K0) ^ 2 * Real.exp (c1D n0 (Mq + K0)) / 2 := by positivity
    have h3 : 0 ≤ 2 * CKf n0 (Mq + K0) (Mq + K0) m / ((m:ℝ) - 3) := div_nonneg (by linarith) hm3.le
    linarith
  have hCU0 : 0 ≤ CU n0 (Mq + K0) (Mq + K0) m := CU_nonneg hZ0 hq0' hK0' hm
  have hCs1 : 0 ≤ Cscal n0 (Mq + K0) (Mq + K0) m 1 :=
    (Cscal_mono hZ0.hQ (CKim_nn hZ0 hq0' hK0' hm) zero_le_one le_rfl).1
  have hCl0 : 0 ≤ Cell3 n0 (Mq + K0) (Mq + K0) (m + 1) (Mq + K0) m := Cell3_nn ⟨hZ0, hq0', hK0'⟩
  -- 常数
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Lam (Obs.bC n0 (Mq + K0)) (Obs.c1C n0 (Mq + K0) (Mq + K0) m) (Obs.c2C n0 (Mq + K0) (Mq + K0) m)
      (Obs.c5C n0 (Mq + K0) (Mq + K0) m) (1 + (Mq + K0) + Obs.cH n0 (Mq + K0) (Mq + K0) m) := ⟨_, rfl⟩
  obtain ⟨R0, hR0⟩ : ∃ R0, R0 = |Λ| + 2 * cH n0 (Mq + K0) (Mq + K0) m + 1 := ⟨_, rfl⟩
  have hR0p : 0 < R0 := by rw [hR0]; have := abs_nonneg Λ; linarith
  obtain ⟨D1, hD1⟩ : ∃ D1, D1 = D0c n0 (Mq + K0) (Mq + K0) R0 m + 2 * (cH n0 (Mq + K0) (Mq + K0) m + R0) / n0 ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨_, _, hD00⟩ := dBnd_le (K := 1) hm le_rfl hCs hcD0 hCK hCH hR0p.le
  have hε1 : 0 ≤ 2 * (cH n0 (Mq + K0) (Mq + K0) m + R0) / n0 ^ 2 := by
    have : 0 ≤ cH n0 (Mq + K0) (Mq + K0) m + R0 := by linarith
    positivity
  have hD10 : 0 ≤ D1 := by rw [hD1]; linarith
  obtain ⟨cmin, hcmin⟩ : ∃ c, c = min 1 (min (n0 / 2) (n0 ^ 2 * (1 + (Mq + K0))⁻¹ / 4)) := ⟨_, rfl⟩
  have hQ1 : 0 < (1 + (Mq + K0))⁻¹ := inv_pos.2 (by linarith)
  have hcminp : 0 < cmin := by
    rw [hcmin]; exact lt_min one_pos (lt_min (by positivity) (by positivity))
  have hcm1 : cmin ≤ 1 := by rw [hcmin]; exact min_le_left _ _
  have hcm2 : cmin ≤ n0 / 2 := by rw [hcmin]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hcm3 : cmin ≤ n0 ^ 2 * (1 + (Mq + K0))⁻¹ / 4 := by
    rw [hcmin]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨Cbig, hCbig⟩ : ∃ C, C = R0 + cD n0 (Mq + K0) (Mq + K0) m + (cH n0 (Mq + K0) (Mq + K0) m + R0) + D1 := ⟨_, rfl⟩
  have hev : ∀ᶠ K in atTop, Cbig * K ^ (-κc m) < cmin := by
    have ht := (tendsto_rpow_neg_atTop hκ0).const_mul Cbig
    rw [mul_zero] at ht
    exact (tendsto_order.1 ht).2 cmin hcminp
  obtain ⟨A1, hA1⟩ := eventually_atTop.1 hev
  obtain ⟨Cup, hCup⟩ : ∃ C, C = 2 / π * CU n0 (Mq + K0) (Mq + K0) m * Cell3 n0 (Mq + K0) (Mq + K0) (m + 1) (Mq + K0) m +
      Cscal n0 (Mq + K0) (Mq + K0) m 1 * (2 / π * CU n0 (Mq + K0) (Mq + K0) m *
        (D1 / κc m + Cell3 n0 (Mq + K0) (Mq + K0) (m + 1) (Mq + K0) m * D1)) +
      Cscal n0 (Mq + K0) (Mq + K0) m 1 * (2 / π * CdecX n0 (Mq + K0) (Mq + K0) m) := ⟨_, rfl⟩
  set a1v := max (Obs.a1 n0 (Mq + K0) (Mq + K0) m) (Ex.a6 n0 (Mq + K0) (Mq + K0) m) with ha1v
  refine ⟨max (max a1v 2) A1, Cup, le_trans (le_max_right _ _) (le_max_left _ _), ?_⟩
  intro K hK δ hδ0 hδ p hp
  have hKa : a1v ≤ K := (le_max_left _ _).trans ((le_max_left _ _).trans hK)
  have hK2 : 2 ≤ K := (le_max_right _ _).trans ((le_max_left _ _).trans hK)
  have hKA : A1 ≤ K := (le_max_right _ _).trans hK
  have hK1 : (1:ℝ) ≤ K := by linarith
  have hKp : 0 < K := by linarith
  have hce := hA1 K hKA
  set e := K ^ (-κc m) with he
  have he0 : 0 ≤ e := Real.rpow_nonneg hKp.le _
  have he1 : e ≤ 1 := e_le_one hK1 hκ0
  have hcHR : 0 ≤ cH n0 (Mq + K0) (Mq + K0) m + R0 := by linarith
  have hX : ∀ X, 0 ≤ X → X ≤ Cbig → X * e < cmin := fun X _ hXC =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hXC he0) hce
  -- 阈值条件
  set ρ := R0 / K ^ (m - 1) with hρdef
  have hρ0 : 0 < ρ := by positivity
  have hinv1 : 1 / K ^ (m - 1) ≤ e := inv_pow_le_e hK1 (by
    push_cast [Nat.cast_sub (show 1 ≤ m by omega)]; linarith)
  have hρe : ρ ≤ R0 * e := by
    rw [hρdef, show R0 / K ^ (m - 1) = R0 * (1 / K ^ (m - 1)) by ring]
    exact mul_le_mul_of_nonneg_left hinv1 hR0p.le
  have hρ1 : ρ ≤ 1 := by
    have := hX R0 hR0p.le (by rw [hCbig]; linarith); linarith
  have hηa : K * etaT n0 (Mq + K0) (Mq + K0) K m ≤ 1 := by
    unfold etaT
    have hp2 : K ^ (m - 1) = K ^ (m - 2) * K := by rw [← pow_succ]; congr 1; omega
    have e2 : K * (cD n0 (Mq + K0) (Mq + K0) m / K ^ (m - 1)) = cD n0 (Mq + K0) (Mq + K0) m * (1 / K ^ (m - 2)) := by
      rw [hp2]; field_simp
    have hi2 : 1 / K ^ (m - 2) ≤ e := inv_pow_le_e hK1 (by
      push_cast [Nat.cast_sub (show 2 ≤ m by omega)]; linarith)
    rw [e2]
    have := mul_le_mul_of_nonneg_left hi2 hcD0
    have := hX (cD n0 (Mq + K0) (Mq + K0) m) hcD0 (by rw [hCbig]; linarith)
    linarith
  have hcHe : cH n0 (Mq + K0) (Mq + K0) m / K ^ (m - 1) + ρ ≤ (cH n0 (Mq + K0) (Mq + K0) m + R0) * e := by
    have : cH n0 (Mq + K0) (Mq + K0) m / K ^ (m - 1) ≤ cH n0 (Mq + K0) (Mq + K0) m * e := by
      rw [show cH n0 (Mq + K0) (Mq + K0) m / K ^ (m - 1) = cH n0 (Mq + K0) (Mq + K0) m * (1 / K ^ (m - 1)) by ring]
      exact mul_le_mul_of_nonneg_left hinv1 hcH0
    linarith
  have hcHc := hX _ hcHR (by rw [hCbig]; linarith)
  have hr : cH n0 (Mq + K0) (Mq + K0) m / K ^ (m - 1) + ρ ≤ n0 / 2 := by linarith
  have hεs : 2 * (cH n0 (Mq + K0) (Mq + K0) m / K ^ (m - 1) + ρ) / n0 ^ 2 ≤ (1 + (Mq + K0))⁻¹ / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨hdB0, hdBe, -⟩ := dBnd_le (K := K) hm hK1 hCs hcD0 hCK hCH hR0p.le
  rw [← hρdef] at hdB0 hdBe
  have hD0e := hX _ hD00 (by rw [hCbig, hD1]; linarith)
  have hdB : dBnd n0 (Mq + K0) (Mq + K0) K ρ m ≤ 1 := by linarith
  -- `S = d_B + ε`
  have hε0 : 0 ≤ 2 * (cH n0 (Mq + K0) (Mq + K0) m / K ^ (m - 1) + ρ) / n0 ^ 2 := by
    have : 0 ≤ cH n0 (Mq + K0) (Mq + K0) m / K ^ (m - 1) := div_nonneg hcH0 (by positivity)
    have : 0 ≤ cH n0 (Mq + K0) (Mq + K0) m / K ^ (m - 1) + ρ := by linarith
    positivity
  have hεe : 2 * (cH n0 (Mq + K0) (Mq + K0) m / K ^ (m - 1) + ρ) / n0 ^ 2 ≤
      2 * ((cH n0 (Mq + K0) (Mq + K0) m + R0) * e) / n0 ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  set S := dBnd n0 (Mq + K0) (Mq + K0) K ρ m + 2 * (cH n0 (Mq + K0) (Mq + K0) m / K ^ (m - 1) + ρ) / n0 ^ 2 with hS
  have hS0 : 0 ≤ S := by rw [hS]; linarith
  have hSe : S ≤ D1 * e := by
    have : D1 * e = D0c n0 (Mq + K0) (Mq + K0) R0 m * e + 2 * ((cH n0 (Mq + K0) (Mq + K0) m + R0) * e) / n0 ^ 2 := by
      rw [hD1]; ring
    rw [hS, this]; linarith
  have hS1 : S ≤ D1 := hSe.trans (by simpa using mul_le_mul_of_nonneg_left he1 hD10)
  have hlogK0 : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hlS : Real.log K * S ≤ D1 / κc m := by
    have h1 : Real.log K * S ≤ Real.log K * (D1 * e) := mul_le_mul_of_nonneg_left hSe hlogK0
    have h2 : D1 * (Real.log K * e) ≤ D1 * (1 / κc m) :=
      mul_le_mul_of_nonneg_left (log_mul_e hK1 hκ0) hD10
    calc Real.log K * S ≤ Real.log K * (D1 * e) := h1
      _ = D1 * (Real.log K * e) := by ring
      _ ≤ D1 * (1 / κc m) := h2
      _ = D1 / κc m := by ring
  -- 单个元素的界
  set LM := Real.log (min K (Lamp (m + 1) K δ)) with hLM
  have hbound : ∀ r ∈ WpSet n0 Mq (m + 1) q0 K δ (ENNReal.ofReal p),
      r ≤ δ * (Ap cd p * LM + Cup * p) := by
    intro r hmem
    obtain ⟨q, qt, h, ht, hd, T, Tt, hT, hTt, rfl⟩ := WpSet_elim hmem
    have hdK := data_sym h ht hn0 (by omega) hq0 hK0 hd
    have hcont : Continuous fun k : ℝ => dq q k - dq qt k :=
      (cont_dq h hn0 hm hq0 hK0).sub (cont_dq ht hn0 hm hq0 hK0)
    have hN := Nk_le hcont hK1 (fun k hk => hd k hk)
    have hNk0 : 0 ≤ Nk (fun k : ℝ => dq q k - dq qt k) K := by
      unfold Nk
      exact intervalIntegral.integral_nonneg (by linarith) fun k _ => by positivity
    have hNK : Nk (fun k : ℝ => dq q k - dq qt k) K ≤ 1 / K ^ (m - 1) := by
      have hlog : 1 + Real.log K ≤ K := by linarith [Real.log_le_sub_one_of_pos hKp]
      have h1 : δ * (1 + Real.log K) ≤ 1 / K ^ (m + 1) * K :=
        mul_le_mul hδ hlog (by linarith) (by positivity)
      have h2 : 1 / K ^ (m + 1) * K = 1 / K ^ m := by rw [pow_succ]; field_simp
      have h3 : 1 / K ^ m ≤ 1 / K ^ (m - 1) :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hK1 (by omega))
      linarith
    have hrp : K ^ ((1:ℝ) - m) = 1 / K ^ (m - 1) := by
      rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg hKp.le]
      congr 1
      push_cast [Nat.cast_sub (show 1 ≤ m by omega)]
      ring
    have hρq : ∀ x ∈ Icc (0:ℝ) 1, |qt x - q x| ≤ ρ := by
      intro x hx
      rw [abs_sub_comm]
      have hb := cor_bias h ht hn0 hm hq0 hK0 hKa x hx
      rw [hrp, ← hΛ] at hb
      have h4 : Λ * Nk (fun k : ℝ => dq q k - dq qt k) K ≤ |Λ| * (1 / K ^ (m - 1)) :=
        (mul_le_mul_of_nonneg_right (le_abs_self Λ) hNk0).trans
          (mul_le_mul_of_nonneg_left hNK (abs_nonneg _))
      have e5 : ρ = |Λ| * (1 / K ^ (m - 1)) + 2 * cH n0 (Mq + K0) (Mq + K0) m * (1 / K ^ (m - 1)) +
          1 / K ^ (m - 1) := by rw [hρdef, hR0]; ring
      have : (0:ℝ) ≤ 1 / K ^ (m - 1) := by positivity
      linarith
    have hpu := pair_upper cd hm hK0 h ht T Tt hT hTt hδ0 hdK hp ((le_max_left _ _).trans hKa) hK2 hρq hρ0 hρ1 hηa hr hεs
      hdB0 hdB
    rw [hCup]
    exact upper_arith hδ0.le hCU0 hCl0 hCs1 hD10 hκ0 (by linarith) hlS hS1 hpu
  -- 非空
  have hne : (WpSet n0 Mq (m + 1) q0 K δ (ENNReal.ofReal p)).Nonempty := by
    have ha0 : max (Obs.a0 n0 (Mq + K0) (Mq + K0) m) (Ex.a6 n0 (Mq + K0) (Mq + K0) m) ≤ K := by
      refine le_trans (max_le_max ?_ le_rfl) hKa
      exact le_max_left _ _
    obtain ⟨T0, hT0, -⟩ := prop_obs h00 hn0 hm hq0 hK0 ha0
    exact ⟨_, mem_WpSet h00 h00 (fun k _ => by rw [sub_self, norm_zero]; exact hδ0.le)
      T0 T0 hT0 hT0 _⟩
  exact ⟨⟨_, hbound⟩, csSup_le hne hbound⟩

end PaperVerify.IM1

#print axioms PaperVerify.IM1.lem_upper
