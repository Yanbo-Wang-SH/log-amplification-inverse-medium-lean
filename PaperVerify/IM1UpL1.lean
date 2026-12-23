import PaperVerify.IM1Scal3
import PaperVerify.IM1Inter6
import PaperVerify.IM1Small

/-!
# lem:upper（一）：`𝔄_p` 的定义与单个容许对的显式上界

* `Ap cd p = (2/π) sup_{q∈𝒬} ‖U_q‖_p`（论文 Section 2 的 `𝔄_p`）；`Uq_le_Ap`；
* `pair_upper`：对 `W_p` 中的一对（截断解 `T, T̃`），
  `‖q_K − q̃_K‖_p ≤ δ𝔄_p log min(K,L) + (2/π)C_U C_ℓ δ + C_S((2/π)C_dec pδ + |ℓ|C_U(d_B + ε))`，
  其中 `|ℓ| ≤ (2/π)(δ log K + C_ℓδ)`（lem:intermediate(iii)）。
-/

open Complex Real MeasureTheory Set Filter Topology intervalIntegral
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen PaperVerify.Chen.Obs
open scoped ENNReal

namespace PaperVerify.IM1

variable {n0 Mq K0 : ℝ} {m : ℕ} {q0 : ℝ → ℝ}

lemma cd_s3 (cd : ClassData n0 Mq (m + 1) q0) : 3 ≤ m + 1 := by have := cd.s_ge; omega

/-- `𝔄_p = (2/π) sup_{q∈𝒬} ‖U_q‖_p` -/
noncomputable def Ap (cd : ClassData n0 Mq (m + 1) q0) (p : ℝ) : ℝ :=
  2 / π * sSup {r | ∃ q, ∃ h : InQ n0 Mq (m + 1) q0 q,
    r = (eLpNorm (Uq (toMed h cd.n0_pos (cd_s3 cd))) (ENNReal.ofReal p) μ01).toReal}

lemma good_of_InQ {q : ℝ → ℝ} (cd : ClassData n0 Mq (m + 1) q0) (h : InQ n0 Mq (m + 1) q0 q)
    (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0) :
    Good n0 (Mq + K0) (Mq + K0) m (toMed h cd.n0_pos (cd_s3 cd)) :=
  ⟨toMed_InZ h cd.n0_pos (cd_s3 cd) cd.q0_smooth hK0, by exact_mod_cast h.1,
    h.deriv_bound cd.q0_smooth hK0⟩

/-- `(2/π)‖U_q‖_p ≤ 𝔄_p`，且 `𝔄_p ≤ (2/π)C_U` -/
lemma Uq_le_Ap (cd : ClassData n0 Mq (m + 1) q0) (hm : 4 ≤ m)
    (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0) {q : ℝ → ℝ}
    (h : InQ n0 Mq (m + 1) q0 q) (p : ℝ) :
    2 / π * (eLpNorm (Uq (toMed h cd.n0_pos (cd_s3 cd))) (ENNReal.ofReal p) μ01).toReal ≤
      Ap cd p ∧ Ap cd p ≤ 2 / π * CU n0 (Mq + K0) (Mq + K0) m := by
  have hbd : ∀ r ∈ {r | ∃ q, ∃ h : InQ n0 Mq (m + 1) q0 q,
      r = (eLpNorm (Uq (toMed h cd.n0_pos (cd_s3 cd))) (ENNReal.ofReal p) μ01).toReal},
      r ≤ CU n0 (Mq + K0) (Mq + K0) m := by
    rintro r ⟨q', h', rfl⟩
    obtain ⟨hZ, hq, hK⟩ := good_of_InQ cd h' hK0
    exact Uq_Lp hZ hq hK hm _
  have hπ : (0:ℝ) ≤ 2 / π := (div_pos two_pos Real.pi_pos).le
  refine ⟨mul_le_mul_of_nonneg_left (le_csSup ⟨_, hbd⟩ ⟨q, h, rfl⟩) hπ,
    mul_le_mul_of_nonneg_left (csSup_le ⟨_, ⟨q, h, rfl⟩⟩ hbd) hπ⟩

lemma Cscal_mono {μ Q K : ℝ} {m : ℕ} (hQ : 0 ≤ Q) (hC : 0 ≤ CKim μ Q K m) {d1 d2 : ℝ}
    (h0 : 0 ≤ d1) (h12 : d1 ≤ d2) : 0 ≤ Cscal μ Q K m d1 ∧ Cscal μ Q K m d1 ≤ Cscal μ Q K m d2 := by
  unfold Cscal
  have hQ1 : (0:ℝ) < (1 + Q)⁻¹ := inv_pos.2 (by linarith)
  have hc : 0 ≤ 4 / π * CKim μ Q K m := mul_nonneg (div_pos (by norm_num) Real.pi_pos).le hC
  set x1 := 2 * (4 / π * CKim μ Q K m + d1) / (1 + Q)⁻¹
  set x2 := 2 * (4 / π * CKim μ Q K m + d2) / (1 + Q)⁻¹
  have hx1 : 0 ≤ x1 := div_nonneg (by linarith) hQ1.le
  have hx12 : x1 ≤ x2 := div_le_div_of_nonneg_right (by linarith) hQ1.le
  have hA : 0 ≤ 2 / (1 + Q)⁻¹ := div_nonneg zero_le_two hQ1.le
  constructor
  · exact mul_nonneg hA (by have := mul_nonneg hx1 (Real.exp_pos x1).le; linarith)
  · refine mul_le_mul_of_nonneg_left ?_ hA
    have := mul_le_mul hx12 (Real.exp_le_exp.2 hx12) (Real.exp_pos _).le (hx1.trans hx12)
    linarith

lemma Damp_log_nonneg {s : ℕ} {K δ : ℝ} (hK : 1 ≤ K) : 0 ≤ Real.log (min K (Lamp s K δ)) := by
  apply Real.log_nonneg
  refine le_min hK ?_
  unfold Lamp; linarith [le_max_left 0 (Real.log (1 / (δ * K ^ s)))]

/-- 单个容许对的显式上界 -/
theorem pair_upper (cd : ClassData n0 Mq (m + 1) q0) (hm : 4 ≤ m)
    (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0) {q qt : ℝ → ℝ}
    (h : InQ n0 Mq (m + 1) q0 q) (ht : InQ n0 Mq (m + 1) q0 qt) {a δ p ρ : ℝ} (T Tt : TS a)
    (hT : ∀ k, T.d k = dq q k) (hTt : ∀ k, Tt.d k = dq qt k) (hδ0 : 0 < δ)
    (hδ : ∀ k ∈ Icc (-a) a, ‖dq q k - dq qt k‖ ≤ δ) (hp : 2 ≤ p)
    (ha : a1 n0 (Mq + K0) (Mq + K0) m ≤ a) (ha2 : 2 ≤ a)
    (hρ : ∀ x ∈ Icc (0:ℝ) 1, |qt x - q x| ≤ ρ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hηa : a * etaT n0 (Mq + K0) (Mq + K0) a m ≤ 1)
    (hr : cH n0 (Mq + K0) (Mq + K0) m / a ^ (m - 1) + ρ ≤ n0 / 2)
    (hεs : 2 * (cH n0 (Mq + K0) (Mq + K0) m / a ^ (m - 1) + ρ) / n0 ^ 2 ≤ (1 + (Mq + K0))⁻¹ / 2)
    (hdB0 : 0 ≤ dBnd n0 (Mq + K0) (Mq + K0) a ρ m) (hdB : dBnd n0 (Mq + K0) (Mq + K0) a ρ m ≤ 1) :
    (eLpNorm (fun x => T.q x - Tt.q x) (ENNReal.ofReal p) μ01).toReal ≤
      δ * Ap cd p * Real.log (min a (Lamp (m + 1) a δ)) +
        2 / π * CU n0 (Mq + K0) (Mq + K0) m * Cell3 n0 (Mq + K0) (Mq + K0) (m + 1) (Mq + K0) m * δ +
        Cscal n0 (Mq + K0) (Mq + K0) m 1 *
          (2 / π * (CdecX n0 (Mq + K0) (Mq + K0) m * p * δ) +
            2 / π * (δ * Real.log a + Cell3 n0 (Mq + K0) (Mq + K0) (m + 1) (Mq + K0) m * δ) *
              CU n0 (Mq + K0) (Mq + K0) m *
              (dBnd n0 (Mq + K0) (Mq + K0) a ρ m +
                2 * (cH n0 (Mq + K0) (Mq + K0) m / a ^ (m - 1) + ρ) / n0 ^ 2)) := by
  set M := toMed h cd.n0_pos (cd_s3 cd)
  set Mt := toMed ht cd.n0_pos (cd_s3 cd)
  have hM := good_of_InQ cd h hK0
  have hMt := good_of_InQ cd ht hK0
  obtain ⟨hZ, hq, hK⟩ := hM
  obtain ⟨hZt, hqt, hKt⟩ := hMt
  have hd : ∀ k, T.d k = pz M.q k 0 := fun k => hT k
  have hdt : ∀ k, Tt.d k = pz Mt.q k 0 := fun k => hTt k
  have hδ' : ∀ k ∈ Icc (-a) a, ‖pz M.q k 0 - pz Mt.q k 0‖ ≤ δ := hδ
  have hρ' : ∀ x ∈ Icc (0:ℝ) 1, |Mt.q x - M.q x| ≤ ρ := hρ
  set ℓ := 2 / π * (Bao.ell T Tt (eps T Tt)).re with hℓ
  have hsc := lem_scalar ⟨hZ, hq, hK⟩ ⟨hZt, hqt, hKt⟩ hm ha T Tt hd hdt hp hδ' hρ' hρ0 hρ1 hηa hr hεs
  rw [← hℓ] at hsc
  -- `|ℓ|` 的界
  have ha1 : (1:ℝ) ≤ a := by linarith
  have hell := ell_iii hZ hZt (s := m + 1) (R := Mq + K0) (by exact_mod_cast hq)
    (fun x => hK (m + 1) le_rfl x) (by exact_mod_cast hqt) (fun x => hKt (m + 1) le_rfl x)
    hq hK hqt hKt (by omega) ha2 hδ0 (fun x hx => hδ' x (abs_le.1 hx))
  rw [← ell_eq_gam T Tt ha1 hd hdt] at hell
  have hπ : (0:ℝ) ≤ 2 / π := (div_pos two_pos Real.pi_pos).le
  set Cl := Cell3 n0 (Mq + K0) (Mq + K0) (m + 1) (Mq + K0) m
  set LM := Real.log (min a (Lamp (m + 1) a δ))
  have hℓb : |ℓ| ≤ 2 / π * (δ * LM + Cl * δ) := by
    rw [hℓ, abs_mul, abs_of_nonneg hπ]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hell) hπ
  have hL1 : 0 < Lamp (m + 1) a δ := by
    unfold Lamp
    have := le_max_left (0:ℝ) (Real.log (1 / (δ * a ^ (m + 1))))
    linarith
  have hLMa : LM ≤ Real.log a :=
    Real.log_le_log (lt_min (by linarith) hL1) (min_le_left _ _)
  have hLM0 : 0 ≤ LM := Damp_log_nonneg ha1
  have hℓb' : |ℓ| ≤ 2 / π * (δ * Real.log a + Cl * δ) := by
    refine hℓb.trans (mul_le_mul_of_nonneg_left ?_ hπ)
    have := mul_le_mul_of_nonneg_left hLMa hδ0.le
    linarith
  -- `‖q̂‖ ≤ |ℓ|‖U‖ + ‖q̂ − ℓU‖`
  have hUc := (Uq_spec hZ hq hK hm).1
  have hfc : Continuous fun x => T.q x - Tt.q x := T.cq.sub Tt.cq
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have htri := eLpNorm_rev_tri (f := fun x => T.q x - Tt.q x) (g := fun x => ℓ * Uq M x) hfc
    (continuous_const.mul hUc) hp1
  have hsm : (eLpNorm (fun x => ℓ * Uq M x) (ENNReal.ofReal p) μ01).toReal =
      |ℓ| * (eLpNorm (Uq M) (ENNReal.ofReal p) μ01).toReal := by
    have e : (fun x => ℓ * Uq M x) = ℓ • Uq M := rfl
    rw [e, eLpNorm_const_smul, ENNReal.toReal_mul]
    simp
  have e2 : (fun x => T.q x - Tt.q x) - (fun x => ℓ * Uq M x) =
      fun x => (T.q x - Tt.q x) - ℓ * Uq M x := rfl
  rw [e2, hsm] at htri
  -- `|ℓ|‖U‖ ≤ δ𝔄_p LM + (2/π)C_U C_ℓ δ`
  obtain ⟨hAp1, hAp2⟩ := Uq_le_Ap cd hm hK0 h p
  set Un := (eLpNorm (Uq M) (ENNReal.ofReal p) μ01).toReal
  have hUn0 : 0 ≤ Un := ENNReal.toReal_nonneg
  have hUnC : Un ≤ CU n0 (Mq + K0) (Mq + K0) m := Uq_Lp hZ hq hK hm _
  have hCl0 : 0 ≤ Cl := by
    have hμ := hZ.hμ
    have hE : 0 < Med.Ebar n0 (Mq + K0) := by have := hZ.hQ; unfold Med.Ebar; positivity
    have hb0 : 0 < n0 / Med.Ebar n0 (Mq + K0) := div_pos hμ hE
    have hcd := Cdec_nonneg hZ hq hK
    have hl : 0 ≤ Real.log (4 * (1 + Real.log (max 1 (C2Q n0 (Mq + K0) (Mq + K0) (m + 1))))) := by
      apply Real.log_nonneg
      have := Real.log_nonneg (le_max_left 1 (C2Q n0 (Mq + K0) (Mq + K0) (m + 1)))
      linarith
    simp only [Cl, Cell3]
    have h1 : 0 ≤ π * (4 / 3) ^ (m + 1 + 1) * Real.exp 1 / (n0 / Med.Ebar n0 (Mq + K0)) := by
      positivity
    have h3 : 0 ≤ 2 * (1 + 1 / (n0 / Med.Ebar n0 (Mq + K0))) * Decay.Cdec n0 (Mq + K0) (Mq + K0) m :=
      mul_nonneg (by positivity) hcd
    linarith
  have hlU : |ℓ| * Un ≤ δ * Ap cd p * LM + 2 / π * CU n0 (Mq + K0) (Mq + K0) m * Cl * δ := by
    have h1 : |ℓ| * Un ≤ 2 / π * (δ * LM + Cl * δ) * Un := mul_le_mul_of_nonneg_right hℓb hUn0
    have hδLM : 0 ≤ δ * LM := mul_nonneg hδ0.le hLM0
    have h2 : δ * LM * (2 / π * Un) ≤ δ * LM * Ap cd p := mul_le_mul_of_nonneg_left hAp1 hδLM
    have h3 : 2 / π * Cl * δ * Un ≤ 2 / π * Cl * δ * CU n0 (Mq + K0) (Mq + K0) m :=
      mul_le_mul_of_nonneg_left hUnC (mul_nonneg (mul_nonneg hπ hCl0) hδ0.le)
    calc |ℓ| * Un ≤ 2 / π * (δ * LM + Cl * δ) * Un := h1
      _ = δ * LM * (2 / π * Un) + 2 / π * Cl * δ * Un := by ring
      _ ≤ δ * LM * Ap cd p + 2 / π * Cl * δ * CU n0 (Mq + K0) (Mq + K0) m := add_le_add h2 h3
      _ = _ := by ring
  -- 余项
  have hdec := decomp_exact hZ hZt hq hK hqt hKt hm ha T Tt hd hdt hp hδ'
  have hdec0 : 0 ≤ CdecX n0 (Mq + K0) (Mq + K0) m * p * δ :=
    le_trans (Real.rpow_nonneg (intervalIntegral.integral_nonneg zero_le_one
      fun x _ => by positivity) _) hdec
  set dB := dBnd n0 (Mq + K0) (Mq + K0) a ρ m
  set ε := 2 * (cH n0 (Mq + K0) (Mq + K0) m / a ^ (m - 1) + ρ) / n0 ^ 2
  have hε0 : 0 ≤ ε := by
    have hcH : 0 ≤ cH n0 (Mq + K0) (Mq + K0) m := by
      have := hZ.hμ; have := hZ.hQ; have := cL_nonneg hZ hq hK
      unfold cH; positivity
    have : 0 ≤ cH n0 (Mq + K0) (Mq + K0) m / a ^ (m - 1) :=
      div_nonneg hcH (pow_nonneg (by linarith) _)
    exact div_nonneg (mul_nonneg zero_le_two (add_nonneg this hρ0.le)) (sq_nonneg _)
  have hCU0 : 0 ≤ CU n0 (Mq + K0) (Mq + K0) m := CU_nonneg hZ hq hK hm
  obtain ⟨hCs0, hCs1⟩ := Cscal_mono (μ := n0) (K := Mq + K0) (m := m) hZ.hQ
    (CKim_nn hZ hq hK hm) hdB0 hdB
  have hB0 : 0 ≤ 2 / π * (CdecX n0 (Mq + K0) (Mq + K0) m * p * δ) +
      |ℓ| * CU n0 (Mq + K0) (Mq + K0) m * (dB + ε) :=
    add_nonneg (mul_nonneg hπ hdec0)
      (mul_nonneg (mul_nonneg (abs_nonneg _) hCU0) (add_nonneg hdB0 hε0))
  have hBB : 2 / π * (CdecX n0 (Mq + K0) (Mq + K0) m * p * δ) +
      |ℓ| * CU n0 (Mq + K0) (Mq + K0) m * (dB + ε) ≤
      2 / π * (CdecX n0 (Mq + K0) (Mq + K0) m * p * δ) +
        2 / π * (δ * Real.log a + Cl * δ) * CU n0 (Mq + K0) (Mq + K0) m * (dB + ε) := by
    have := mul_le_mul_of_nonneg_right hℓb' (mul_nonneg hCU0 (add_nonneg hdB0 hε0))
    linarith [this, show |ℓ| * CU n0 (Mq + K0) (Mq + K0) m * (dB + ε) =
      |ℓ| * (CU n0 (Mq + K0) (Mq + K0) m * (dB + ε)) by ring,
      show 2 / π * (δ * Real.log a + Cl * δ) * CU n0 (Mq + K0) (Mq + K0) m * (dB + ε) =
      2 / π * (δ * Real.log a + Cl * δ) * (CU n0 (Mq + K0) (Mq + K0) m * (dB + ε)) by ring]
  have hrest : (eLpNorm (fun x => (T.q x - Tt.q x) - ℓ * Uq M x) (ENNReal.ofReal p) μ01).toReal ≤
      Cscal n0 (Mq + K0) (Mq + K0) m 1 *
        (2 / π * (CdecX n0 (Mq + K0) (Mq + K0) m * p * δ) +
          2 / π * (δ * Real.log a + Cl * δ) * CU n0 (Mq + K0) (Mq + K0) m * (dB + ε)) := by
    refine hsc.trans ?_
    calc Cscal n0 (Mq + K0) (Mq + K0) m dB *
          (2 / π * (CdecX n0 (Mq + K0) (Mq + K0) m * p * δ) +
            |ℓ| * CU n0 (Mq + K0) (Mq + K0) m * (dB + ε))
        ≤ Cscal n0 (Mq + K0) (Mq + K0) m 1 *
          (2 / π * (CdecX n0 (Mq + K0) (Mq + K0) m * p * δ) +
            |ℓ| * CU n0 (Mq + K0) (Mq + K0) m * (dB + ε)) :=
          mul_le_mul_of_nonneg_right hCs1 hB0
      _ ≤ _ := mul_le_mul_of_nonneg_left hBB (hCs0.trans hCs1)
  linarith [htri, hlU, hrest]

end PaperVerify.IM1

#print axioms PaperVerify.IM1.pair_upper
