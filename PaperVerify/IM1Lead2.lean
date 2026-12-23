import PaperVerify.IM1UpL2
import PaperVerify.IM1Lead1

/-!
# thm:lead（二）：单个容许对的显式下界

`pair_lower`：`‖q_K − q̃_K‖_p ≥ (2/π)|ℓ_B|‖U_q‖_p − C_S((2/π)C_dec pδ + (2/π)(δ log K + C_ℓδ)C_U(d_B + ε))`，
与 `pair_upper` 同样由 lem:scalar、lem:intermediate(iii) 得到；`|Re ℓ_B| = |ℓ_B|` 用 `ell_re_abs`。
-/

open Complex Real MeasureTheory Set Filter Topology intervalIntegral
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen PaperVerify.Chen.Obs
open scoped ENNReal

namespace PaperVerify.IM1

variable {n0 Mq K0 : ℝ} {m : ℕ} {q0 : ℝ → ℝ}

/-- 单个容许对的显式下界 -/
theorem pair_lower (cd : ClassData n0 Mq (m + 1) q0) (hm : 4 ≤ m)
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
    2 / π * ‖Bao.ell T Tt (eps T Tt)‖ *
        (eLpNorm (Uq (toMed h cd.n0_pos (cd_s3 cd))) (ENNReal.ofReal p) μ01).toReal -
      Cscal n0 (Mq + K0) (Mq + K0) m 1 *
          (2 / π * (CdecX n0 (Mq + K0) (Mq + K0) m * p * δ) +
            2 / π * (δ * Real.log (min a (Lamp (m + 1) a δ)) + Cell3 n0 (Mq + K0) (Mq + K0) (m + 1) (Mq + K0) m * δ) *
              CU n0 (Mq + K0) (Mq + K0) m *
              (dBnd n0 (Mq + K0) (Mq + K0) a ρ m +
                2 * (cH n0 (Mq + K0) (Mq + K0) m / a ^ (m - 1) + ρ) / n0 ^ 2)) ≤
      (eLpNorm (fun x => T.q x - Tt.q x) (ENNReal.ofReal p) μ01).toReal := by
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
  have htri := eLpNorm_rev_tri (f := fun x => ℓ * Uq M x) (g := fun x => T.q x - Tt.q x)
    (continuous_const.mul hUc) hfc hp1
  have hsm : (eLpNorm (fun x => ℓ * Uq M x) (ENNReal.ofReal p) μ01).toReal =
      |ℓ| * (eLpNorm (Uq M) (ENNReal.ofReal p) μ01).toReal := by
    have e : (fun x => ℓ * Uq M x) = ℓ • Uq M := rfl
    rw [e, eLpNorm_const_smul, ENNReal.toReal_mul]
    simp
  have e2 : (fun x => ℓ * Uq M x) - (fun x => T.q x - Tt.q x) =
      -(fun x => (T.q x - Tt.q x) - ℓ * Uq M x) := by funext x; simp
  rw [e2, eLpNorm_neg, hsm] at htri
  have hlabs : |ℓ| = 2 / π * ‖Bao.ell T Tt (eps T Tt)‖ := by
    rw [hℓ, abs_mul, abs_of_nonneg hπ, ell_re_abs T Tt hZ hZt ha1 hd hdt]
  set Un := (eLpNorm (Uq M) (ENNReal.ofReal p) μ01).toReal
  have hCl0 : 0 ≤ Cl := Cell3_nn (m := m) ⟨hZ, hq, hK⟩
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
        2 / π * (δ * LM + Cl * δ) * CU n0 (Mq + K0) (Mq + K0) m * (dB + ε) := by
    have := mul_le_mul_of_nonneg_right hℓb (mul_nonneg hCU0 (add_nonneg hdB0 hε0))
    linarith [this, show |ℓ| * CU n0 (Mq + K0) (Mq + K0) m * (dB + ε) =
      |ℓ| * (CU n0 (Mq + K0) (Mq + K0) m * (dB + ε)) by ring,
      show 2 / π * (δ * LM + Cl * δ) * CU n0 (Mq + K0) (Mq + K0) m * (dB + ε) =
      2 / π * (δ * LM + Cl * δ) * (CU n0 (Mq + K0) (Mq + K0) m * (dB + ε)) by ring]
  have hrest : (eLpNorm (fun x => (T.q x - Tt.q x) - ℓ * Uq M x) (ENNReal.ofReal p) μ01).toReal ≤
      Cscal n0 (Mq + K0) (Mq + K0) m 1 *
        (2 / π * (CdecX n0 (Mq + K0) (Mq + K0) m * p * δ) +
          2 / π * (δ * LM + Cl * δ) * CU n0 (Mq + K0) (Mq + K0) m * (dB + ε)) := by
    refine hsc.trans ?_
    calc Cscal n0 (Mq + K0) (Mq + K0) m dB *
          (2 / π * (CdecX n0 (Mq + K0) (Mq + K0) m * p * δ) +
            |ℓ| * CU n0 (Mq + K0) (Mq + K0) m * (dB + ε))
        ≤ Cscal n0 (Mq + K0) (Mq + K0) m 1 *
          (2 / π * (CdecX n0 (Mq + K0) (Mq + K0) m * p * δ) +
            |ℓ| * CU n0 (Mq + K0) (Mq + K0) m * (dB + ε)) :=
          mul_le_mul_of_nonneg_right hCs1 hB0
      _ ≤ _ := mul_le_mul_of_nonneg_left hBB (hCs0.trans hCs1)
  rw [hlabs] at htri
  linarith [htri, hrest]

end PaperVerify.IM1

#print axioms PaperVerify.IM1.pair_lower
