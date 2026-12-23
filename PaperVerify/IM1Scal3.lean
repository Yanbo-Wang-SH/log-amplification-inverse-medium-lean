import PaperVerify.IM1Scal2

/-!
# lem:scalar（eq:scalarresponse）

以精确数据为数据的截断解 `T, T̃`（`q_K, q̃_K`），`q̂ = q_K − q̃_K`，
`ℓ = (2/π)Re ℓ_Bao(ε)`（旧库的 `Bao.ell` 不含因子 `2/π`）：
`‖q̂ − ℓU_q‖_p ≤ C_scal((2/π)C_dec pδ + |ℓ|C_U(d_B + 2r/μ²))`，
`d_B = (lem:kernels(iii) 的界) + (4/π)C_H ρ^{(m−3)/(m+1)}`，`r = c_H/a^{m−1} + ρ`，
`ρ ≥ ‖q − q̃‖_∞`。代入 `ρ ≤ CK^{2−s}` 即得 `C(pδ + K^{−κ}|ℓ|)`（在 thm:lead 中完成）。
-/

open Complex Real MeasureTheory Set Filter Topology intervalIntegral
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen PaperVerify.Chen.Obs
open scoped ENNReal

namespace PaperVerify.IM1

/-- `|a − b| ≤ r ≤ μ/2`，`b ≥ μ` ⇒ `|1/a − 1/b| ≤ 2r/μ²` -/
lemma inv_close {a b r μ : ℝ} (hμ : 0 < μ) (hb : μ ≤ b) (hab : |a - b| ≤ r) (hr : r ≤ μ / 2) :
    0 < a ∧ |1 / a - b⁻¹| ≤ 2 * r / μ ^ 2 := by
  have h1 := (abs_le.1 hab).1
  have ha : μ / 2 ≤ a := by linarith
  have hapos : 0 < a := by linarith
  have hbpos : 0 < b := by linarith
  refine ⟨hapos, ?_⟩
  rw [one_div, inv_sub_inv hapos.ne' hbpos.ne', abs_div, abs_mul, abs_of_pos hapos,
    abs_of_pos hbpos, abs_sub_comm]
  have hr0 : 0 ≤ r := (abs_nonneg _).trans hab
  rw [div_le_div_iff₀ (mul_pos hapos hbpos) (pow_pos hμ 2)]
  have hprod : μ / 2 * μ ≤ a * b := mul_le_mul ha hb hμ.le hapos.le
  nlinarith [abs_nonneg (a - b)]

/-- `‖E_R − ℓ‖_p ≤ (2/π)(∫‖E − ℓ_Bao‖^p)^{1/p}` -/
lemma ER_Lp {a : ℝ} (T Tt : TS a) {p : ℝ} (hp : 1 ≤ p) :
    (eLpNorm (fun x => 2 / π * (Edata T Tt x).re - 2 / π * (Bao.ell T Tt (eps T Tt)).re)
      (ENNReal.ofReal p) μ01).toReal ≤
      2 / π * (∫ x in (0:ℝ)..1, ‖Edata T Tt x - Bao.ell T Tt (eps T Tt)‖ ^ p) ^ (1 / p) := by
  have hEc : Continuous (Edata T Tt) := cont_EdE T Tt (cont_eps T Tt)
  set h : ℝ → ℝ := fun x => ‖Edata T Tt x - Bao.ell T Tt (eps T Tt)‖ with hh
  have hhc : Continuous h := (hEc.sub continuous_const).norm
  have hfc : Continuous fun x => 2 / π * (Edata T Tt x).re - 2 / π * (Bao.ell T Tt (eps T Tt)).re :=
    (continuous_const.mul (Complex.continuous_re.comp hEc)).sub continuous_const
  have hπ : (0:ℝ) ≤ 2 / π := (div_pos two_pos Real.pi_pos).le
  have hpw := eLpNorm_le_pw (f := fun x => 2 / π * (Edata T Tt x).re -
      2 / π * (Bao.ell T Tt (eps T Tt)).re) (h1 := h) (h2 := fun _ => (0:ℝ)) hfc hhc
    continuous_const hπ le_rfl le_rfl (fun x _ => by
      simp only [hh, abs_norm, abs_zero, mul_zero, add_zero]
      rw [← mul_sub, abs_mul, abs_of_nonneg hπ, ← Complex.sub_re]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hπ)
    (p := ENNReal.ofReal p) (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp)
  simp only [zero_mul, add_zero] at hpw
  refine hpw.trans (le_of_eq ?_)
  rw [eLpNorm_toReal_eq hhc hp]
  simp only [hh, abs_norm]

/-- 截断核与 `B_q` 之差 -/
noncomputable def dBnd (μ Q K a ρ : ℝ) (m : ℕ) : ℝ :=
  2 / π * (4 * Cside μ Q * etaT μ Q K a m * a ^ 2 +
    2 * (CKf μ Q K m * (a ^ ((3:ℝ) - m) / ((m:ℝ) - 3)))) +
  4 / π * CHol μ Q K m * ρ ^ (((m:ℝ) - 3) / ((m:ℝ) + 1))

/-- **lem:scalar** -/
theorem lem_scalar {a μ Q K δ p ρ : ℝ} {m : ℕ} {M Mt : Med}
    (hM : Good μ Q K m M) (hMt : Good μ Q K m Mt) (hm : 4 ≤ m) (ha : a1 μ Q K m ≤ a)
    (T Tt : TS a) (hd : ∀ k, T.d k = pz M.q k 0) (hdt : ∀ k, Tt.d k = pz Mt.q k 0)
    (hp : 2 ≤ p) (hδ : ∀ k ∈ Icc (-a) a, ‖pz M.q k 0 - pz Mt.q k 0‖ ≤ δ)
    (hρ : ∀ x ∈ Icc (0:ℝ) 1, |Mt.q x - M.q x| ≤ ρ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hηa : a * etaT μ Q K a m ≤ 1)
    (hr : cH μ Q K m / a ^ (m - 1) + ρ ≤ μ / 2)
    (hεs : 2 * (cH μ Q K m / a ^ (m - 1) + ρ) / μ ^ 2 ≤ (1 + Q)⁻¹ / 2) :
    (eLpNorm (fun x => (T.q x - Tt.q x) - 2 / π * (Bao.ell T Tt (eps T Tt)).re * Uq M x)
      (ENNReal.ofReal p) μ01).toReal ≤
      Cscal μ Q K m (dBnd μ Q K a ρ m) *
        (2 / π * (CdecX μ Q K m * p * δ) +
          |2 / π * (Bao.ell T Tt (eps T Tt)).re| * CU μ Q K m *
            (dBnd μ Q K a ρ m + 2 * (cH μ Q K m / a ^ (m - 1) + ρ) / μ ^ 2)) := by
  obtain ⟨hZ, hq, hK⟩ := hM
  obtain ⟨hZt, hqt, hKt⟩ := hMt
  have ha0 : a0 μ Q K m ≤ a := (le_max_left _ _).trans ha
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha0
  have hμ := hZ.hμ
  set ℓ := 2 / π * (Bao.ell T Tt (eps T Tt)).re with hℓ
  set r := cH μ Q K m / a ^ (m - 1) + ρ with hrdef
  have hp1 : (1:ℝ) ≤ p := by linarith
  -- q_K, q̃_K 与 q 的距离
  have hT : ∀ x ∈ Icc (0:ℝ) 1, |T.q x - M.q x| ≤ r := fun x hx => by
    have := (prop24 T hZ hq hK hm ha0 (fun k _ => hd k) hx).1
    linarith
  have hTt : ∀ x ∈ Icc (0:ℝ) 1, |Tt.q x - M.q x| ≤ r := fun x hx => by
    have h1 := (prop24 Tt hZt hqt hKt hm ha0 (fun k _ => hdt k) hx).1
    have h2 := hρ x hx
    have := abs_sub_le (Tt.q x) (Mt.q x) (M.q x)
    linarith
  have hε : ∀ (N : TS a), (∀ x ∈ Icc (0:ℝ) 1, |N.q x - M.q x| ≤ r) →
      ∀ x ∈ Icc (0:ℝ) 1, 0 < 1 + N.q x ∧ |1 / (1 + N.q x) - (1 + M.q x)⁻¹| ≤ 2 * r / μ ^ 2 :=
    fun N hN x hx => inv_close hμ (hZ.lb x)
      (by rw [show 1 + N.q x - (1 + M.q x) = N.q x - M.q x by ring]; exact hN x hx) hr
  -- 核的差
  have hdB : ∀ x ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) x,
      |BKR T Tt x t - Bex M M x t| ≤ dBnd μ Q K a ρ m := by
    intro x hx t ht
    have k3 := kernels_iii T Tt hZ hZt hq hK hqt hKt hm ha0 (fun k _ => hd k) (fun k _ => hdt k)
      ha1 hηa ht.1 ht.2 hx.2
    have k3' : |BKR T Tt x t - Bex M Mt x t| ≤ 2 / π * (4 * Cside μ Q * etaT μ Q K a m * a ^ 2 +
        2 * (CKf μ Q K m * (a ^ ((3:ℝ) - m) / ((m:ℝ) - 3)))) := by
      refine le_trans (le_of_eq ?_) ((Complex.abs_re_le_norm _).trans k3)
      simp only [BKR, Complex.sub_re, Complex.ofReal_re]
    have k2 := kernels_ii ⟨hZ, hq, hK⟩ ⟨hZ, hq, hK⟩ ⟨hZ, hq, hK⟩ ⟨hZt, hqt, hKt⟩ hm
      (ρ1 := 0) (ρ2 := ρ) (fun y _ => by simp) hρ (by linarith) (by linarith) hx
      ⟨ht.1, ht.2.trans hx.2⟩
    rw [zero_add] at k2
    have := abs_sub_le (BKR T Tt x t) (Bex M Mt x t) (Bex M M x t)
    unfold dBnd
    linarith
  -- 应用核心引理
  have hEc : Continuous (Edata T Tt) := cont_EdE T Tt (cont_eps T Tt)
  have hcore := scalar_core (M := M) ⟨hZ, hq, hK⟩ hm (qK := T.q) (qtK := Tt.q)
    (ER := fun x => 2 / π * (Edata T Tt x).re) (BR := BKR T Tt) T.cq Tt.cq
    (continuous_const.mul (Complex.continuous_re.comp hEc)) (cont_BKR T Tt)
    (fun x hx => (hε T hT x hx).1) (fun x hx => (hε Tt hTt x hx).1)
    (fun x hx => rep_real T Tt hx) hdB (fun x hx => (hε T hT x hx).2)
    (fun x hx => (hε Tt hTt x hx).2) hεs ℓ
    (p := ENNReal.ofReal p) (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1)
  refine hcore.trans ?_
  have h00 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hdB0 : 0 ≤ dBnd μ Q K a ρ m := (abs_nonneg _).trans (hdB 0 h00 0 ⟨le_rfl, le_rfl⟩)
  have hQ1 : (0:ℝ) < (1 + Q)⁻¹ := inv_pos.2 (by linarith [hZ.hQ])
  have hCs : 0 ≤ Cscal μ Q K m (dBnd μ Q K a ρ m) := by
    unfold Cscal
    have hx : 0 ≤ 2 * (4 / π * CKim μ Q K m + dBnd μ Q K a ρ m) / (1 + Q)⁻¹ :=
      div_nonneg (mul_nonneg zero_le_two (add_nonneg (Bs_nn hZ hq hK hm) hdB0)) hQ1.le
    exact mul_nonneg (div_nonneg zero_le_two hQ1.le)
      (add_nonneg zero_le_one (mul_nonneg hx (Real.exp_pos _).le))
  have hπ : (0:ℝ) ≤ 2 / π := (div_pos two_pos Real.pi_pos).le
  have hA : (eLpNorm (fun x => 2 / π * (Edata T Tt x).re - ℓ) (ENNReal.ofReal p) μ01).toReal ≤
      2 / π * (CdecX μ Q K m * p * δ) :=
    (ER_Lp T Tt hp1).trans (mul_le_mul_of_nonneg_left
      (decomp_exact hZ hZt hq hK hqt hKt hm ha T Tt hd hdt hp hδ) hπ)
  exact mul_le_mul_of_nonneg_left (add_le_add hA le_rfl) hCs

end PaperVerify.IM1

#print axioms PaperVerify.IM1.lem_scalar
