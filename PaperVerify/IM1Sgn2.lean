import PaperVerify.IM1Sgn1
import PaperVerify.IM1Obs
import PaperVerify.IM1Small
import PaperVerify.IM1Fill1

/-!
# IM1：prop:lower 中带 `sgn k` 的 `ε★`（二）：论文原式的陈述

论文 prop:lower：`ε★(k) = iδ sgn(k) P(0,k)/|P(0,k)| = iδ sgn(k) d_q(k)/|d_q(k)|`，
`|ε★| = δ`（`k ≠ 0`），`ε★(-k) = conj ε★(k)`，且 `‖𝓛_K ε★‖_{L²(0,1)} ≥ c δ log K - C δ`。

* `Chen.Obs.thm_lower_sgn_exact`：对 `ε★ = Bao.estarS` 的线性化系统 (eq:lin) 的任一解
  （`Bao.LinSolM`，数据有界可测）成立下界，常数为 `cL` 与 `CLc + 2Λ`；
* `Chen.Ex.lower_sgn_uncond`：截断解存在时的同一结论；
* `IM1.estarQ`：用数据写出的 `ε★`，`IM1.prop_lower_sgn`：prop:lower 的完整陈述
  （`ε★` 的三条性质、`𝓛_K ε★` 存在且唯一、下界）。
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory
open PaperVerify.RLM PaperVerify.Bao
open scoped ComplexConjugate Real

namespace PaperVerify.Chen

namespace Obs

/-- `Bao.thm_lower` 的提供者：截断解所满足的稳定性假设 -/
theorem stab_pkg {a μ Q K : ℝ} {m : ℕ} {M : Med} (hZ : M.InZ μ Q)
    (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
    (hm : 4 ≤ m) (ha : a2 μ Q K m ≤ a) (T : TS a) (hd : ∀ k, T.d k = pz M.q k 0) :
    ChenBd T (bC μ Q) (BC μ Q) (c1C μ Q K m) (c2C μ Q K m) ∧ Symm T ∧ Close T m (c5C μ Q K m) ∧
      1 ≤ a ∧ 0 ≤ c5C μ Q K m ∧ 0 < bC μ Q ∧ 0 ≤ c2C μ Q K m ∧
      ∀ x ∈ Icc (0:ℝ) 1, 1 + T.q x ≤ 1 + Q + cH μ Q K m := by
  have haA : a1 μ Q K m ≤ a := (le_max_left _ _).trans ha
  have ha0 : a0 μ Q K m ≤ a := (le_max_left _ _).trans haA
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha0
  obtain ⟨hB, hS, hC, -⟩ := chen_pkg T hZ hq hK hm haA hd
  have hμ := hZ.hμ
  have hQ := hZ.hQ
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hk00 : (0:ℝ) ∈ Icc (-a) a := ⟨by linarith, by linarith⟩
  have hc2 : 0 ≤ c2C μ Q K m := (norm_nonneg _).trans (hB.der_p 0 h01 0 hk00)
  have hc5 : 0 ≤ c5C μ Q K m := (Cdec_nonneg hZ hq hK).trans (le_max_left _ _)
  have hE := Ebar_pos (M := M) hZ
  have hb : 0 < bC μ Q := by unfold bC; positivity
  have hcL := cL_nonneg hZ hq hK
  have hcH : 0 ≤ cH μ Q K m := by unfold cH; positivity
  set s := a ^ (m - 1) with hs_def
  have hs1 : a ≤ s := by
    calc a = a ^ 1 := (pow_one a).symm
      _ ≤ s := pow_le_pow_right₀ ha1 (by omega)
  have hspos : 0 < s := by linarith
  have hΔ : ∀ x ∈ Icc (0:ℝ) 1, |T.q x - M.q x| ≤ cH μ Q K m / s := fun x hx =>
    (prop24 T hZ hq hK hm ha0 (fun k _ => hd k) hx).1
  have hn : ∀ x ∈ Icc (0:ℝ) 1, 1 + T.q x ≤ 1 + Q + cH μ Q K m := by
    intro x hx
    have h3 : cH μ Q K m / s ≤ cH μ Q K m := div_le_self hcH (by linarith)
    linarith [(abs_le.1 (hΔ x hx)).2, (abs_le.1 (hZ.b0 x hx)).2]
  exact ⟨hB, hS, hC, ha1, hc5, hb, hc2, hn⟩

/-- **prop:lower with the paper's `ε★` (with `sgn k`)**: every solution of the linearized
truncated system with data `ε★` satisfies `‖q̇‖_{L²} ≥ c δ log a - C δ` -/
theorem thm_lower_sgn_exact {a μ Q K δ : ℝ} {m : ℕ} {M : Med} (hZ : M.InZ μ Q)
    (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
    (hm : 4 ≤ m) (ha : a2 μ Q K m ≤ a) (T : TS a) (hd : ∀ k, T.d k = pz M.q k 0) (hδ : 0 ≤ δ)
    (L : LinSolM T (estarS T δ)) :
    Bao.cL (bC μ Q) (BC μ Q) (c1C μ Q K m) (c2C μ Q K m) (c5C μ Q K m) (1 + Q + cH μ Q K m) (μ / 2) *
        δ * Real.log a -
      (CLc (bC μ Q) (BC μ Q) (c1C μ Q K m) (c2C μ Q K m)
        (C3c (BC μ Q) (c3C μ Q K m) Q (μ / 2) (1 + Q + cH μ Q K m) (cH μ Q K m) (cH' μ Q K m))
        (c5C μ Q K m) (1 + Q + cH μ Q K m) (μ / 2)
        (Crc (bC μ Q) (c3C μ Q K m) Q (μ / 2) (1 + Q + cH μ Q K m)) (2 * Real.sqrt (μ / 2)) +
        2 * Lam (bC μ Q) (c1C μ Q K m) (c2C μ Q K m) (c5C μ Q K m) (1 + Q + cH μ Q K m)) * δ ≤
      Real.sqrt (∫ x in (0:ℝ)..1, L.qd x ^ 2) := by
  obtain ⟨hB, hS, hC, ha1, hc5, hb, hc2, hn⟩ := stab_pkg hZ hq hK hm ha T hd
  obtain ⟨L1⟩ := linSol_exists T hS (cont_estar T hb) (estar_symm T hS)
  have h1 := thm_lower_exact hZ hq hK hm ha T hd hδ L1
  have h2 := lower_transfer hB hS hC hm ha1 hc5 hb hc2 hn hδ L L1
  linarith

/-- `𝓛_K ε★` exists and is unique -/
theorem lin_sgn_exists_unique {a μ Q K δ : ℝ} {m : ℕ} {M : Med} (hZ : M.InZ μ Q)
    (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
    (hm : 4 ≤ m) (ha : a2 μ Q K m ≤ a) (T : TS a) (hd : ∀ k, T.d k = pz M.q k 0) :
    Nonempty (LinSolM T (estarS T δ)) ∧
      ∀ L L' : LinSolM T (estarS T δ), ∀ x ∈ Icc (0:ℝ) 1, L.qd x = L'.qd x := by
  obtain ⟨hB, hS, hC, ha1, hc5, hb, hc2, hn⟩ := stab_pkg hZ hq hK hm ha T hd
  exact ⟨linSolM_exists T hS (dataOK_estarS T) (estarS_symm T hS),
    qd_unique hB hS hC hm ha1 hc5 hb hc2 hn (dataOK_estarS T) (estarS_symm T hS)⟩

end Obs

namespace Ex

/-- the same with the truncated solution constructed (`m ≥ 4`) -/
theorem lower_sgn_uncond {a μ Q K δ : ℝ} {m : ℕ} {M : Med} (hZ : M.InZ μ Q)
    (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
    (hm : 4 ≤ m) (ha : max (Obs.a2 μ Q K m) (a6 μ Q K m) ≤ a) (hδ : 0 ≤ δ) :
    ∃ T : TS a, (∀ k, T.d k = pz M.q k 0) ∧ Nonempty (LinSolM T (estarS T δ)) ∧
      (∀ L L' : LinSolM T (estarS T δ), ∀ x ∈ Icc (0:ℝ) 1, L.qd x = L'.qd x) ∧
      ∀ L : LinSolM T (estarS T δ),
      Bao.cL (Obs.bC μ Q) (Obs.BC μ Q) (Obs.c1C μ Q K m) (Obs.c2C μ Q K m) (Obs.c5C μ Q K m)
          (1 + Q + Obs.cH μ Q K m) (μ / 2) * δ * Real.log a -
        (CLc (Obs.bC μ Q) (Obs.BC μ Q) (Obs.c1C μ Q K m) (Obs.c2C μ Q K m)
          (C3c (Obs.BC μ Q) (Obs.c3C μ Q K m) Q (μ / 2) (1 + Q + Obs.cH μ Q K m) (Obs.cH μ Q K m)
            (Obs.cH' μ Q K m))
          (Obs.c5C μ Q K m) (1 + Q + Obs.cH μ Q K m) (μ / 2)
          (Crc (Obs.bC μ Q) (Obs.c3C μ Q K m) Q (μ / 2) (1 + Q + Obs.cH μ Q K m))
          (2 * Real.sqrt (μ / 2)) +
          2 * Lam (Obs.bC μ Q) (Obs.c1C μ Q K m) (Obs.c2C μ Q K m) (Obs.c5C μ Q K m)
            (1 + Q + Obs.cH μ Q K m)) * δ ≤
        Real.sqrt (∫ x in (0:ℝ)..1, L.qd x ^ 2) := by
  obtain ⟨T, hT⟩ := ts_exists4 hZ hq hK hm ((le_max_right _ _).trans ha)
  have ha2 : Obs.a2 μ Q K m ≤ a := (le_max_left _ _).trans ha
  obtain ⟨hex, huniq⟩ := Obs.lin_sgn_exists_unique (δ := δ) hZ hq hK hm ha2 T hT
  exact ⟨T, hT, hex, huniq, fun L => Obs.thm_lower_sgn_exact hZ hq hK hm ha2 T hT hδ L⟩

end Ex

end PaperVerify.Chen

namespace PaperVerify.IM1

open PaperVerify.Chen PaperVerify.Chen.Obs

variable {n0 Mq K0 : ℝ} {q0 q : ℝ → ℝ} {m : ℕ} {a : ℝ}

/-- **prop:lower 中的扰动（论文原式）** `ε★(k) = iδ sgn(k) d_q(k)/|d_q(k)|` -/
noncomputable def estarQ (q : ℝ → ℝ) (δ : ℝ) (k : ℝ) : ℂ :=
  I * δ * (Real.sign k : ℂ) * (dq q k / ((‖dq q k‖ : ℝ) : ℂ))

/-- prop:lower 的常数 `C`（`CLQ` 加上 `2Λ`） -/
noncomputable def CLQs (μ R : ℝ) (m : ℕ) : ℝ :=
  CLQ μ R m + 2 * Lam (bC μ R) (c1C μ R R m) (c2C μ R R m) (c5C μ R R m) (1 + R + cH μ R R m)

/-- `ε★` 只依赖数据：`P(0,k) = 2 p_{K,+}(0,k) = 2 d_q(k)` 给出 `Bao.estarS T δ = estarQ q δ` -/
lemma estarS_eq_estarQ {T : TS a} (hT : ∀ k, T.d k = dq q k) (δ : ℝ) :
    estarS T δ = estarQ q δ := by
  funext k
  have hP : PP T T 0 k = 2 * dq q k := by
    simp only [PP, T.init, hT]; ring
  unfold estarS estarQ
  rw [hP, norm_mul, Complex.norm_ofNat]
  by_cases h0 : dq q k = 0
  · simp [h0]
  · have h2 : ((2 * ‖dq q k‖ : ℝ) : ℂ) = 2 * ((‖dq q k‖ : ℝ) : ℂ) := by push_cast; ring
    rw [h2, mul_div_mul_left _ _ (two_ne_zero)]

/-- `c = cLQ > 0` -/
lemma cLQ_pos (h : InQ n0 Mq (m + 1) q0 q) (hn0 : 0 < n0) (hm : 4 ≤ m)
    (hq0 : ContDiff ℝ ((m + 1 : ℕ)) q0) (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0) :
    0 < cLQ n0 (Mq + K0) m := by
  have hs : 3 ≤ m + 1 := by omega
  set M := toMed h hn0 hs
  have hZ : M.InZ n0 (Mq + K0) := toMed_InZ h hn0 hs hq0 hK0
  have hq : ContDiff ℝ (m + 1) M.q := by exact_mod_cast h.1
  have hK := h.deriv_bound hq0 hK0
  set aR := max (Obs.a2 n0 (Mq + K0) (Mq + K0) m) (Ex.a6 n0 (Mq + K0) (Mq + K0) m)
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
  unfold cLQ Bao.cL x0L
  have : 0 < 1 / (1 + 2 * BC n0 (Mq + K0) * CK (c1C n0 (Mq + K0) (Mq + K0) m)
      (c5C n0 (Mq + K0) (Mq + K0) m) * Λ) := by positivity
  have := Real.sqrt_pos.2 this
  positivity

/-- **prop:lower（论文原式，`ε★` 带 `sgn k`）**：`|ε★| = δ`（`k ≠ 0`），`ε★(-k) = conj ε★(k)`；
截断解 `T`（`T.d = d_q`）存在，`ε★ = iδ sgn(k) P(0,k)/|P(0,k)|`，线性化重构 `𝓛_K ε★`
（以 `ε★` 为数据的 (eq:lin) 的解）存在且唯一，并且 `‖𝓛_K ε★‖_{L²(0,1)} ≥ c δ log K - C δ`，
`c = cLQ > 0` -/
theorem prop_lower_sgn {δ : ℝ} (h : InQ n0 Mq (m + 1) q0 q) (hn0 : 0 < n0) (hm : 4 ≤ m)
    (hq0 : ContDiff ℝ ((m + 1 : ℕ)) q0) (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0)
    (ha : max (Obs.a2 n0 (Mq + K0) (Mq + K0) m) (Ex.a6 n0 (Mq + K0) (Mq + K0) m) ≤ a) (hδ : 0 ≤ δ) :
    0 < cLQ n0 (Mq + K0) m ∧ (∀ k, k ≠ 0 → ‖estarQ q δ k‖ = δ) ∧ (∀ k, estarQ q δ (-k) = conj (estarQ q δ k)) ∧
    ∃ T : TS a, (∀ k, T.d k = dq q k) ∧
      (∀ k, estarQ q δ k = I * δ * (Real.sign k : ℂ) * (PP T T 0 k / ((‖PP T T 0 k‖ : ℝ) : ℂ))) ∧
      Nonempty (LinSolM T (estarQ q δ)) ∧
      (∀ L L' : LinSolM T (estarQ q δ), ∀ x ∈ Icc (0:ℝ) 1, L.qd x = L'.qd x) ∧
      ∀ L : LinSolM T (estarQ q δ),
        cLQ n0 (Mq + K0) m * δ * Real.log a - CLQs n0 (Mq + K0) m * δ ≤
          Real.sqrt (∫ x in (0:ℝ)..1, L.qd x ^ 2) := by
  have hs : 3 ≤ m + 1 := by omega
  have hZ := toMed_InZ h hn0 hs hq0 hK0
  -- `Re d_q > 0` on the real axis
  have hre : ∀ k : ℝ, 0 < (dq q k).re := fun k => by
    have := UHP.pz_re_pos hZ (k := (k : ℂ)) (by simp) (x := 0) ⟨le_rfl, zero_le_one⟩
    simpa [dq] using this
  have hne : ∀ k : ℝ, dq q k ≠ 0 := fun k h0 => by
    have := hre k; rw [h0, Complex.zero_re] at this; exact lt_irrefl _ this
  refine ⟨cLQ_pos h hn0 hm hq0 hK0, fun k hk => ?_, fun k => ?_, ?_⟩
  · unfold estarQ
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_rsign_of_ne hk, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.2 (hne k)), abs_of_nonneg hδ]
    ring
  · unfold estarQ
    rw [dq_neg h hn0 (by omega) hq0 hK0, Real.sign_neg, Complex.norm_conj]
    simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, ofReal_neg]
    ring
  · obtain ⟨T, hT, hex, huniq, hL⟩ := Ex.lower_sgn_uncond (M := toMed h hn0 hs) hZ
      (by exact_mod_cast h.1) (h.deriv_bound hq0 hK0) hm ha hδ
    have hTd : ∀ k, T.d k = dq q k := fun k => hT k
    have hE := estarS_eq_estarQ hTd δ
    rw [← hE]
    refine ⟨T, hTd, fun k => rfl, hex, huniq, fun L => ?_⟩
    have := hL L
    unfold cLQ CLQs CLQ
    linarith

end PaperVerify.IM1

#print axioms PaperVerify.Chen.Obs.thm_lower_sgn_exact
#print axioms PaperVerify.Chen.Ex.lower_sgn_uncond
#print axioms PaperVerify.IM1.cLQ_pos
#print axioms PaperVerify.IM1.prop_lower_sgn
