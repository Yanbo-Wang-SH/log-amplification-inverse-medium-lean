import PaperVerify.ChenObs13
import PaperVerify.BaoHY3

/-!
# Theorem 3.12 (the `L^p` estimate) without hypotheses on the truncated solutions

All the hypotheses of `thm_Lp_chen_uc` except the size `δ` of the data error are
discharged by Chen's results (Propositions 2.1, 2.4 and Lemma 3.9).
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory
open PaperVerify.RLM PaperVerify.Bao
open scoped ComplexConjugate Real

namespace PaperVerify.Chen

namespace Obs

/-- decay of the exact data: `|p₊(0,k) - 1| ≤ C |k|^{-m}` -/
theorem data_decay {M : Med} {μ Q K : ℝ} {m : ℕ} (hZ : M.InZ μ Q) (hq : ContDiff ℝ (m + 1) M.q)
    (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K) (hm : 1 ≤ m) {k : ℝ} (hk : 1 ≤ |k|) :
    ‖pz M.q k 0 - 1‖ ≤ Decay.Cr0 μ K m * (1 + Med.Ebar μ Q) / |k| ^ m := by
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hr := Decay.r0_decay hZ hq hK hm hk
  have hb := pz_bound_real hZ k h01
  have hnu : (nu M.q 0 : ℂ) = 1 := by simp [nu, M.h0 0 (by simp)]
  have hE := Ebar_pos (M := M) hZ
  have hre : 0 < (1 + pz M.q k 0).re := by
    rw [add_re, one_re]; have := div_pos hZ.hμ hE; linarith [hb.2]
  have hne : (1 : ℂ) + pz M.q k 0 ≠ 0 := fun h => by rw [h, zero_re] at hre; exact lt_irrefl _ hre
  have e : pz M.q k 0 - 1 = -(UHP.rf M (k : ℂ) 0 * (1 + pz M.q k 0)) := by
    simp only [UHP.rf, hnu]; field_simp; ring
  rw [e, norm_neg, norm_mul]
  have h1 : ‖(1 : ℂ) + pz M.q k 0‖ ≤ 1 + Med.Ebar μ Q := (norm_add_le _ _).trans (by simp [hb.1])
  calc ‖UHP.rf M (k : ℂ) 0‖ * ‖1 + pz M.q k 0‖ ≤ Decay.Cr0 μ K m / |k| ^ m * (1 + Med.Ebar μ Q) :=
        mul_le_mul hr h1 (norm_nonneg _) ((norm_nonneg _).trans hr)
    _ = _ := by ring

/-- **Theorem 3.12** with all of Chen's hypotheses proved -/
theorem thm_Lp_exact {a μ Q K δ p : ℝ} {m : ℕ} {M Mt : Med} (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q)
    (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
    (hqt : ContDiff ℝ (m + 1) Mt.q) (hKt : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i Mt.q x| ≤ K)
    (hm : 4 ≤ m) (ha : a1 μ Q K m ≤ a) (T Tt : TS a)
    (hd : ∀ k, T.d k = pz M.q k 0) (hdt : ∀ k, Tt.d k = pz Mt.q k 0) (hp : 2 ≤ p)
    (hδ : ∀ k ∈ Icc (-a) a, ‖pz M.q k 0 - pz Mt.q k 0‖ ≤ δ) :
    (∫ x in (0:ℝ)..1, |T.q x - Tt.q x| ^ p) ^ (1 / p) ≤
      CLp (bC μ Q) (c1C μ Q K m) (c2C μ Q K m)
        (C3c (BC μ Q) (c3C μ Q K m) Q μ (1 + Q + cH μ Q K m) (cH μ Q K m) (cH' μ Q K m))
        (c5C μ Q K m) (1 + Q + cH μ Q K m) (Crc (bC μ Q) (c3C μ Q K m) Q μ (1 + Q + cH μ Q K m))
        (2 * Real.sqrt μ) (Decay.Cr0 μ K m * (1 + Med.Ebar μ Q)) * (p * δ + 1 / a ^ m) := by
  have ha0 : a0 μ Q K m ≤ a := (le_max_left _ _).trans ha
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha0
  have hapos : 0 < a := by linarith
  obtain ⟨hB, hS, hC, E⟩ := chen_pkg T hZ hq hK hm ha hd
  obtain ⟨hBt, hSt, hCt, Et⟩ := chen_pkg Tt hZt hqt hKt hm ha hdt
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hk00 : (0:ℝ) ∈ Icc (-a) a := ⟨by linarith, by linarith⟩
  have hc2 : 0 ≤ c2C μ Q K m := (norm_nonneg _).trans (hB.der_p 0 h01 0 hk00)
  have hc5 : 0 ≤ c5C μ Q K m := (Cdec_nonneg hZ hq hK).trans (le_max_left _ _)
  have hE := Ebar_pos (M := M) hZ
  have hμ := hZ.hμ
  have hQ := hZ.hQ
  have hb : 0 < bC μ Q := by unfold bC; positivity
  have hcL := cL_nonneg hZ hq hK
  have hcH : 0 ≤ cH μ Q K m := by unfold cH; positivity
  have hcH' : 0 ≤ cH' μ Q K m := by
    have := cA_pos hZ hq hK; have := cTr_nonneg hZ hq hK
    have : 0 ≤ Q / μ := div_nonneg hQ hμ.le
    unfold cH'; positivity
  have hc3 : 0 ≤ c3C μ Q K m := by
    have : 0 ≤ c3C μ Q K m := (norm_nonneg _).trans
      (by have := E.exp 0 h01 1 (by simp) (by simpa using ha1); simpa using this)
    exact this
  set s := a ^ (m - 1) with hs_def
  have hs1 : 1 ≤ s := one_le_pow₀ ha1
  have hs2 : a ^ 2 ≤ s := pow_le_pow_right₀ ha1 (by omega)
  have hspos : 0 < s := by linarith
  -- bounds on `q_a - q` and `q_a' - q'`
  have hΔ : ∀ (N : Med) (U : TS a), N.InZ μ Q → ContDiff ℝ (m + 1) N.q →
      (∀ i ≤ m + 1, ∀ x, |iteratedDeriv i N.q x| ≤ K) → (∀ k, U.d k = pz N.q k 0) →
      ∀ x ∈ Icc (0:ℝ) 1, |U.q x - N.q x| ≤ cH μ Q K m / s := fun N U hN hNq hNK hUd x hx =>
    (prop24 U hN hNq hNK hm ha0 (fun k _ => hUd k) hx).1
  have hΔ1 : ∀ (N : Med) (U : TS a), N.InZ μ Q → ContDiff ℝ (m + 1) N.q →
      (∀ i ≤ m + 1, ∀ x, |iteratedDeriv i N.q x| ≤ K) → (∀ k, U.d k = pz N.q k 0) →
      ∀ x ∈ Icc (0:ℝ) 1, |qdF U x - N.q1 x| ≤ cH' μ Q K m / s := fun N U hN hNq hNK hUd x hx =>
    prop24_deriv U hN hNq hNK hm ha0 (fun k _ => hUd k) hx
  have hn : ∀ (N : Med) (U : TS a), N.InZ μ Q → ContDiff ℝ (m + 1) N.q →
      (∀ i ≤ m + 1, ∀ x, |iteratedDeriv i N.q x| ≤ K) → (∀ k, U.d k = pz N.q k 0) →
      ∀ x ∈ Icc (0:ℝ) 1, 1 + U.q x ≤ 1 + Q + cH μ Q K m := by
    intro N U hN hNq hNK hUd x hx
    have h1 := hΔ N U hN hNq hNK hUd x hx
    have h2 := hN.b0 x hx
    have h3 : cH μ Q K m / s ≤ cH μ Q K m := div_le_self hcH hs1
    linarith [(abs_le.1 h1).2, (abs_le.1 h2).2]
  have hn2 : ∀ (N : Med), N.InZ μ Q → ∀ x ∈ Icc (0:ℝ) 1, 1 + N.q x ≤ 1 + Q + cH μ Q K m :=
    fun N hN x hx => by linarith [(abs_le.1 (hN.b0 x hx)).2]
  have hD0 : a ^ 2 * (cH μ Q K m / s) ≤ cH μ Q K m := by
    rw [mul_div_assoc', div_le_iff₀ hspos]; nlinarith
  have hD1 : a * (cH' μ Q K m / s) ≤ cH' μ Q K m := by
    rw [mul_div_assoc', div_le_iff₀ hspos]
    have : a ≤ s := (le_self_pow₀ ha1 (by norm_num : (2:ℕ) ≠ 0)).trans hs2
    nlinarith
  -- the data
  obtain ⟨B1, b1, hb1, h1⟩ := data_bounds hZ
  obtain ⟨B2, b2, hb2, h2⟩ := data_bounds hZt
  have hre : ∀ (N : Med), N.InZ μ Q → ∀ k : ℝ, bC μ Q ≤ (pz N.q k 0).re := by
    intro N hN k
    have := (pz_bound_real hN k h01).2
    have e : μ / Med.Ebar μ Q = 2 * bC μ Q := by unfold bC; field_simp
    linarith
  have hdec : ∀ (N : Med), N.InZ μ Q → ContDiff ℝ (m + 1) N.q →
      (∀ i ≤ m + 1, ∀ x, |iteratedDeriv i N.q x| ≤ K) → ∀ k : ℝ, a < |k| →
      ‖pz N.q k 0 - 1‖ ≤ Decay.Cr0 μ K m * (1 + Med.Ebar μ Q) / |k| ^ m :=
    fun N hN hNq hNK k hk => data_decay hN hNq hNK (by omega) (by linarith)
  have hcd0 : 0 ≤ Decay.Cr0 μ K m * (1 + Med.Ebar μ Q) := by
    have h := data_decay hZ hq hK (by omega) (k := 1) (by simp)
    simp only [abs_one, one_pow, div_one] at h
    exact (norm_nonneg _).trans h
  have heps : ∀ k ∈ Icc (-a) a, ‖eps T Tt k‖ ≤ δ := fun k hk => by
    simp only [eps, hd, hdt]; exact hδ k hk
  exact thm_Lp_chen_uc hB hBt hS hSt hC hCt hm ha1 hc5 hb hc2 (hn M T hZ hq hK hd)
    (hn Mt Tt hZt hqt hKt hdt) E Et hμ hc3 hQ (hn2 M hZ) (hn2 Mt hZt)
    (hΔ M T hZ hq hK hd) (hΔ Mt Tt hZt hqt hKt hdt)
    (hΔ1 M T hZ hq hK hd) (hΔ1 Mt Tt hZt hqt hKt hdt) hD0 hD1 hp heps
    (d := fun z => pz M.q z 0) (dt := fun z => pz Mt.q z 0) (Bq := max B1 B2) (bq := min b1 b2)
    (lt_min hb1 hb2) (fun k => hd k) (fun k => hdt k)
    (data_differentiableOn hZ) (data_differentiableOn hZt) (data_continuousOn hZ) (data_continuousOn hZt)
    (fun z hz => ((h1 z hz).1).trans (le_max_left _ _))
    (fun z hz => ((h2 z hz).1).trans (le_max_right _ _))
    (fun z hz => (min_le_left _ _).trans (h1 z hz).2)
    (fun z hz => (min_le_right _ _).trans (h2 z hz).2)
    (hre M hZ) (hre Mt hZt) hcd0 (hdec M hZ hq hK) (hdec Mt hZt hqt hKt)

end Obs

end PaperVerify.Chen
