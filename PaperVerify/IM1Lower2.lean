import PaperVerify.IM1Lower1

/-!
# thm:small Step 3：`|ℓ|² ≤ C₁‖q_K − q̃_K‖₂² + C₂δ²`（精确介质层与类层）

与 `thm_Lp_ell_exact`、`upper_Lp_core` 平行。额外假设 `2c_H/μ ≤ K`，
保证截断解 `1 + q_K ≥ μ/2`。
-/

open Complex Real MeasureTheory Set Filter Topology intervalIntegral
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen PaperVerify.Chen.Obs

namespace PaperVerify.IM1

/-- 下界中 `‖q̂‖₂²` 的系数 -/
noncomputable def CLo1 (μ Q K : ℝ) (m : ℕ) : ℝ :=
  4 * ((π / 2 / (μ / 2)) ^ 2 + CK (c1C μ Q K m) (c5C μ Q K m) ^ 2)

/-- 下界中 `δ²` 的系数 -/
noncomputable def CLo2 (μ Q K : ℝ) (m : ℕ) : ℝ :=
  2 * (Cdec (bC μ Q) (c1C μ Q K m) (c2C μ Q K m)
    (C3c (BC μ Q) (c3C μ Q K m) Q μ (1 + Q + cH μ Q K m) (cH μ Q K m) (cH' μ Q K m))
    (Crc (bC μ Q) (c3C μ Q K m) Q μ (1 + Q + cH μ Q K m)) (2 * Real.sqrt μ) * 2) ^ 2

theorem ell_lower_exact {a μ Q K δ : ℝ} {m : ℕ} {M Mt : Med} (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q)
    (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
    (hqt : ContDiff ℝ (m + 1) Mt.q) (hKt : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i Mt.q x| ≤ K)
    (hm : 4 ≤ m) (ha : a1 μ Q K m ≤ a) (hal : 2 * cH μ Q K m / μ ≤ a) (T Tt : TS a)
    (hd : ∀ k, T.d k = pz M.q k 0) (hdt : ∀ k, Tt.d k = pz Mt.q k 0)
    (hδ : ∀ k ∈ Icc (-a) a, ‖pz M.q k 0 - pz Mt.q k 0‖ ≤ δ) :
    ‖Bao.ell T Tt (eps T Tt)‖ ^ 2 ≤
      CLo1 μ Q K m * (∫ x in (0:ℝ)..1, (T.q x - Tt.q x) ^ 2) + CLo2 μ Q K m * δ ^ 2 := by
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
  have has : a ≤ s := (le_self_pow₀ ha1 (by norm_num : (2:ℕ) ≠ 0)).trans hs2
  have hΔ : ∀ (N : Med) (U : TS a), N.InZ μ Q → ContDiff ℝ (m + 1) N.q →
      (∀ i ≤ m + 1, ∀ x, |iteratedDeriv i N.q x| ≤ K) → (∀ k, U.d k = pz N.q k 0) →
      ∀ x ∈ Icc (0:ℝ) 1, |U.q x - N.q x| ≤ cH μ Q K m / s := fun N U hN hNq hNK hUd x hx =>
    (prop24 U hN hNq hNK hm ha0 (fun k _ => hUd k) hx).1
  have hΔ1 : ∀ (N : Med) (U : TS a), N.InZ μ Q → ContDiff ℝ (m + 1) N.q →
      (∀ i ≤ m + 1, ∀ x, |iteratedDeriv i N.q x| ≤ K) → (∀ k, U.d k = pz N.q k 0) →
      ∀ x ∈ Icc (0:ℝ) 1, |qdF U x - N.q1 x| ≤ cH' μ Q K m / s := fun N U hN hNq hNK hUd x hx =>
    prop24_deriv U hN hNq hNK hm ha0 (fun k _ => hUd k) hx
  have hcs : cH μ Q K m / s ≤ μ / 2 := by
    calc cH μ Q K m / s ≤ cH μ Q K m / a := div_le_div_of_nonneg_left hcH hapos has
      _ ≤ μ / 2 := by
        rw [div_le_iff₀ hapos]
        rw [div_le_iff₀ hμ] at hal
        linarith
  have hnl : ∀ (N : Med) (U : TS a), N.InZ μ Q → ContDiff ℝ (m + 1) N.q →
      (∀ i ≤ m + 1, ∀ x, |iteratedDeriv i N.q x| ≤ K) → (∀ k, U.d k = pz N.q k 0) →
      ∀ x ∈ Icc (0:ℝ) 1, μ / 2 ≤ 1 + U.q x := by
    intro N U hN hNq hNK hUd x hx
    have h1 := hΔ N U hN hNq hNK hUd x hx
    have h2 := hN.lb x
    linarith [(abs_le.1 h1).1]
  have hn2 : ∀ (N : Med), N.InZ μ Q → ∀ x ∈ Icc (0:ℝ) 1, 1 + N.q x ≤ 1 + Q + cH μ Q K m :=
    fun N hN x hx => by linarith [(abs_le.1 (hN.b0 x hx)).2]
  have hD0 : a ^ 2 * (cH μ Q K m / s) ≤ cH μ Q K m := by
    rw [mul_div_assoc', div_le_iff₀ hspos]; nlinarith
  have hD1 : a * (cH' μ Q K m / s) ≤ cH' μ Q K m := by
    rw [mul_div_assoc', div_le_iff₀ hspos]; nlinarith
  have heps : ∀ k ∈ Icc (-a) a, ‖eps T Tt k‖ ≤ δ := fun k hk => by
    simp only [eps, hd, hdt]; exact hδ k hk
  set H := decHyp_of hB hBt hb E Et hμ hc3 hQ (hn2 M hZ) (hn2 Mt hZt)
    (hΔ M T hZ hq hK hd) (hΔ Mt Tt hZt hqt hKt hdt)
    (hΔ1 M T hZ hq hK hd) (hΔ1 Mt Tt hZt hqt hKt hdt) hD0 hD1
  obtain ⟨ha', hσ, hσd, hlow⟩ := side_of E Et hμ
  have key := ell_lower hB hBt hS hSt hC hCt hm ha1 hc5 hb hc2 (by positivity : 0 < μ / 2)
    (hnl M T hZ hq hK hd) (hnl Mt Tt hZt hqt hKt hdt) H ha' hσ hσd
    (by have := Real.sqrt_pos.2 hμ; linarith) hlow (hy_gen (cont_eps T Tt) ha1 le_rfl _ _) heps
  unfold CLo1 CLo2
  calc _ ≤ _ := key
    _ = _ := by ring

/-- 类层：`|ℓ|² ≤ C₁ ∫ (q_K − q̃_K)² + C₂ δ²` -/
theorem ell_lower_class {n0 Mq K0 a δ : ℝ} {m : ℕ} {q0 q qt : ℝ → ℝ}
    (h : InQ n0 Mq (m + 1) q0 q) (ht : InQ n0 Mq (m + 1) q0 qt) (hn0 : 0 < n0) (hm : 4 ≤ m)
    (hq0 : ContDiff ℝ ((m + 1 : ℕ)) q0) (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0)
    (ha : Obs.a1 n0 (Mq + K0) (Mq + K0) m ≤ a)
    (hal : 2 * cH n0 (Mq + K0) (Mq + K0) m / n0 ≤ a)
    (T Tt : TS a) (hd : ∀ k, T.d k = dq q k) (hdt : ∀ k, Tt.d k = dq qt k)
    (hδ : ∀ k ∈ Icc (-a) a, ‖dq q k - dq qt k‖ ≤ δ) :
    ‖Bao.ell T Tt (eps T Tt)‖ ^ 2 ≤
      CLo1 n0 (Mq + K0) (Mq + K0) m * (∫ x in (0:ℝ)..1, (T.q x - Tt.q x) ^ 2) +
        CLo2 n0 (Mq + K0) (Mq + K0) m * δ ^ 2 := by
  have hs : 3 ≤ m + 1 := by omega
  have hZ := toMed_InZ h hn0 hs hq0 hK0
  have hZt := toMed_InZ ht hn0 hs hq0 hK0
  exact ell_lower_exact (M := toMed h hn0 hs) (Mt := toMed ht hn0 hs) hZ hZt
    (by exact_mod_cast h.1) (h.deriv_bound hq0 hK0) (by exact_mod_cast ht.1) (ht.deriv_bound hq0 hK0)
    hm ha hal T Tt (fun k => hd k) (fun k => hdt k) hδ

end PaperVerify.IM1

#print axioms PaperVerify.IM1.ell_lower_class
