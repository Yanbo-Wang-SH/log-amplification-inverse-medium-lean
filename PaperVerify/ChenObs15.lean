import PaperVerify.ChenObs14
import PaperVerify.BaoLower

/-!
# Theorem 3.8 (the lower bound) without hypotheses on the truncated solution
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory
open PaperVerify.RLM PaperVerify.Bao
open scoped ComplexConjugate Real

namespace PaperVerify.Chen

namespace Obs

/-- the threshold for Theorem 3.8 -/
noncomputable def a2 (μ Q K : ℝ) (m : ℕ) : ℝ := max (a1 μ Q K m) (2 * cH μ Q K m / μ)

theorem thm_lower_exact {a μ Q K δ : ℝ} {m : ℕ} {M : Med} (hZ : M.InZ μ Q)
    (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
    (hm : 4 ≤ m) (ha : a2 μ Q K m ≤ a) (T : TS a) (hd : ∀ k, T.d k = pz M.q k 0) (hδ : 0 ≤ δ)
    (L : LinSol T (estar T (bC μ Q) δ)) :
    Bao.cL (bC μ Q) (BC μ Q) (c1C μ Q K m) (c2C μ Q K m) (c5C μ Q K m) (1 + Q + cH μ Q K m) (μ / 2) *
        δ * Real.log a -
      CLc (bC μ Q) (BC μ Q) (c1C μ Q K m) (c2C μ Q K m)
        (C3c (BC μ Q) (c3C μ Q K m) Q (μ / 2) (1 + Q + cH μ Q K m) (cH μ Q K m) (cH' μ Q K m))
        (c5C μ Q K m) (1 + Q + cH μ Q K m) (μ / 2)
        (Crc (bC μ Q) (c3C μ Q K m) Q (μ / 2) (1 + Q + cH μ Q K m)) (2 * Real.sqrt (μ / 2)) * δ ≤
      Real.sqrt (∫ x in (0:ℝ)..1, L.qd x ^ 2) := by
  have haA : a1 μ Q K m ≤ a := (le_max_left _ _).trans ha
  have haH : 2 * cH μ Q K m / μ ≤ a := (le_max_right _ _).trans ha
  have ha0 : a0 μ Q K m ≤ a := (le_max_left _ _).trans haA
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha0
  have hapos : 0 < a := by linarith
  obtain ⟨hB, hS, hC, E0⟩ := chen_pkg T hZ hq hK hm haA hd
  have hμ := hZ.hμ
  have hQ := hZ.hQ
  have hn1 : 0 < μ / 2 := by positivity
  have E : ExpHyp T M.q M.q1 (c3C μ Q K m) Q (μ / 2) :=
    ⟨E0.dq, E0.cq1, E0.q0, fun x hx => by linarith [E0.low x hx], E0.bq1, E0.exp⟩
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hk00 : (0:ℝ) ∈ Icc (-a) a := ⟨by linarith, by linarith⟩
  have hc2 : 0 ≤ c2C μ Q K m := (norm_nonneg _).trans (hB.der_p 0 h01 0 hk00)
  have hc5 : 0 ≤ c5C μ Q K m := (Cdec_nonneg hZ hq hK).trans (le_max_left _ _)
  have hE := Ebar_pos (M := M) hZ
  have hb : 0 < bC μ Q := by unfold bC; positivity
  have hcL := cL_nonneg hZ hq hK
  have hcH : 0 ≤ cH μ Q K m := by unfold cH; positivity
  have hc3 : 0 ≤ c3C μ Q K m := (norm_nonneg _).trans
      (by have := E.exp 0 h01 1 (by simp) (by simpa using ha1); simpa using this)
  set s := a ^ (m - 1) with hs_def
  have hs1 : a ≤ s := by
    calc a = a ^ 1 := (pow_one a).symm
      _ ≤ s := pow_le_pow_right₀ ha1 (by omega)
  have hs2 : a ^ 2 ≤ s := pow_le_pow_right₀ ha1 (by omega)
  have hspos : 0 < s := by linarith
  have hΔ : ∀ x ∈ Icc (0:ℝ) 1, |T.q x - M.q x| ≤ cH μ Q K m / s := fun x hx =>
    (prop24 T hZ hq hK hm ha0 (fun k _ => hd k) hx).1
  have hΔ1 : ∀ x ∈ Icc (0:ℝ) 1, |qdF T x - M.q1 x| ≤ cH' μ Q K m / s := fun x hx =>
    prop24_deriv T hZ hq hK hm ha0 (fun k _ => hd k) hx
  have hsmall : cH μ Q K m / s ≤ μ / 2 := by
    rw [div_le_iff₀ hspos]
    have : cH μ Q K m ≤ a * (μ / 2) := by
      rw [div_le_iff₀ hμ] at haH; linarith
    nlinarith
  have hn : ∀ x ∈ Icc (0:ℝ) 1, 1 + T.q x ≤ 1 + Q + cH μ Q K m := by
    intro x hx
    have h3 : cH μ Q K m / s ≤ cH μ Q K m := div_le_self hcH (by linarith)
    linarith [(abs_le.1 (hΔ x hx)).2, (abs_le.1 (hZ.b0 x hx)).2]
  have hn1' : ∀ x ∈ Icc (0:ℝ) 1, μ / 2 ≤ 1 + T.q x := by
    intro x hx
    linarith [(abs_le.1 (hΔ x hx)).1, hZ.lb x]
  have hn2 : ∀ x ∈ Icc (0:ℝ) 1, 1 + M.q x ≤ 1 + Q + cH μ Q K m :=
    fun x hx => by linarith [(abs_le.1 (hZ.b0 x hx)).2]
  have hcH' : 0 ≤ cH' μ Q K m := by
    have := cA_pos hZ hq hK; have := cTr_nonneg hZ hq hK
    have : 0 ≤ Q / μ := div_nonneg hQ hμ.le
    unfold cH'; positivity
  have hD0 : a ^ 2 * (cH μ Q K m / s) ≤ cH μ Q K m := by
    rw [mul_div_assoc', div_le_iff₀ hspos]; nlinarith
  have hD1 : a * (cH' μ Q K m / s) ≤ cH' μ Q K m := by
    rw [mul_div_assoc', div_le_iff₀ hspos]; nlinarith
  have hQ' : 0 ≤ Q := hQ
  set H := decHyp_of hB hB hb E E hn1 hc3 hQ' hn2 hn2 hΔ hΔ hΔ1 hΔ1 hD0 hD1 with hH
  obtain ⟨sa, sσ, sσc, sσl⟩ := side_of E E hn1
  have hσ0 : 0 < 2 * Real.sqrt (μ / 2) := by positivity
  exact thm_lower T hB hS hC hm ha1 hc5 hb hc2 hn hn1 hn1' H sa sσ sσc hσ0 sσl hδ L

/-- **Theorem 3.12 for the true media** -/
theorem thm_Lp_true_exact {a μ Q K δ p : ℝ} {m : ℕ} {M Mt : Med} (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q)
    (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
    (hqt : ContDiff ℝ (m + 1) Mt.q) (hKt : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i Mt.q x| ≤ K)
    (hm : 4 ≤ m) (ha : a1 μ Q K m ≤ a) (T Tt : TS a)
    (hd : ∀ k, T.d k = pz M.q k 0) (hdt : ∀ k, Tt.d k = pz Mt.q k 0) (hp : 2 ≤ p)
    (hδ : ∀ k ∈ Icc (-a) a, ‖pz M.q k 0 - pz Mt.q k 0‖ ≤ δ) :
    (∫ x in (0:ℝ)..1, |M.q x - Mt.q x| ^ p) ^ (1 / p) ≤
      2 * (CLp (bC μ Q) (c1C μ Q K m) (c2C μ Q K m)
        (C3c (BC μ Q) (c3C μ Q K m) Q μ (1 + Q + cH μ Q K m) (cH μ Q K m) (cH' μ Q K m))
        (c5C μ Q K m) (1 + Q + cH μ Q K m) (Crc (bC μ Q) (c3C μ Q K m) Q μ (1 + Q + cH μ Q K m))
        (2 * Real.sqrt μ) (Decay.Cr0 μ K m * (1 + Med.Ebar μ Q)) * (p * δ + 1 / a ^ m)) +
      2 * (2 * (cH μ Q K m / a ^ (m - 1))) := by
  have ha0 : a0 μ Q K m ≤ a := (le_max_left _ _).trans ha
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha0
  have hcH : 0 ≤ cH μ Q K m := by
    have := cL_nonneg hZ hq hK; have := hZ.hQ; unfold cH; positivity
  have h1 := thm_Lp_true (M := T) (Mt := Tt) (m := m) (p := p) M.qc Mt.qc hcH (by linarith) (by linarith)
    (fun x hx => by rw [abs_sub_comm]; exact (prop24 T hZ hq hK hm ha0 (fun k _ => hd k) hx).1)
    (fun x hx => by rw [abs_sub_comm]; exact (prop24 Tt hZt hqt hKt hm ha0 (fun k _ => hdt k) hx).1)
  have h2 := thm_Lp_exact hZ hZt hq hK hqt hKt hm ha T Tt hd hdt hp hδ
  linarith

end Obs

end PaperVerify.Chen
