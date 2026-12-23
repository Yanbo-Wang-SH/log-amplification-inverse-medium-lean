import PaperVerify.ChenObs12

/-!
# Corollary 3.2 of the paper without hypotheses on the truncated solutions

Two media `M, M̃ ∈ Z(μ,Q)` (`C^{m+1}`, derivatives bounded by `K`, `m ≥ 4`), and
truncated solutions `T, T̃` of the observable problem with the exact Dirichlet data.
Then `‖q - q̃‖_∞ ≤ Λ N_a(d - d̃) + 2 c a^{1-m}` for every `a ≥ a₁(μ,Q,K,m)`.
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory
open PaperVerify.RLM PaperVerify.Bao
open scoped ComplexConjugate Real

namespace PaperVerify.Chen

namespace Obs

/-- `a^{1-m} = 1/a^{m-1}` -/
lemma rpow_one_sub {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : 1 ≤ m) :
    a ^ ((1:ℝ) - m) = 1 / a ^ (m - 1) := by
  have e : (1:ℝ) - m = -((m - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hm]; push_cast; ring
  rw [e, Real.rpow_neg ha.le, Real.rpow_natCast, one_div]

theorem stab_exact {a μ Q K : ℝ} {m : ℕ} {M Mt : Med} (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q)
    (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
    (hqt : ContDiff ℝ (m + 1) Mt.q) (hKt : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i Mt.q x| ≤ K)
    (hm : 4 ≤ m) (ha : a1 μ Q K m ≤ a) (T Tt : TS a)
    (hd : ∀ k, T.d k = pz M.q k 0) (hdt : ∀ k, Tt.d k = pz Mt.q k 0) :
    ∀ x ∈ Icc (0:ℝ) 1, |M.q x - Mt.q x| ≤
      Lam (bC μ Q) (c1C μ Q K m) (c2C μ Q K m) (c5C μ Q K m) (1 + Q + cH μ Q K m) *
        Nk (fun k : ℝ => pz M.q k 0 - pz Mt.q k 0) a + 2 * cH μ Q K m * a ^ ((1:ℝ) - m) := by
  have ha0 : a0 μ Q K m ≤ a := (le_max_left _ _).trans ha
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha0
  have hapos : 0 < a := by linarith
  obtain ⟨hB, hS, hC, -⟩ := chen_pkg T hZ hq hK hm ha hd
  obtain ⟨hBt, hSt, hCt, -⟩ := chen_pkg Tt hZt hqt hKt hm ha hdt
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hk00 : (0:ℝ) ∈ Icc (-a) a := ⟨by linarith, by linarith⟩
  have hc2 : 0 ≤ c2C μ Q K m := (norm_nonneg _).trans (hB.der_p 0 h01 0 hk00)
  have hc5 : 0 ≤ c5C μ Q K m := (Cdec_nonneg hZ hq hK).trans (le_max_left _ _)
  have hb : 0 < bC μ Q := by
    have := Ebar_pos (M := M) hZ; have := hZ.hμ; unfold bC; positivity
  have hcH : 0 ≤ cH μ Q K m := by
    have := cL_nonneg hZ hq hK; have := hZ.hQ; unfold cH; positivity
  have hs1 : 1 ≤ a ^ (m - 1) := one_le_pow₀ ha1
  have hspos : 0 < a ^ (m - 1) := by linarith
  have hdiff : ∀ (N : Med) (U : TS a), N.InZ μ Q → ContDiff ℝ (m + 1) N.q →
      (∀ i ≤ m + 1, ∀ x, |iteratedDeriv i N.q x| ≤ K) → (∀ k, U.d k = pz N.q k 0) →
      ∀ x ∈ Icc (0:ℝ) 1, |U.q x - N.q x| ≤ cH μ Q K m / a ^ (m - 1) := by
    intro N U hN hNq hNK hUd x hx
    have hcHN : cH μ Q K m = cH μ Q K m := rfl
    exact (prop24 U hN hNq hNK hm ha0 (fun k _ => hUd k) hx).1
  have hn : ∀ (N : Med) (U : TS a), N.InZ μ Q → ContDiff ℝ (m + 1) N.q →
      (∀ i ≤ m + 1, ∀ x, |iteratedDeriv i N.q x| ≤ K) → (∀ k, U.d k = pz N.q k 0) →
      ∀ x ∈ Icc (0:ℝ) 1, 1 + U.q x ≤ 1 + Q + cH μ Q K m := by
    intro N U hN hNq hNK hUd x hx
    have h1 := hdiff N U hN hNq hNK hUd x hx
    have h2 := hN.b0 x hx
    have h3 : cH μ Q K m / a ^ (m - 1) ≤ cH μ Q K m := div_le_self hcH hs1
    linarith [(abs_le.1 h1).2, (abs_le.1 h2).2]
  have hT : ∀ (N : Med) (U : TS a), N.InZ μ Q → ContDiff ℝ (m + 1) N.q →
      (∀ i ≤ m + 1, ∀ x, |iteratedDeriv i N.q x| ≤ K) → (∀ k, U.d k = pz N.q k 0) →
      ∀ x ∈ Icc (0:ℝ) 1, |N.q x - U.q x| ≤ cH μ Q K m * a ^ ((1:ℝ) - m) := by
    intro N U hN hNq hNK hUd x hx
    rw [abs_sub_comm, rpow_one_sub hapos (by omega), mul_one_div]
    exact hdiff N U hN hNq hNK hUd x hx
  have heps : eps T Tt = fun k : ℝ => pz M.q k 0 - pz Mt.q k 0 := by
    funext k; simp only [eps, hd, hdt]
  have := cor_bias T Tt hB hBt hS hSt hC hCt hm ha1 hc5 hb hc2 (hn M T hZ hq hK hd)
    (hn Mt Tt hZt hqt hKt hdt) (hT M T hZ hq hK hd) (hT Mt Tt hZt hqt hKt hdt)
  rw [heps] at this
  exact this

end Obs

end PaperVerify.Chen
