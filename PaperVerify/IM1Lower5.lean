import PaperVerify.IM1Lower4

/-!
# thm:small Step 3：扰动数据的一致界

`|d_ς(k) − d_b(k)| ≤ (2A² + 2A(A + C_d))β + c₁³K³‖g‖₁²`（`|k| ≤ K`）。
-/

open Complex Real MeasureTheory Set Filter Topology intervalIntegral
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen
open scoped ComplexConjugate

namespace PaperVerify.IM1

variable {M Mt : Med} {μ Q K : ℝ} {m : ℕ}

theorem eps_sup (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q)
    (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
    (hm : 1 ≤ m) {g : ℝ → ℝ} (hg : Continuous g) (hqg : ∀ x, Mt.q x = M.q x + g x)
    {r0 : ℝ} (hr1 : r0 ≤ 1) (hflat : ∀ t ∈ Icc (0:ℝ) r0, M.q t = 0)
    (hsupp : ∀ t ∈ Ioc r0 1, g t = 0) {Kc β : ℝ}
    (hβ : ∀ k : ℝ, |k| ≤ Kc → ‖(k : ℂ) * Hh g k‖ ≤ β) (hβ0 : ‖Hh g 0‖ ≤ β)
    {k : ℝ} (hk : |k| ≤ Kc) :
    ‖pz Mt.q (k : ℂ) 0 - pz M.q (k : ℂ) 0‖ ≤
      (2 * ((1 + Med.Ebar μ Q) / 2) ^ 2 + 2 * ((1 + Med.Ebar μ Q) / 2) *
        ((1 + Med.Ebar μ Q) / 2 + Decay.Cdec μ Q K m)) * β +
        c1D μ Q ^ 3 * Kc ^ 3 * (∫ t in (0:ℝ)..1, |g t|) ^ 2 := by
  have hμ := hZ.hμ
  have hE : 0 < Med.Ebar μ Q := by unfold Med.Ebar; positivity
  have hβ' : 0 ≤ β := (norm_nonneg _).trans hβ0
  have hCd0 : 0 ≤ Decay.Cdec μ Q K m := by
    have h1 : (1:ℝ) ≤ |1| := by simp
    have := (norm_nonneg _).trans (d_sub_one_real hZ hq hK hm h1)
    simpa using this
  set E := Med.Ebar μ Q with hEdef
  set A := (1 + E) / 2 with hA
  set Cd := Decay.Cdec μ Q K m with hCd
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  set d := pz M.q (k:ℂ) 0 with hd
  have hb := data_uhp_bounds hZ (k : ℂ) (by simp)
  rw [← hEdef] at hb
  have hent := dDer_entrance hZ hg k hr1 hflat hsupp
  have hrem := forward_rem_le hZ hZt hg hqg k
  rw [← hd] at hent hrem
  set am := (1 - d) / 2 with ham
  set ap := (1 + d) / 2 with hap
  have hap_le : ‖ap‖ ≤ A := by
    rw [hap, norm_div, Complex.norm_two]
    have := norm_add_le (1:ℂ) d
    rw [norm_one] at this; rw [hA]; linarith [hb.1]
  have ham_A : ‖am‖ ≤ A := by
    rw [ham, norm_div, Complex.norm_two]
    have := norm_sub_le (1:ℂ) d
    rw [norm_one] at this; rw [hA]; linarith [hb.1]
  -- `|k||α₋| ≤ A + C_d`
  have hkam : |k| * ‖am‖ ≤ A + Cd := by
    rcases le_or_gt 1 |k| with h1 | h1
    · have hd1 := d_sub_one_real hZ hq hK hm h1
      rw [← hd, ← hCd] at hd1
      have hkm : |k| ≤ |k| ^ m := le_self_pow₀ h1 (by omega)
      have hkp : 0 < |k| := by linarith
      have : ‖am‖ ≤ Cd / |k| ^ m / 2 := by
        rw [ham, norm_div, Complex.norm_two, norm_sub_rev]; linarith
      have h2 : |k| * (Cd / |k| ^ m / 2) ≤ Cd := by
        rw [show |k| * (Cd / |k| ^ m / 2) = Cd * (|k| / |k| ^ m) / 2 by ring]
        have : |k| / |k| ^ m ≤ 1 := by rw [div_le_one (by positivity)]; exact hkm
        have := mul_le_mul_of_nonneg_left this hCd0
        linarith
      have := mul_le_mul_of_nonneg_left this (abs_nonneg k)
      linarith
    · have := mul_le_mul_of_nonneg_right h1.le (norm_nonneg am)
      linarith [ham_A, hCd0]
  -- `‖∂d‖`
  have hV : ‖dDer M g k‖ ≤ (2 * A ^ 2 + 2 * A * (A + Cd)) * β := by
    rw [hent]
    have n1 : ‖(k : ℂ) * Hh g k‖ ≤ β := hβ k hk
    have n3 : ‖(k : ℂ) * Hh g (-k)‖ ≤ β := by
      have := hβ (-k) (by rwa [abs_neg])
      rw [ofReal_neg, neg_mul, norm_neg] at this; exact this
    have e : -(I * k) * (ap ^ 2 * Hh g k + 2 * ap * am * Hh g 0 + am ^ 2 * Hh g (-k)) =
        -I * (ap ^ 2 * ((k : ℂ) * Hh g k) + 2 * ap * (am * ((k : ℂ) * Hh g 0)) +
          am ^ 2 * ((k : ℂ) * Hh g (-k))) := by ring
    rw [e, norm_mul, norm_neg, Complex.norm_I, one_mul]
    have t1 : ‖ap ^ 2 * ((k : ℂ) * Hh g k)‖ ≤ A ^ 2 * β := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hap_le 2) n1 (norm_nonneg _) (by positivity)
    have t2 : ‖2 * ap * (am * ((k : ℂ) * Hh g 0))‖ ≤ 2 * A * ((A + Cd) * β) := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real,
        Real.norm_eq_abs]
      have : ‖am‖ * (|k| * ‖Hh g 0‖) ≤ (A + Cd) * β := by
        rw [← mul_assoc, mul_comm ‖am‖]
        exact mul_le_mul hkam hβ0 (norm_nonneg _) (by linarith)
      exact mul_le_mul (by linarith) this (by positivity) (by positivity)
    have t3 : ‖am ^ 2 * ((k : ℂ) * Hh g (-k))‖ ≤ A ^ 2 * β := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ham_A 2) n3 (norm_nonneg _) (by positivity)
    calc _ ≤ ‖ap ^ 2 * ((k : ℂ) * Hh g k)‖ + ‖2 * ap * (am * ((k : ℂ) * Hh g 0))‖ +
          ‖am ^ 2 * ((k : ℂ) * Hh g (-k))‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := by linarith
  have hk3 : |k| ^ 3 ≤ Kc ^ 3 := pow_le_pow_left₀ (abs_nonneg k) hk 3
  have hrem' : ‖pz Mt.q (k:ℂ) 0 - d - dDer M g k‖ ≤ c1D μ Q ^ 3 * Kc ^ 3 * (∫ t in (0:ℝ)..1, |g t|) ^ 2 := by
    refine hrem.trans ?_
    have h0 : 0 ≤ c1D μ Q ^ 3 := pow_nonneg (c1D_nonneg hZ) 3
    have : c1D μ Q ^ 3 * |k| ^ 3 ≤ c1D μ Q ^ 3 * Kc ^ 3 := mul_le_mul_of_nonneg_left hk3 h0
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  calc ‖pz Mt.q (k:ℂ) 0 - d‖ = ‖(pz Mt.q (k:ℂ) 0 - d - dDer M g k) + dDer M g k‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by linarith

end PaperVerify.IM1

#print axioms PaperVerify.IM1.eps_sup
