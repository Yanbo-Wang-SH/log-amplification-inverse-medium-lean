import PaperVerify.IM1One1

/-!
# lem:onesided(i)：组装

取 `θ₀ = 1/16`、`σ₀ = 1/(32K)`（即 `θ₀/(2K)`）、`h = hfun N σ₀`，`θ = 2kσ₀ = k/(16K)`。
-/

open Real Set MeasureTheory intervalIntegral Complex Finset Filter Topology

namespace PaperVerify.IM1

lemma Scoef_le (N : ℕ) : Scoef N ≤ 2 ^ (8 * N) := by
  unfold Scoef
  have hterm : ∀ j ∈ range N, |1 / ((j:ℝ) + 1)| * (1 + ∑ n ∈ range (2 * N + 1),
      |((n + j).choose j : ℝ)| * ∑ l ∈ range (n + 1), |((n.choose l : ℝ) * (-1) ^ l)| * 1) ≤
      (2 * N + 2) * 2 ^ (5 * N) := by
    intro j hj
    have hjN := Finset.mem_range.1 hj
    have h1 : |1 / ((j:ℝ) + 1)| ≤ 1 := by
      rw [abs_of_pos (by positivity), div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
    have hin : ∀ n ∈ range (2 * N + 1), |((n + j).choose j : ℝ)| *
        ∑ l ∈ range (n + 1), |((n.choose l : ℝ) * (-1) ^ l)| * 1 ≤ 2 ^ (5 * N) := by
      intro n hn
      have hn' := Finset.mem_range.1 hn
      have hl : ∑ l ∈ range (n + 1), |((n.choose l : ℝ) * (-1) ^ l)| * 1 = 2 ^ n := by
        simp only [mul_one, abs_mul, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
        exact_mod_cast Nat.sum_range_choose n
      rw [hl, Nat.abs_cast]
      have hc : ((n + j).choose j : ℝ) ≤ 2 ^ (n + j) := by
        exact_mod_cast Nat.choose_le_two_pow _ _
      calc ((n + j).choose j : ℝ) * 2 ^ n ≤ 2 ^ (n + j) * 2 ^ n :=
            mul_le_mul_of_nonneg_right hc (by positivity)
        _ = 2 ^ (2 * n + j) := by ring
        _ ≤ 2 ^ (5 * N) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hsum : ∑ n ∈ range (2 * N + 1), |((n + j).choose j : ℝ)| *
        ∑ l ∈ range (n + 1), |((n.choose l : ℝ) * (-1) ^ l)| * 1 ≤ (2 * N + 1) * 2 ^ (5 * N) := by
      calc _ ≤ ∑ n ∈ range (2 * N + 1), (2:ℝ) ^ (5 * N) := Finset.sum_le_sum hin
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hnn : 0 ≤ 1 + ∑ n ∈ range (2 * N + 1), |((n + j).choose j : ℝ)| *
        ∑ l ∈ range (n + 1), |((n.choose l : ℝ) * (-1) ^ l)| * 1 := by
      have : 0 ≤ ∑ n ∈ range (2 * N + 1), |((n + j).choose j : ℝ)| *
          ∑ l ∈ range (n + 1), |((n.choose l : ℝ) * (-1) ^ l)| * 1 :=
        Finset.sum_nonneg fun n _ => mul_nonneg (abs_nonneg _)
          (Finset.sum_nonneg fun l _ => mul_nonneg (abs_nonneg _) zero_le_one)
      linarith
    have hp : (1:ℝ) ≤ 2 ^ (5 * N) := one_le_pow₀ (by norm_num)
    calc _ ≤ 1 * (1 + ∑ n ∈ range (2 * N + 1), |((n + j).choose j : ℝ)| *
          ∑ l ∈ range (n + 1), |((n.choose l : ℝ) * (-1) ^ l)| * 1) :=
          mul_le_mul_of_nonneg_right h1 hnn
      _ ≤ (2 * N + 2) * 2 ^ (5 * N) := by nlinarith
  calc _ ≤ ∑ j ∈ range N, ((2 * N + 2) * 2 ^ (5 * N) : ℝ) := Finset.sum_le_sum hterm
    _ = N * ((2 * N + 2) * 2 ^ (5 * N)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ 2 ^ (8 * N) := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · subst h0; norm_num
      · have a1 : (N:ℝ) ≤ 2 ^ N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
        have a2 : (2 * N + 2 : ℝ) ≤ 2 ^ (N + 1) := by
          have : N + 1 ≤ 2 ^ N := Nat.lt_two_pow_self (n := N)
          have : ((N:ℝ) + 1) ≤ 2 ^ N := by exact_mod_cast this
          rw [pow_succ]; linarith
        calc (N:ℝ) * ((2 * N + 2) * 2 ^ (5 * N)) ≤ 2 ^ N * (2 ^ (N + 1) * 2 ^ (5 * N)) := by
              gcongr
          _ = 2 ^ (7 * N + 1) := by ring
          _ ≤ 2 ^ (8 * N) := pow_le_pow_right₀ (by norm_num) (by omega)

lemma two_pow_le_exp (N : ℕ) : (2:ℝ) ^ (8 * N) ≤ Real.exp (6 * N) := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos]
  apply Real.exp_le_exp.2
  have := Real.log_two_lt_d9
  have h0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  push_cast; nlinarith

/-- `k𝓗(k)` 的逐点性质 -/
lemma kH_props {N : ℕ} {σ : ℝ} (hσ : 0 < σ) (hN : (2 * N + 1) * σ ≤ 1) {k : ℝ} (hk : k ≠ 0)
    (hθ : |2 * k * σ| ≤ 1 / 16) :
    ‖(k : ℂ) * Hh (hfun N σ) k‖ ≤ (N + 1) * |2 * k * σ| ∧ ‖(k : ℂ) * Hh (hfun N σ) k‖ ≤ 6 ∧
      SN N (2 * k * σ) - 7 * |2 * k * σ| ≤ ((k : ℂ) * Hh (hfun N σ) k).re := by
  rw [k_Hh_hfun hσ hN hk, mul_assoc]
  set θ := 2 * k * σ with hθdef
  set W := QN N (cexp (I * θ)) * (-I / 2) with hWdef
  have hW := QN_approx N hθ
  rw [← hWdef] at hW
  have hSl := abs_SN_le_lin N θ
  have hS5 := abs_SN_le N (θ := θ) (by linarith)
  have hθ0 := abs_nonneg θ
  have hWn : ‖W‖ ≤ |SN N θ| + |θ| := by
    calc ‖W‖ = ‖(W - (SN N θ : ℂ)) + (SN N θ : ℂ)‖ := by ring_nf
      _ ≤ ‖W - (SN N θ : ℂ)‖ + ‖(SN N θ : ℂ)‖ := norm_add_le _ _
      _ ≤ |θ| + |SN N θ| := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
      _ = _ := by ring
  have hP := norm_phat_le θ
  have hP1 := norm_phat_sub_one θ
  have hPW : ‖phat θ * W‖ ≤ ‖W‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hP
  refine ⟨?_, ?_, ?_⟩
  · calc ‖phat θ * W‖ ≤ ‖W‖ := hPW
      _ ≤ |SN N θ| + |θ| := hWn
      _ ≤ N * |θ| + |θ| := by linarith
      _ = (N + 1) * |θ| := by ring
  · have : |θ| ≤ 1 := by linarith
    linarith
  · have e : phat θ * W = W + (phat θ - 1) * W := by ring
    rw [e, Complex.add_re]
    have h1 : -‖(phat θ - 1) * W‖ ≤ ((phat θ - 1) * W).re := by
      have := Complex.abs_re_le_norm ((phat θ - 1) * W)
      linarith [neg_abs_le ((phat θ - 1) * W).re]
    have h2 : ‖(phat θ - 1) * W‖ ≤ |θ| * 6 := by
      rw [norm_mul]
      exact mul_le_mul hP1 (by linarith) (norm_nonneg _) hθ0
    have h3 : SN N θ - |θ| ≤ W.re := by
      have := Complex.abs_re_le_norm (W - (SN N θ : ℂ))
      rw [Complex.sub_re, Complex.ofReal_re] at this
      linarith [neg_abs_le (W.re - SN N θ)]
    linarith

end PaperVerify.IM1

#print axioms PaperVerify.IM1.Scoef_le
#print axioms PaperVerify.IM1.kH_props
