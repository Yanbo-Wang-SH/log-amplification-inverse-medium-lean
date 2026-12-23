import PaperVerify.IM1Sine2

/-!
# lem:onesided：用多项式代替 `z^{-j}`

* `binom_tail`：`‖z^{-(j+1)} − Σ_{n<R} C(n+j,j)(1−z)^n‖ ≤ 2^{j+1}(2‖z−1‖)^R`（`‖z−1‖ ≤ 1/4`）；
* `Pj j N z = Σ_{n ≤ 2N} C(n+j,j)(1−z)^n`（论文的 `P_{j+1}`），
  `QN N z = Σ_{j<N} (z^{j+1} − P_{j+1}(z))/(j+1)`；
* `QN_approx`：`|θ| ≤ 1/16` 时 `‖Q(e^{iθ})·(−i/2) − S_N(θ)‖ ≤ |θ|`。
-/

open Complex Finset

namespace PaperVerify.IM1

lemma binom_tail (j R : ℕ) {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 4) :
    ‖(z ^ (j + 1))⁻¹ - ∑ n ∈ range R, ((n + j).choose j : ℂ) * (-(z - 1)) ^ n‖ ≤
      2 ^ (j + 1) * (2 * ‖z - 1‖) ^ R := by
  have hw1 : ‖-(z - 1)‖ < 1 := by rw [norm_neg]; linarith
  have h := hasSum_choose_mul_geometric_of_norm_lt_one j hw1
  rw [show (1:ℂ) - -(z - 1) = z by ring, one_div] at h
  have ht := (hasSum_nat_add_iff' R).2 h
  have hx0 : 0 ≤ 2 * ‖z - 1‖ := by positivity
  have hx1 : 2 * ‖z - 1‖ < 1 := by linarith
  have hg := (hasSum_geometric_of_lt_one hx0 hx1).mul_left (2 ^ j * (2 * ‖z - 1‖) ^ R)
  have hb := ht.norm_le_of_bounded hg fun n => by
    rw [norm_mul, norm_pow, norm_neg, Complex.norm_natCast]
    have hc : (((n + R + j).choose j : ℕ) : ℝ) ≤ 2 ^ (n + R + j) := by
      exact_mod_cast Nat.choose_le_two_pow _ _
    calc (((n + R + j).choose j : ℕ) : ℝ) * ‖z - 1‖ ^ (n + R)
        ≤ 2 ^ (n + R + j) * ‖z - 1‖ ^ (n + R) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 2 ^ j * (2 * ‖z - 1‖) ^ R * (2 * ‖z - 1‖) ^ n := by ring
  refine hb.trans ?_
  have : (1 - 2 * ‖z - 1‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  calc 2 ^ j * (2 * ‖z - 1‖) ^ R * (1 - 2 * ‖z - 1‖)⁻¹ ≤ 2 ^ j * (2 * ‖z - 1‖) ^ R * 2 :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

/-- 论文的 `P_{j+1}(z)`：`z^{-(j+1)}` 在 `z = 1` 处的 `2N` 次 Taylor 多项式。 -/
noncomputable def Pj (j N : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ range (2 * N + 1), ((n + j).choose j : ℂ) * (-(z - 1)) ^ n

/-- 论文的 `Q(z) = Σ_{j=1}^N (z^j − P_j(z))/j`。 -/
noncomputable def QN (N : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ range N, (z ^ (j + 1) - Pj j N z) / ((j:ℂ) + 1)

lemma norm_exp_sub_one_le_abs (θ : ℝ) : ‖exp (I * θ) - 1‖ ≤ |θ| := by
  rw [norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  have := Real.abs_sin_le_abs (x := θ / 2)
  rw [abs_div, abs_two] at this
  linarith

lemma sin_nat_mul_eq (n : ℕ) (θ : ℝ) :
    Complex.sin ((n:ℂ) * θ) = ((exp (I * θ) ^ n)⁻¹ - exp (I * θ) ^ n) * I / 2 := by
  rw [← Complex.exp_natCast_mul, ← Complex.exp_neg, eq_div_iff two_ne_zero]
  have := Complex.two_sin (x := (n:ℂ) * θ)
  rw [show -((n:ℂ) * (I * θ)) = -((n:ℂ) * θ) * I by ring,
    show ((n:ℂ) * (I * θ)) = (n:ℂ) * θ * I by ring]
  linear_combination this

lemma nat_two_pow_le (N : ℕ) : (N:ℝ) * 2 ^ (N + 1) ≤ 64 ^ N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; norm_num
  · have h1 : (N:ℝ) ≤ 2 ^ N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
    have h2 : (2:ℝ) ^ N * 2 ^ (N + 1) ≤ 64 ^ N := by
      rw [← pow_add, show (64:ℝ) = 2 ^ 6 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc (N:ℝ) * 2 ^ (N + 1) ≤ 2 ^ N * 2 ^ (N + 1) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ _ := h2

lemma QN_approx (N : ℕ) {θ : ℝ} (hθ : |θ| ≤ 1 / 16) :
    ‖QN N (exp (I * θ)) * (-I / 2) - (SN N θ : ℂ)‖ ≤ |θ| := by
  have hz1 := norm_exp_sub_one_le_abs θ
  have hz4 : ‖exp (I * θ) - 1‖ ≤ 1 / 4 := by linarith
  have hterm : ∀ j ∈ range N, (exp (I * θ) ^ (j + 1) - Pj j N (exp (I * θ))) / ((j:ℂ) + 1) *
      (-I / 2) - Complex.sin (((j:ℂ) + 1) * θ) / ((j:ℂ) + 1) =
      (Pj j N (exp (I * θ)) - (exp (I * θ) ^ (j + 1))⁻¹) * I / (2 * ((j:ℂ) + 1)) := by
    intro j _
    have h1 := sin_nat_mul_eq (j + 1) θ
    push_cast at h1
    have hj : ((j:ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    rw [h1]
    field_simp
    ring
  have hsum : QN N (exp (I * θ)) * (-I / 2) - (SN N θ : ℂ) =
      ∑ j ∈ range N, (Pj j N (exp (I * θ)) - (exp (I * θ) ^ (j + 1))⁻¹) * I /
        (2 * ((j:ℂ) + 1)) := by
    unfold QN SN
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl hterm
  rw [hsum]
  have hθ0 : 0 ≤ |θ| := abs_nonneg θ
  have hb : ∀ j ∈ range N, ‖(Pj j N (exp (I * θ)) - (exp (I * θ) ^ (j + 1))⁻¹) * I /
      (2 * ((j:ℂ) + 1))‖ ≤ 2 ^ N * (2 * |θ|) * (1 / 64) ^ N := by
    intro j hj
    have hjN : j + 1 ≤ N := Finset.mem_range.1 hj
    have hden : (1:ℝ) ≤ ‖2 * ((j:ℂ) + 1)‖ := by
      rw [show (2 * ((j:ℂ) + 1)) = ((2 * (j + 1) : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      have : (1:ℕ) ≤ 2 * (j + 1) := by omega
      exact_mod_cast this
    rw [norm_div, norm_mul, Complex.norm_I, mul_one, norm_sub_rev]
    have ht := binom_tail j (2 * N + 1) hz4
    have hpow : (2 * ‖exp (I * θ) - 1‖) ^ (2 * N + 1) ≤ (2 * |θ|) * (1 / 64) ^ N := by
      calc (2 * ‖exp (I * θ) - 1‖) ^ (2 * N + 1) ≤ (2 * |θ|) ^ (2 * N + 1) :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = (2 * |θ|) * ((2 * |θ|) ^ 2) ^ N := by rw [pow_succ, pow_mul, mul_comm]
        _ ≤ (2 * |θ|) * (1 / 64) ^ N := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
            nlinarith
    have h2j : (2:ℝ) ^ (j + 1) ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hjN
    calc ‖(exp (I * θ) ^ (j + 1))⁻¹ - Pj j N (exp (I * θ))‖ / ‖2 * ((j:ℂ) + 1)‖
        ≤ ‖(exp (I * θ) ^ (j + 1))⁻¹ - Pj j N (exp (I * θ))‖ :=
          div_le_self (norm_nonneg _) hden
      _ ≤ 2 ^ (j + 1) * (2 * ‖exp (I * θ) - 1‖) ^ (2 * N + 1) := ht
      _ ≤ 2 ^ N * ((2 * |θ|) * (1 / 64) ^ N) :=
          mul_le_mul h2j hpow (by positivity) (by positivity)
      _ = 2 ^ N * (2 * |θ|) * (1 / 64) ^ N := by ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hb).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h64 := nat_two_pow_le N
  have e : (N:ℝ) * (2 ^ N * (2 * |θ|) * (1 / 64) ^ N) = |θ| * ((N * 2 ^ (N + 1)) / 64 ^ N) := by
    rw [one_div_pow]; field_simp; ring
  rw [e]
  have : (N:ℝ) * 2 ^ (N + 1) / 64 ^ N ≤ 1 := by
    rw [div_le_one (by positivity)]; exact h64
  nlinarith

end PaperVerify.IM1

#print axioms PaperVerify.IM1.QN_approx
