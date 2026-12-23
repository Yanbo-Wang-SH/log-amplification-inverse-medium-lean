import PaperVerify.IM1One3

/-!
# lem:onesided(ii)：带权的构造

把 (i) 的 `Q(z) = Σ (z^j − P_j(z))/j` 推广为 `Q_w(z) = Σ w_j (z^j − P_j(z))/j`（`|w_j| ≤ 1`），
相应的 `h_w`（`hfunw`）、系数和 `Scoefw ≤ Scoef ≤ 2^{8N}`、`k𝓗(k) = φ̂(θ)Q_w(e^{iθ})(−i/2)`，
以及 `Q_w(e^{iθ})(−i/2) = F_w(θ) + O(|θ|)`，`F_w(θ) = Σ w_j sin(jθ)/j`。
证明照搬 (i)（`IM1Binom`、`IM1One1`、`IM1One2`）。
-/

open Real Set MeasureTheory intervalIntegral Complex Finset Filter Topology

namespace PaperVerify.IM1

/-- `Q_w(z)` -/
noncomputable def QNw (w : ℕ → ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ range N, (w j : ℂ) * ((z ^ (j + 1) - Pj j N z) / ((j:ℂ) + 1))

/-- `F_w(θ) = Σ_{j=1}^N w_j sin(jθ)/j` -/
noncomputable def FNw (w : ℕ → ℝ) (N : ℕ) (θ : ℝ) : ℝ :=
  ∑ j ∈ range N, w j * (Real.sin (((j:ℝ) + 1) * θ) / ((j:ℝ) + 1))

lemma QNw_approx' (w : ℕ → ℝ) (hw : ∀ j, |w j| ≤ 1) (N : ℕ) {θ : ℝ} (hθ : |θ| ≤ 1 / 16) :
    ‖QNw w N (exp (I * θ)) * (-I / 2) - (FNw w N θ : ℂ)‖ ≤
      |θ| * ((N * 2 ^ (N + 1)) / 64 ^ N) := by
  have hz1 := norm_exp_sub_one_le_abs θ
  have hz4 : ‖exp (I * θ) - 1‖ ≤ 1 / 4 := by linarith
  have hterm : ∀ j ∈ range N, (w j : ℂ) * ((exp (I * θ) ^ (j + 1) - Pj j N (exp (I * θ))) /
      ((j:ℂ) + 1)) * (-I / 2) - (w j : ℂ) * (Complex.sin (((j:ℂ) + 1) * θ) / ((j:ℂ) + 1)) =
      (w j : ℂ) * ((Pj j N (exp (I * θ)) - (exp (I * θ) ^ (j + 1))⁻¹) * I / (2 * ((j:ℂ) + 1))) := by
    intro j _
    have h1 := sin_nat_mul_eq (j + 1) θ
    push_cast at h1
    have hj : ((j:ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    rw [h1]
    field_simp
    ring
  have hsum : QNw w N (exp (I * θ)) * (-I / 2) - (FNw w N θ : ℂ) =
      ∑ j ∈ range N, (w j : ℂ) * ((Pj j N (exp (I * θ)) - (exp (I * θ) ^ (j + 1))⁻¹) * I /
        (2 * ((j:ℂ) + 1))) := by
    unfold QNw FNw
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl hterm
  rw [hsum]
  have hθ0 : 0 ≤ |θ| := abs_nonneg θ
  have hb : ∀ j ∈ range N, ‖(w j : ℂ) * ((Pj j N (exp (I * θ)) - (exp (I * θ) ^ (j + 1))⁻¹) * I /
      (2 * ((j:ℂ) + 1)))‖ ≤ 2 ^ N * (2 * |θ|) * (1 / 64) ^ N := by
    intro j hj
    have hjN : j + 1 ≤ N := Finset.mem_range.1 hj
    have hden : (1:ℝ) ≤ ‖2 * ((j:ℂ) + 1)‖ := by
      rw [show (2 * ((j:ℂ) + 1)) = ((2 * (j + 1) : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      have : (1:ℕ) ≤ 2 * (j + 1) := by omega
      exact_mod_cast this
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hw j)).trans ?_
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

lemma QNw_approx (w : ℕ → ℝ) (hw : ∀ j, |w j| ≤ 1) (N : ℕ) {θ : ℝ} (hθ : |θ| ≤ 1 / 16) :
    ‖QNw w N (exp (I * θ)) * (-I / 2) - (FNw w N θ : ℂ)‖ ≤ |θ| := by
  refine (QNw_approx' w hw N hθ).trans ?_
  have h64 := nat_two_pow_le N
  have : (N:ℝ) * 2 ^ (N + 1) / 64 ^ N ≤ 1 := by
    rw [div_le_one (by positivity)]; exact h64
  exact mul_le_of_le_one_right (abs_nonneg θ) this

/-- `Q` 的单项式展开所对应的阶梯函数组合（论文的 `h₀` 经磨光） -/
noncomputable def hfunw (w : ℕ → ℝ) (N : ℕ) (σ : ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ range N, (w j / ((j:ℝ) + 1)) * (gstep σ (j + 1) t -
    ∑ n ∈ range (2 * N + 1), ((n + j).choose j : ℝ) *
      ∑ l ∈ range (n + 1), ((n.choose l : ℝ) * (-1) ^ l) * gstep σ l t)

/-- 系数绝对值之和 -/
noncomputable def Scoefw (w : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ range N, |w j / ((j:ℝ) + 1)| * (1 + ∑ n ∈ range (2 * N + 1), |((n + j).choose j : ℝ)| *
    ∑ l ∈ range (n + 1), |((n.choose l : ℝ) * (-1) ^ l)| * 1)

/-- `hfun` 对应的多项式（展开形式） -/
noncomputable def Pexpw (w : ℕ → ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ range N, ((w j / ((j:ℝ) + 1) : ℝ) : ℂ) * ((z ^ (j + 1) - 1) -
    ∑ n ∈ range (2 * N + 1), (((n + j).choose j : ℝ) : ℂ) *
      ∑ l ∈ range (n + 1), (((n.choose l : ℝ) * (-1) ^ l : ℝ) : ℂ) * (z ^ l - 1))

lemma SB_hfunw (w : ℕ → ℝ) {s : ℕ} {B σ : ℝ} (hB : ∀ r ≤ s, ∀ x, |iteratedDeriv r Phi x| ≤ B)
    (hσ : 0 < σ) (N : ℕ) :
    SB s (fun r => 2 * B * σ⁻¹ ^ r) ((2 * N + 1) * σ) (Scoefw w N) (hfunw w N σ) := by
  have hg : ∀ m, m ≤ 2 * N → SB s (fun r => 2 * B * σ⁻¹ ^ r) ((2 * N + 1) * σ) 1 (gstep σ m) :=
    fun m hm => SB_gstep hB hσ (step_le hσ hm)
  unfold Scoefw hfunw
  refine SB.sum _ fun j hj => SB.const_mul (SB.sub (hg (j + 1) ?_) (SB.sum _ fun n hn =>
    SB.const_mul (SB.sum _ fun l hl => SB.const_mul (hg l ?_) _) _)) _
  · simp only [Finset.mem_range] at hj; omega
  · exact (idx_le hj hn hl).1

lemma FT_hfunw (w : ℕ → ℝ) {σ : ℝ} (hσ : 0 < σ) {N : ℕ} (hN : (2 * N + 1) * σ ≤ 1) :
    FT σ (hfunw w N σ) (Pexpw w N) := by
  have hg : ∀ m, m ≤ 2 * N → FT σ (gstep σ m) (fun z => z ^ m - 1) :=
    fun m hm => FT_gstep hσ ((step_le hσ hm).trans hN)
  unfold hfunw Pexpw
  refine FT.sum _ fun j hj => FT.const_mul (FT.sub (hg (j + 1) ?_) (FT.sum _ fun n hn =>
    FT.const_mul (FT.sum _ fun l hl => FT.const_mul (hg l ?_) _) _)) _
  · simp only [Finset.mem_range] at hj; omega
  · exact (idx_le hj hn hl).1

lemma Pexpw_eq_QNw (w : ℕ → ℝ) (N : ℕ) (z : ℂ) : Pexpw w N z = QNw w N z := by
  unfold Pexpw QNw
  refine Finset.sum_congr rfl fun j _ => ?_
  have hP : ∑ n ∈ range (2 * N + 1), (((n + j).choose j : ℝ) : ℂ) *
      ∑ l ∈ range (n + 1), (((n.choose l : ℝ) * (-1) ^ l : ℝ) : ℂ) * (z ^ l - 1) = Pj j N z - 1 := by
    simp only [binom_expand_sub]
    simp only [mul_sub, Finset.sum_sub_distrib, sum_choose_zero_pow]
    unfold Pj
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [show -(z - 1) = 1 - z by ring]; push_cast; ring
  rw [hP]
  have hj : ((j:ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  push_cast
  first | (field_simp; ring) | field_simp

/-- `k 𝓗(k) = φ̂(θ) Q(e^{iθ}) (−i/2)` -/
lemma k_Hh_hfunw (w : ℕ → ℝ) {σ : ℝ} (hσ : 0 < σ) {N : ℕ} (hN : (2 * N + 1) * σ ≤ 1) {k : ℝ} (hk : k ≠ 0) :
    (k : ℂ) * Hh (hfunw w N σ) k =
      phat (2 * k * σ) * QNw w N (cexp (I * (2 * k * σ : ℝ))) * (-I / 2) := by
  have h := (FT_hfunw w hσ hN).2 k hk
  rw [Pexpw_eq_QNw] at h
  rw [← h]
  linear_combination (↑k * Hh (hfunw w N σ) k) * I_sq


lemma Scoefw_le (w : ℕ → ℝ) (hw : ∀ j, |w j| ≤ 1) (N : ℕ) : Scoefw w N ≤ 2 ^ (8 * N) := by
  refine le_trans ?_ (Scoef_le N)
  unfold Scoefw Scoef
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [abs_div, abs_div, abs_one, abs_of_pos (by positivity : (0:ℝ) < (j:ℝ) + 1)]
  exact div_le_div_of_nonneg_right (hw j) (by positivity)

end PaperVerify.IM1

#print axioms PaperVerify.IM1.QNw_approx
#print axioms PaperVerify.IM1.k_Hh_hfunw
#print axioms PaperVerify.IM1.Scoefw_le
