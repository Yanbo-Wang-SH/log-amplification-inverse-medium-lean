import PaperVerify.IM1Fej2
import PaperVerify.IM1Lower4

/-!
# lem:onesided(ii)

取 Fejér 权 `w = ω`（`fejW`），`h = hfunw ω N σ₀`，`σ₀ = 1/(32K)`，`θ = 2kσ₀ = k/(16K)`：
* `kHw_props`：`|k𝓗| ≤ (N+1)|θ|`，`|k𝓗| ≤ 1 + |θ|·N2^{N+1}/64^N`，`|Re(k𝓗) − F_N(θ)| ≤ 3|θ|`；
* `int_F_logN`：`|∫₁ᴷ F_N(k/(16K)) dk/k − log N| ≤ 9`（`N ≥ 16` 时在 `θ = 1/N` 处分段，用 eq:FNasymp）；
* `onesided_ii`：论文的 (ii)，常数 `θ₁ = 1/8`，eq:unitbound 为 `1 + 2·2^{−N}`，
  eq:smallfreq 为 `N|k|/K`，eq:logN 的常数为 10。
与论文的差别：论文还写了 `𝓗(0) > 0`；后文只用到 `|𝓗(0)| ≤ CN/K`，这里只证后者。
-/

open Real Set MeasureTheory intervalIntegral Complex Finset Filter Topology
open scoped Interval

namespace PaperVerify.IM1

lemma continuous_fejG (N : ℕ) : Continuous (fejG N) :=
  continuous_iff_continuousAt.2 fun θ => (hasDerivAt_G N θ).continuousAt

lemma kHw_props {N : ℕ} {σ : ℝ} (hσ : 0 < σ) (hN : (2 * N + 1) * σ ≤ 1) {k : ℝ} (hk : k ≠ 0)
    (hθ : |2 * k * σ| ≤ 1 / 16) :
    ‖(k : ℂ) * Hh (hfunw (fejW N) N σ) k‖ ≤ (N + 1) * |2 * k * σ| ∧
      ‖(k : ℂ) * Hh (hfunw (fejW N) N σ) k‖ ≤
        1 + |2 * k * σ| * ((N * 2 ^ (N + 1)) / 64 ^ N) ∧
      |((k : ℂ) * Hh (hfunw (fejW N) N σ) k).re - 2 / π * fejG N (2 * k * σ)| ≤
        3 * |2 * k * σ| := by
  rw [k_Hh_hfunw (fejW N) hσ hN hk, mul_assoc]
  set θ := 2 * k * σ with hθdef
  set W := QNw (fejW N) N (cexp (I * θ)) * (-I / 2) with hWdef
  have hW := QNw_approx' (fejW N) (fejW_le N) N hθ
  rw [← hWdef, FNw_fej] at hW
  have hr1 : (N:ℝ) * 2 ^ (N + 1) / 64 ^ N ≤ 1 := by
    rw [div_le_one (by positivity)]; exact nat_two_pow_le N
  have hr0 : 0 ≤ (N:ℝ) * 2 ^ (N + 1) / 64 ^ N := by positivity
  have hθ0 := abs_nonneg θ
  have hWF : ‖W - ((2 / π * fejG N θ : ℝ) : ℂ)‖ ≤ |θ| :=
    hW.trans (mul_le_of_le_one_right hθ0 hr1)
  have hF1 := FN_bound N (θ := θ) (by linarith [Real.pi_gt_three])
  have hFl := FN_lin N θ
  have hWn : ‖W‖ ≤ |2 / π * fejG N θ| + ‖W - ((2 / π * fejG N θ : ℝ) : ℂ)‖ := by
    calc ‖W‖ = ‖((2 / π * fejG N θ : ℝ) : ℂ) + (W - ((2 / π * fejG N θ : ℝ) : ℂ))‖ := by ring_nf
      _ ≤ _ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [Complex.norm_real, Real.norm_eq_abs]
  have hP := norm_phat_le θ
  have hP1 := norm_phat_sub_one θ
  have hPW : ‖phat θ * W‖ ≤ ‖W‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hP
  refine ⟨?_, ?_, ?_⟩
  · calc ‖phat θ * W‖ ≤ ‖W‖ := hPW
      _ ≤ N * |θ| + |θ| := by linarith
      _ = (N + 1) * |θ| := by ring
  · calc ‖phat θ * W‖ ≤ ‖W‖ := hPW
      _ ≤ 1 + |θ| * ((N * 2 ^ (N + 1)) / 64 ^ N) := by linarith
  · have e : phat θ * W = W + (phat θ - 1) * W := by ring
    rw [e, Complex.add_re]
    have h2 : |((phat θ - 1) * W).re| ≤ |θ| * 2 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul]
      exact mul_le_mul hP1 (by linarith) (norm_nonneg _) hθ0
    have h3 : |W.re - 2 / π * fejG N θ| ≤ |θ| := by
      have := Complex.abs_re_le_norm (W - ((2 / π * fejG N θ : ℝ) : ℂ))
      rw [Complex.sub_re, Complex.ofReal_re] at this
      linarith
    rw [show W.re + ((phat θ - 1) * W).re - 2 / π * fejG N θ =
      (W.re - 2 / π * fejG N θ) + ((phat θ - 1) * W).re by ring]
    calc _ ≤ |W.re - 2 / π * fejG N θ| + |((phat θ - 1) * W).re| := by
          simpa [Real.norm_eq_abs] using norm_add_le (W.re - 2 / π * fejG N θ) ((phat θ - 1) * W).re
      _ ≤ |θ| + |θ| * 2 := add_le_add h3 h2
      _ = 3 * |θ| := by ring

/-- `∫_a^b (k²)⁻¹ = 1/a − 1/b`（`1 ≤ a ≤ b`） -/
lemma int_inv_sq_ab {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ k in a..b, (k ^ 2)⁻¹ = 1 / a - 1 / b := by
  have hc : ∀ c, 1 ≤ c → ContinuousOn (fun k : ℝ => (k ^ 2)⁻¹) (uIcc 1 c) := fun c hc =>
    (continuousOn_id.pow 2).inv₀ fun k hk => by
      rw [Set.uIcc_of_le hc] at hk
      exact pow_ne_zero 2 (ne_of_gt (show (0:ℝ) < id k by simp only [id]; linarith [hk.1]))
  have e := intervalIntegral.integral_interval_sub_left (μ := volume)
    (hc b (ha.trans hab)).intervalIntegrable (hc a ha).intervalIntegrable
  rw [← e, integral_inv_sq (ha.trans hab), integral_inv_sq ha]
  ring

/-- eq:logN 的纯 `F_N` 部分 -/
lemma int_F_logN {K : ℝ} {N : ℕ} (hK : 2 ≤ K) (hN2 : 2 ≤ N) (hNK : (N:ℝ) ≤ K) :
    |(∫ k in (1:ℝ)..K, 2 / π * fejG N (k / (16 * K)) / k) - Real.log N| ≤ 9 := by
  have hK0 : 0 < K := by linarith
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_lt_d2
  have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog16 : Real.log 16 < 3 := by
    have : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16:ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    rw [this]; have := Real.log_two_lt_d9; linarith
  set g : ℝ → ℝ := fun k => 2 / π * fejG N (k / (16 * K)) / k with hg
  have hcF : Continuous fun k : ℝ => 2 / π * fejG N (k / (16 * K)) :=
    continuous_const.mul ((continuous_fejG N).comp (continuous_id.div_const _))
  have hgc : ∀ a b : ℝ, 1 ≤ a → a ≤ b → IntervalIntegrable g volume a b := fun a b ha hab =>
    (hcF.continuousOn.div continuousOn_id fun k hk => by
      rw [Set.uIcc_of_le hab] at hk; simp only [id]; linarith [hk.1]).intervalIntegrable
  -- 线性界 `|g(k)| ≤ N/(16K)`
  have hlin : ∀ k, 1 ≤ k → ‖g k‖ ≤ N / (16 * K) := fun k hk => by
    have hk0 : 0 < k := by linarith
    have := FN_lin N (k / (16 * K))
    rw [abs_of_pos (by positivity : 0 < k / (16 * K))] at this
    simp only [hg, Real.norm_eq_abs, abs_div, abs_of_pos hk0]
    rw [div_le_iff₀ hk0]
    calc |2 / π * fejG N (k / (16 * K))| ≤ N * (k / (16 * K)) := this
      _ = N / (16 * K) * k := by ring
  have hlinI : ∀ a b, 1 ≤ a → a ≤ b → |∫ k in a..b, g k| ≤ N / (16 * K) * (b - a) := by
    intro a b ha hab
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (f := g)
      (C := N / (16 * K)) fun k hk => by
        rw [Set.uIoc_of_le hab] at hk; exact hlin k (ha.trans hk.1.le)
    rw [Real.norm_eq_abs] at this
    rwa [abs_of_nonneg (sub_nonneg.2 hab)] at this
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg (by linarith [(show (2:ℝ) ≤ N by exact_mod_cast hN2)])
  by_cases h16 : (16:ℝ) ≤ N
  · set k1 := 16 * K / N with hk1
    have hk11 : 1 ≤ k1 := by rw [hk1, le_div_iff₀ hN0]; linarith
    have hk1K : k1 ≤ K := by rw [hk1, div_le_iff₀ hN0]; nlinarith
    rw [← intervalIntegral.integral_add_adjacent_intervals (hgc 1 k1 le_rfl hk11)
      (hgc k1 K hk11 hk1K)]
    -- 第一段
    have hA := hlinI 1 k1 le_rfl hk11
    have hA' : N / (16 * K) * (k1 - 1) ≤ 1 := by
      have : N / (16 * K) * k1 = 1 := by rw [hk1]; field_simp
      have : 0 ≤ (N:ℝ) / (16 * K) := by positivity
      nlinarith
    -- 第二段
    have h0 : (0:ℝ) ∉ uIcc k1 K := by rw [Set.uIcc_of_le hk1K]; intro h; linarith [h.1]
    have hone : ∫ k in k1..K, (1:ℝ) / k = Real.log N - Real.log 16 := by
      rw [integral_one_div h0, hk1, div_div_eq_mul_div,
        show K * N / (16 * K) = N / 16 by field_simp, Real.log_div (by positivity) (by norm_num)]
    have hc1 : ContinuousOn (fun k : ℝ => (1:ℝ) / k) (uIcc k1 K) :=
      continuousOn_const.div continuousOn_id fun k hk h => h0 (h ▸ hk)
    set c2 := 16 * K * π / ((N:ℝ) + 1) with hc2
    have hb : ∀ k ∈ Ι k1 K, ‖g k - 1 / k‖ ≤ 1 / (16 * K * π) + c2 * (k ^ 2)⁻¹ := by
      intro k hk
      rw [Set.uIoc_of_le hk1K] at hk
      have hk0 : 0 < k := by linarith [hk.1, hk11]
      have hθ0 : 0 < k / (16 * K) := by positivity
      have hθπ : k / (16 * K) ≤ π := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : k ≤ K := hk.2
        have h2 : (1:ℝ) ≤ 16 * π := by linarith [Real.pi_gt_three]
        nlinarith
      have ha := FN_asymp N hθ0 hθπ
      have e : g k - 1 / k = (2 / π * fejG N (k / (16 * K)) - (1 - k / (16 * K) / π)) / k -
          1 / (16 * K * π) := by
        simp only [hg]; field_simp; ring
      rw [e, Real.norm_eq_abs]
      have e2 : π / (((N:ℝ) + 1) * (k / (16 * K))) / k = c2 * (k ^ 2)⁻¹ := by
        rw [hc2]; field_simp
      calc |(2 / π * fejG N (k / (16 * K)) - (1 - k / (16 * K) / π)) / k - 1 / (16 * K * π)|
          ≤ |(2 / π * fejG N (k / (16 * K)) - (1 - k / (16 * K) / π)) / k| +
            |1 / (16 * K * π)| := abs_sub _ _
        _ ≤ π / (((N:ℝ) + 1) * (k / (16 * K))) / k + 1 / (16 * K * π) := by
            rw [abs_div, abs_of_pos hk0, abs_of_pos (by positivity : (0:ℝ) < 1 / (16 * K * π))]
            exact add_le_add (div_le_div_of_nonneg_right ha hk0.le) le_rfl
        _ = _ := by rw [e2]; ring
    have hbc : ContinuousOn (fun k : ℝ => 1 / (16 * K * π) + c2 * (k ^ 2)⁻¹) (uIcc k1 K) :=
      continuousOn_const.add (continuousOn_const.mul ((continuousOn_id.pow 2).inv₀
        fun k hk => pow_ne_zero 2 fun h => h0 (h ▸ hk)))
    have hB := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hk1K
      (Filter.Eventually.of_forall fun k hk => hb k (by rwa [Set.uIoc_of_le hk1K]))
      hbc.intervalIntegrable
    have hI2 : IntervalIntegrable (fun t : ℝ => c2 * (t ^ 2)⁻¹) volume k1 K :=
      (continuousOn_const.mul ((continuousOn_id.pow 2).inv₀
        fun k hk => pow_ne_zero 2 fun h => h0 (h ▸ hk))).intervalIntegrable
    have hint : ∫ t in k1..K, (1 / (16 * K * π) + c2 * (t ^ 2)⁻¹) =
        (K - k1) * (1 / (16 * K * π)) + c2 * (1 / k1 - 1 / K) := by
      rw [intervalIntegral.integral_add (f := fun _ => 1 / (16 * K * π))
        (g := fun t => c2 * (t ^ 2)⁻¹) intervalIntegrable_const hI2,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        int_inv_sq_ab hk11 hk1K, smul_eq_mul]
    rw [intervalIntegral.integral_sub (hgc k1 K hk11 hk1K) hc1.intervalIntegrable, hone, hint,
      Real.norm_eq_abs] at hB
    have hB1 : (K - k1) * (1 / (16 * K * π)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      have := mul_le_mul_of_nonneg_left
        (show (1:ℝ) ≤ 16 * π by linarith [Real.pi_gt_three]) hK0.le
      linarith
    have hB2 : c2 * (1 / k1 - 1 / K) ≤ π := by
      have : c2 * (1 / k1) ≤ π := by
        rw [hc2, hk1]
        rw [show 16 * K * π / ((N:ℝ) + 1) * (1 / (16 * K / N)) = π * (N / ((N:ℝ) + 1)) by
          field_simp]
        have : (N:ℝ) / ((N:ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        nlinarith
      have : 0 ≤ c2 * (1 / K) := by positivity
      nlinarith
    have hl16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
    rw [abs_le] at hA hB ⊢
    constructor <;> linarith [hA.1, hA.2, hB.1, hB.2]
  · push_neg at h16
    have hA := hlinI 1 K (by linarith) (by linarith)
    have hA' : N / (16 * K) * (K - 1) ≤ 1 := by
      have : (N:ℝ) / (16 * K) ≤ 1 / K := by
        rw [div_le_div_iff₀ (by positivity) hK0]; nlinarith
      have : 1 / K * (K - 1) ≤ 1 := by
        rw [one_div_mul_eq_div, div_le_one hK0]; linarith
      have h3 : 0 ≤ K - 1 := by linarith
      nlinarith
    have hlogN : Real.log N ≤ Real.log 16 := Real.log_le_log hN0 h16.le
    rw [abs_le] at hA ⊢
    constructor <;> linarith [hA.1, hA.2]

/-- **lem:onesided(ii)** -/
theorem onesided_ii (s : ℕ) : ∃ A : ℝ, 0 < A ∧ ∀ K : ℝ, 2 ≤ K → ∀ N : ℕ, 2 ≤ N → (N:ℝ) ≤ K →
    ∃ h : ℝ → ℝ, ContDiff ℝ s h ∧
      (∀ t, t ≤ 0 ∨ N / (8 * K) ≤ t → h t = 0) ∧
      (∀ r ≤ s, ∀ t, |iteratedDeriv r h t| ≤ K ^ s * Real.exp (A * N)) ∧
      (∫ t in (0:ℝ)..1, |h t|) ≤ Real.exp (A * N) / K ∧
      ‖Hh h 0‖ ≤ N / K ∧
      (∀ k : ℝ, |k| ≤ K → ‖(k : ℂ) * Hh h k‖ ≤ 1 + 2 * (1 / 2) ^ N) ∧
      (∀ k : ℝ, |k| ≤ K → ‖(k : ℂ) * Hh h k‖ ≤ N * |k| / K) ∧
      |(∫ k in (1:ℝ)..K, ((k : ℂ) * Hh h k).re / k) - Real.log N| ≤ 10 := by
  obtain ⟨B, hB1, hB⟩ := Phi_deriv_bound s
  have h32 : (1:ℝ) ≤ 32 ^ s := one_le_pow₀ (by norm_num)
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (2 * B * 32 ^ s) := ⟨_, rfl⟩
  have hBL : 2 * B * 32 ^ s = Real.exp L := by rw [hL, Real.exp_log (by positivity)]
  have hL0 : 0 ≤ L := by rw [hL]; exact Real.log_nonneg (by nlinarith)
  refine ⟨7 + L, by linarith, fun K hK N hN hNK => ?_⟩
  have hK0 : 0 < K := by linarith
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = 1 / (32 * K) := ⟨_, rfl⟩
  have hσ : 0 < σ := by rw [hσdef]; positivity
  have hσinv : σ⁻¹ = 32 * K := by rw [hσdef, one_div, inv_inv]
  have hb : (2 * N + 1) * σ ≤ 1 := by
    rw [hσdef, mul_one_div, div_le_one (by positivity)]; nlinarith
  have hb8 : (2 * N + 1) * σ ≤ N / (8 * K) := by
    rw [hσdef, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hθk : ∀ k : ℝ, |k| ≤ K → |2 * k * σ| ≤ 1 / 16 := by
    intro k hk
    rw [abs_mul, abs_mul, abs_of_pos hσ, abs_two, hσdef,
      show 2 * |k| * (1 / (32 * K)) = |k| / (16 * K) by ring, div_le_iff₀ (by positivity)]
    linarith
  have hSB := SB_hfunw (fejW N) hB hσ N
  have hS := Scoefw_le (fejW N) (fejW_le N) N
  have hS0 : 0 ≤ Scoefw (fejW N) N := by unfold Scoefw; positivity
  have hcont : Continuous (hfunw (fejW N) N σ) := hSB.cd.continuous
  have hcH : Continuous (Hh (hfunw (fejW N) N σ)) := continuous_Hh hcont
  have hexp : (2:ℝ) ^ (8 * N) * (2 * B * 32 ^ s) ≤ Real.exp ((6 + L) * N) := by
    have h1 := two_pow_le_exp N
    have h2 : 2 * B * 32 ^ s ≤ Real.exp (L * N) := by
      rw [hBL]; exact Real.exp_le_exp.2 (by nlinarith)
    calc (2:ℝ) ^ (8 * N) * (2 * B * 32 ^ s) ≤ Real.exp (6 * N) * Real.exp (L * N) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = Real.exp ((6 + L) * N) := by rw [← Real.exp_add]; ring_nf
  have hsup : ∀ t, |hfunw (fejW N) N σ t| ≤ Scoefw (fejW N) N * (2 * B) := by
    intro t
    have h1 : |iteratedDeriv 0 (hfunw (fejW N) N σ) t| ≤ Scoefw (fejW N) N * (2 * B * σ⁻¹ ^ 0) :=
      hSB.der 0 (Nat.zero_le _) t
    rwa [iteratedDeriv_zero, pow_zero, mul_one] at h1
  refine ⟨hfunw (fejW N) N σ, hSB.cd, fun t ht => hSB.zero t ?_, fun r hr t => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases ht with h | h
    · exact Or.inl h
    · exact Or.inr (hb8.trans h)
  · -- `C^s` 界
    have h1 : |iteratedDeriv r (hfunw (fejW N) N σ) t| ≤ Scoefw (fejW N) N * (2 * B * σ⁻¹ ^ r) := hSB.der r hr t
    rw [hσinv] at h1
    have hpow : (32 * K) ^ r ≤ 32 ^ s * K ^ s := by
      calc (32 * K) ^ r ≤ (32 * K) ^ s := pow_le_pow_right₀ (by linarith) hr
        _ = 32 ^ s * K ^ s := mul_pow _ _ _
    have hKs : 0 ≤ 32 ^ s * K ^ s := by positivity
    have hM : 2 * B * (32 * K) ^ r ≤ 2 * B * (32 ^ s * K ^ s) :=
      mul_le_mul_of_nonneg_left hpow (by linarith)
    calc |iteratedDeriv r (hfunw (fejW N) N σ) t| ≤ Scoefw (fejW N) N * (2 * B * (32 * K) ^ r) := h1
      _ ≤ Scoefw (fejW N) N * (2 * B * (32 ^ s * K ^ s)) := mul_le_mul_of_nonneg_left hM hS0
      _ ≤ 2 ^ (8 * N) * (2 * B * (32 ^ s * K ^ s)) :=
          mul_le_mul_of_nonneg_right hS (by nlinarith)
      _ = K ^ s * (2 ^ (8 * N) * (2 * B * 32 ^ s)) := by ring
      _ ≤ K ^ s * Real.exp ((6 + L) * N) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ K ^ s * Real.exp ((7 + L) * N) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by positivity)
  · -- `L¹` 界
    have hb0 : 0 ≤ (2 * N + 1) * σ := by positivity
    have hca : Continuous fun t => |hfunw (fejW N) N σ t| := hcont.abs
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := (2 * N + 1) * σ)
      (hca.intervalIntegrable _ _) (hca.intervalIntegrable _ _)]
    have hz : ∫ t in ((2 * N + 1) * σ)..1, |hfunw (fejW N) N σ t| = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun t ht => ?_]
      · simp
      · rw [Set.uIcc_of_le hb] at ht
        show |hfunw (fejW N) N σ t| = 0
        rw [hSB.zero t (Or.inr ht.1), abs_zero]
    rw [hz, add_zero]
    have hm := intervalIntegral.integral_mono_on (μ := volume) (f := fun t => |hfunw (fejW N) N σ t|)
      (g := fun _ => Scoefw (fejW N) N * (2 * B)) hb0 (hca.intervalIntegrable _ _) intervalIntegrable_const
      fun t _ => hsup t
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
    refine hm.trans ?_
    have hX : Scoefw (fejW N) N * (2 * B) ≤ Real.exp ((6 + L) * N) := by
      calc Scoefw (fejW N) N * (2 * B) ≤ 2 ^ (8 * N) * (2 * B * 32 ^ s) := by
            have : 2 * B ≤ 2 * B * 32 ^ s := by nlinarith
            exact mul_le_mul hS this (by linarith) (by positivity)
        _ ≤ _ := hexp
    have hNe : (2 * N + 1 : ℝ) / 32 ≤ Real.exp N := by
      have := Real.add_one_le_exp (N:ℝ); linarith
    have e1 : (2 * N + 1) * σ * (Scoefw (fejW N) N * (2 * B)) =
        ((2 * N + 1 : ℝ) / 32 * (Scoefw (fejW N) N * (2 * B))) / K := by
      rw [hσdef]; first | (field_simp; ring) | field_simp
    rw [e1]
    apply div_le_div_of_nonneg_right _ hK0.le
    calc (2 * N + 1 : ℝ) / 32 * (Scoefw (fejW N) N * (2 * B)) ≤ Real.exp N * Real.exp ((6 + L) * N) :=
          mul_le_mul hNe hX (by nlinarith) (by positivity)
      _ = Real.exp ((7 + L) * N) := by rw [← Real.exp_add]; ring_nf
  · -- `|𝓗(0)| ≤ N/K`
    have htend : Tendsto (fun k => ‖Hh (hfunw (fejW N) N σ) k‖) (𝓝[>] 0) (𝓝 ‖Hh (hfunw (fejW N) N σ) 0‖) :=
      ((continuous_norm.comp hcH).tendsto 0).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto htend (eventually_of_mem (Ioo_mem_nhdsGT hK0) fun k hk => ?_)
    have hk0 : 0 < k := hk.1
    have hp := (kHw_props hσ hb hk0.ne' (hθk k (by rw [abs_of_pos hk0]; exact hk.2.le))).1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0.le,
      abs_of_pos (by positivity : 0 < 2 * k * σ)] at hp
    have h1 : ‖Hh (hfunw (fejW N) N σ) k‖ ≤ (N + 1) * (2 * σ) := by
      by_contra hc; push_neg at hc; nlinarith
    have e : (N + 1 : ℝ) * (2 * σ) * K = (N + 1) / 16 := by
      rw [hσdef]; first | (field_simp; ring) | field_simp
    have h2 : (N + 1 : ℝ) * (2 * σ) ≤ N / K := by
      rw [le_div_iff₀ hK0, e]; linarith
    linarith
  · -- eq:unitbound
    intro k hk
    rcases eq_or_ne k 0 with h0 | h0
    · rw [h0]; simp only [ofReal_zero, zero_mul, norm_zero]; positivity
    · have hp := (kHw_props hσ hb h0 (hθk k hk)).2.1
      refine hp.trans ?_
      have hr : (N:ℝ) * 2 ^ (N + 1) / 64 ^ N ≤ 2 * (1 / 2) ^ N := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : (N:ℝ) ≤ 2 ^ N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
        have h2 : (2:ℝ) * (1 / 2) ^ N * 64 ^ N = 2 * 32 ^ N := by
          rw [show (64:ℝ) = 2 * 32 by norm_num, mul_pow, ← mul_assoc, mul_assoc 2,
            ← mul_pow]; norm_num
        rw [h2]
        have h3 : (2:ℝ) ^ N * 2 ^ (N + 1) ≤ 2 * 32 ^ N := by
          rw [pow_succ, show (2:ℝ) ^ N * (2 ^ N * 2) = 2 * 4 ^ N by
            rw [show (4:ℝ) = 2 * 2 by norm_num, mul_pow]; ring]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
            (by norm_num)
        calc (N:ℝ) * 2 ^ (N + 1) ≤ 2 ^ N * 2 ^ (N + 1) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ ≤ _ := h3
      have hθ1 : |2 * k * σ| ≤ 1 := by linarith [hθk k hk]
      have : |2 * k * σ| * ((N:ℝ) * 2 ^ (N + 1) / 64 ^ N) ≤ 2 * (1 / 2) ^ N :=
        (mul_le_of_le_one_left (by positivity) hθ1).trans hr
      linarith
  · -- eq:smallfreq
    intro k hk
    rcases eq_or_ne k 0 with h0 | h0
    · rw [h0]; simp only [ofReal_zero, zero_mul, norm_zero, abs_zero, mul_zero, zero_div, le_refl]
    · have hp := (kHw_props hσ hb h0 (hθk k hk)).1
      have e : ((N:ℝ) + 1) * |2 * k * σ| = ((N:ℝ) + 1) * |k| / (16 * K) := by
        rw [abs_mul, abs_mul, abs_two, abs_of_pos hσ, hσdef]
        first | (field_simp; ring) | field_simp
      rw [e] at hp
      refine hp.trans ?_
      rw [div_le_div_iff₀ (by positivity) hK0]
      have h15 : (0:ℝ) ≤ 15 * N - 1 := by linarith
      have := mul_nonneg (mul_nonneg (abs_nonneg k) hK0.le) h15
      nlinarith
  · -- eq:logN
    have hF := int_F_logN hK hN hNK
    have hcRe : Continuous fun k : ℝ => ((k : ℂ) * Hh (hfunw (fejW N) N σ) k).re :=
      Complex.continuous_re.comp (continuous_ofReal.mul hcH)
    have hcF : Continuous fun k : ℝ => 2 / π * fejG N (k / (16 * K)) :=
      continuous_const.mul ((continuous_fejG N).comp (continuous_id.div_const _))
    have hne : ∀ k ∈ uIcc (1:ℝ) K, k ≠ 0 := fun k hk => by
      rw [Set.uIcc_of_le (by linarith)] at hk; linarith [hk.1]
    have hI1 : IntervalIntegrable (fun k : ℝ => ((k : ℂ) * Hh (hfunw (fejW N) N σ) k).re / k)
        volume 1 K := (hcRe.continuousOn.div continuousOn_id hne).intervalIntegrable
    have hI2 : IntervalIntegrable (fun k : ℝ => 2 / π * fejG N (k / (16 * K)) / k) volume 1 K :=
      (hcF.continuousOn.div continuousOn_id hne).intervalIntegrable
    have hd : |(∫ k in (1:ℝ)..K, ((k : ℂ) * Hh (hfunw (fejW N) N σ) k).re / k) -
        ∫ k in (1:ℝ)..K, 2 / π * fejG N (k / (16 * K)) / k| ≤ 1 := by
      rw [← intervalIntegral.integral_sub hI1 hI2]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1) (b := K)
        (f := fun k => ((k : ℂ) * Hh (hfunw (fejW N) N σ) k).re / k -
          2 / π * fejG N (k / (16 * K)) / k) (C := 3 / (16 * K)) fun k hk => by
          rw [Set.uIoc_of_le (by linarith)] at hk
          have hk0 : 0 < k := by linarith [hk.1]
          have hp := (kHw_props hσ hb hk0.ne'
            (hθk k (by rw [abs_of_pos hk0]; exact hk.2))).2.2
          have e : 2 * k * σ = k / (16 * K) := by
            rw [hσdef]; first | (field_simp; ring) | field_simp
          rw [e, abs_of_pos (by positivity : 0 < k / (16 * K))] at hp
          rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hk0, div_le_iff₀ hk0]
          calc _ ≤ 3 * (k / (16 * K)) := hp
            _ = 3 / (16 * K) * k := by ring
      rw [Real.norm_eq_abs] at this
      rw [abs_of_nonneg (sub_nonneg.2 (by linarith : (1:ℝ) ≤ K))] at this
      refine this.trans ?_
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]; linarith
    have := abs_sub_le (∫ k in (1:ℝ)..K, ((k : ℂ) * Hh (hfunw (fejW N) N σ) k).re / k)
      (∫ k in (1:ℝ)..K, 2 / π * fejG N (k / (16 * K)) / k) (Real.log N)
    linarith

end PaperVerify.IM1

#print axioms PaperVerify.IM1.int_F_logN
#print axioms PaperVerify.IM1.onesided_ii
