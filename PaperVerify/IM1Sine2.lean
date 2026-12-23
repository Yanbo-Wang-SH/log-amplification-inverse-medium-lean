import PaperVerify.IM1Sine

/-!
# lem:onesided(i)：正弦和对 `dk/k` 的积分下界

取 `θ = k/(16K)`（论文的 `θ₀ = 1/16`）。若 `1 ≤ N ≤ K`，则
`∫₁ᴷ S_N(k/(16K)) dk/k ≥ (1/4) log N − 41/16`；
对满足 `f(k) ≥ S_N(θ) − 7θ` 的连续函数 `f`，`∫₁ᴷ f(k) dk/k ≥ (1/4) log N − 3`。
-/

open Real Set MeasureTheory intervalIntegral

namespace PaperVerify.IM1

lemma SN_ge_quarter {N : ℕ} {θ : ℝ} (h1 : 1 ≤ N * θ) (h2 : θ ≤ 1 / 16) : 1 / 4 ≤ SN N θ := by
  have hθ : 0 < θ := by
    by_contra h; push_neg at h
    have : (N:ℝ) * θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N) h
    linarith
  have e : ((N:ℝ) + 1 / 2) * θ = N * θ + θ / 2 := by ring
  have hS := Si_large (x := ((N:ℝ) + 1 / 2) * θ) (by rw [e]; linarith)
  have hd := SN_sub_Si N hθ (by linarith)
  have hsq : θ ^ 2 ≤ θ / 16 := by nlinarith
  have := (abs_le.1 hd).1
  linarith [hS.1]

lemma SN_div_ge {N : ℕ} {K k : ℝ} (hK : 0 < K) (hk : 0 < k) :
    -(N / (16 * K)) ≤ SN N (k / (16 * K)) / k := by
  have h := abs_SN_le_lin N (k / (16 * K))
  rw [abs_of_pos (by positivity : 0 < k / (16 * K))] at h
  have h' := (abs_le.1 h).1
  rw [le_div_iff₀ hk]
  have : (N:ℝ) * (k / (16 * K)) = N / (16 * K) * k := by ring
  linarith

lemma SN_div_cont (N : ℕ) (K : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun k => SN N (k / (16 * K)) / k) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hab]
  exact ((continuous_SN N).comp (continuous_id.div_const _)).continuousOn.div continuousOn_id
    fun x hx => (ha.trans_le hx.1).ne'

lemma log_sixteen : Real.log 16 = 4 * Real.log 2 := by
  rw [show (16:ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num

lemma int_SN_lower {N : ℕ} (hN : 1 ≤ N) {K : ℝ} (hNK : (N:ℝ) ≤ K) :
    (1 / 4) * Real.log N - 41 / 16 ≤ ∫ k in (1:ℝ)..K, SN N (k / (16 * K)) / k := by
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hK1 : 1 ≤ K := hN1.trans hNK
  have hK0 : 0 < K := by linarith
  have hl2 := Real.log_two_lt_d9
  have triv : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      -(N / (16 * K)) * (b - a) ≤ ∫ k in a..b, SN N (k / (16 * K)) / k := by
    intro a b ha hab
    have := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => -((N:ℝ) / (16 * K)))
      (g := fun k => SN N (k / (16 * K)) / k) hab intervalIntegrable_const
      (SN_div_cont N K (by linarith) hab)
      (fun k hk => SN_div_ge (N := N) hK0 (by linarith [hk.1]))
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  rcases le_or_gt (N:ℝ) 16 with h16 | h16
  · have h := triv 1 K le_rfl hK1
    have hlogN : Real.log N ≤ 4 * Real.log 2 := by
      rw [← log_sixteen]; exact Real.log_le_log (by linarith) h16
    have : N / (16 * K) * (K - 1) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]; nlinarith
    linarith
  · have hN0 : (0:ℝ) < N := by linarith
    obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 16 * K / N := ⟨_, rfl⟩
    have hb1 : 1 ≤ b := by rw [hb, le_div_iff₀ hN0]; linarith
    have hbK : b ≤ K := by rw [hb, div_le_iff₀ hN0]; nlinarith
    have hb0 : 0 < b := by linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals (SN_div_cont N K one_pos hb1)
      (SN_div_cont N K hb0 hbK)]
    have h1 := triv 1 b le_rfl hb1
    have h1' : N / (16 * K) * (b - 1) ≤ 1 := by
      have e : N / (16 * K) * b = 1 := by rw [hb]; field_simp
      have : 0 ≤ (N:ℝ) / (16 * K) := by positivity
      nlinarith
    have h2 : ∫ k in b..K, (1 / 4) * k⁻¹ ≤ ∫ k in b..K, SN N (k / (16 * K)) / k := by
      refine intervalIntegral.integral_mono_on hbK ?_ (SN_div_cont N K hb0 hbK) fun k hk => ?_
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hbK]
        exact continuousOn_const.mul (continuousOn_id.inv₀ fun x hx => (hb0.trans_le hx.1).ne')
      · have hk0 : 0 < k := hb0.trans_le hk.1
        have hkb : 16 * K ≤ k * N := by
          have := hk.1; rw [hb, div_le_iff₀ hN0] at this; exact this
        have hq : 1 / 4 ≤ SN N (k / (16 * K)) := SN_ge_quarter
          (by rw [mul_div_assoc', le_div_iff₀ (by positivity)]; linarith)
          (by rw [div_le_iff₀ (by positivity)]; linarith [hk.2])
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hq (inv_nonneg.2 hk0.le)
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hb0 hK0] at h2
    have hKb : K / b = N / 16 := by
      rw [hb]; field_simp
    rw [hKb, Real.log_div (by positivity) (by norm_num), log_sixteen] at h2
    linarith

/-- lem:onesided(i) 的积分下界（`k` 变量形式）。 -/
lemma int_lower {N : ℕ} (hN : 1 ≤ N) {K : ℝ} (hNK : (N:ℝ) ≤ K) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 1 K))
    (hlow : ∀ k ∈ Icc 1 K, SN N (k / (16 * K)) - 7 * (k / (16 * K)) ≤ f k) :
    (1 / 4) * Real.log N - 3 ≤ ∫ k in (1:ℝ)..K, f k / k := by
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hK1 : 1 ≤ K := hN1.trans hNK
  have hK0 : 0 < K := by linarith
  have hA := int_SN_lower hN hNK
  have hg : IntervalIntegrable (fun k => SN N (k / (16 * K)) / k - 7 / (16 * K)) volume 1 K :=
    (SN_div_cont N K one_pos hK1).sub intervalIntegrable_const
  have hfi : IntervalIntegrable (fun k => f k / k) volume 1 K := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hK1]
    exact hf.div continuousOn_id fun x hx => (one_pos.trans_le hx.1).ne'
  have hm := intervalIntegral.integral_mono_on hK1 hg hfi fun k hk => by
    have hk0 : 0 < k := one_pos.trans_le hk.1
    have := hlow k hk
    rw [le_div_iff₀ hk0]
    have e : (SN N (k / (16 * K)) / k - 7 / (16 * K)) * k =
        SN N (k / (16 * K)) - 7 * (k / (16 * K)) := by
      rw [sub_mul, div_mul_cancel₀ _ hk0.ne']; ring
    rw [e]; exact this
  rw [intervalIntegral.integral_sub (SN_div_cont N K one_pos hK1) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hm
  have : (K - 1) * (7 / (16 * K)) ≤ 7 / 16 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  linarith

end PaperVerify.IM1

#print axioms PaperVerify.IM1.int_lower
