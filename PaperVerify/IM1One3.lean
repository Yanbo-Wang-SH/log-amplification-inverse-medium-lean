import PaperVerify.IM1One2

/-!
# lem:onesided(i)

存在只依赖 `s` 的 `A > 0`，使得对 `K ≥ 2`、整数 `2 ≤ N ≤ K`，有实函数 `h ∈ C^s`，支集在
`(0, θ₁N/K)`（`θ₁ = 1/8`）内，且
`‖h‖_{C^s} ≤ K^s e^{AN}`，`‖h‖₁ ≤ K^{-1} e^{AN}`，`|𝓗(0)| ≤ N/K`，
`sup_{|k|≤K} |k𝓗(k)| ≤ 6`，`∫₁ᴷ Re(k𝓗(k)) dk/k ≥ (1/4) log N − 3`。
（论文中 `c = 1/4`，`C = 6`。）
-/

open Real Set MeasureTheory intervalIntegral Complex Filter Topology

namespace PaperVerify.IM1

/-- lem:onesided(i) -/
theorem onesided_i (s : ℕ) : ∃ A : ℝ, 0 < A ∧ ∀ K : ℝ, 2 ≤ K → ∀ N : ℕ, 2 ≤ N → (N:ℝ) ≤ K →
    ∃ h : ℝ → ℝ, ContDiff ℝ s h ∧
      (∀ t, t ≤ 0 ∨ N / (8 * K) ≤ t → h t = 0) ∧
      (∀ r ≤ s, ∀ t, |iteratedDeriv r h t| ≤ K ^ s * Real.exp (A * N)) ∧
      (∫ t in (0:ℝ)..1, |h t|) ≤ Real.exp (A * N) / K ∧
      ‖Hh h 0‖ ≤ N / K ∧
      (∀ k : ℝ, |k| ≤ K → ‖(k : ℂ) * Hh h k‖ ≤ 6) ∧
      (1 / 4) * Real.log N - 3 ≤ ∫ k in (1:ℝ)..K, ((k : ℂ) * Hh h k).re / k := by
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
  have hSB := SB_hfun hB hσ N
  have hS := Scoef_le N
  have hS0 : 0 ≤ Scoef N := by unfold Scoef; positivity
  have hcont : Continuous (hfun N σ) := hSB.cd.continuous
  have hcH : Continuous (Hh (hfun N σ)) := continuous_Hh hcont
  have hexp : (2:ℝ) ^ (8 * N) * (2 * B * 32 ^ s) ≤ Real.exp ((6 + L) * N) := by
    have h1 := two_pow_le_exp N
    have h2 : 2 * B * 32 ^ s ≤ Real.exp (L * N) := by
      rw [hBL]; exact Real.exp_le_exp.2 (by nlinarith)
    calc (2:ℝ) ^ (8 * N) * (2 * B * 32 ^ s) ≤ Real.exp (6 * N) * Real.exp (L * N) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = Real.exp ((6 + L) * N) := by rw [← Real.exp_add]; ring_nf
  have hsup : ∀ t, |hfun N σ t| ≤ Scoef N * (2 * B) := by
    intro t
    have h1 : |iteratedDeriv 0 (hfun N σ) t| ≤ Scoef N * (2 * B * σ⁻¹ ^ 0) :=
      hSB.der 0 (Nat.zero_le _) t
    rwa [iteratedDeriv_zero, pow_zero, mul_one] at h1
  refine ⟨hfun N σ, hSB.cd, fun t ht => hSB.zero t ?_, fun r hr t => ?_, ?_, ?_, ?_, ?_⟩
  · rcases ht with h | h
    · exact Or.inl h
    · exact Or.inr (hb8.trans h)
  · -- `C^s` 界
    have h1 : |iteratedDeriv r (hfun N σ) t| ≤ Scoef N * (2 * B * σ⁻¹ ^ r) := hSB.der r hr t
    rw [hσinv] at h1
    have hpow : (32 * K) ^ r ≤ 32 ^ s * K ^ s := by
      calc (32 * K) ^ r ≤ (32 * K) ^ s := pow_le_pow_right₀ (by linarith) hr
        _ = 32 ^ s * K ^ s := mul_pow _ _ _
    have hKs : 0 ≤ 32 ^ s * K ^ s := by positivity
    have hM : 2 * B * (32 * K) ^ r ≤ 2 * B * (32 ^ s * K ^ s) :=
      mul_le_mul_of_nonneg_left hpow (by linarith)
    calc |iteratedDeriv r (hfun N σ) t| ≤ Scoef N * (2 * B * (32 * K) ^ r) := h1
      _ ≤ Scoef N * (2 * B * (32 ^ s * K ^ s)) := mul_le_mul_of_nonneg_left hM hS0
      _ ≤ 2 ^ (8 * N) * (2 * B * (32 ^ s * K ^ s)) :=
          mul_le_mul_of_nonneg_right hS (by nlinarith)
      _ = K ^ s * (2 ^ (8 * N) * (2 * B * 32 ^ s)) := by ring
      _ ≤ K ^ s * Real.exp ((6 + L) * N) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ K ^ s * Real.exp ((7 + L) * N) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by positivity)
  · -- `L¹` 界
    have hb0 : 0 ≤ (2 * N + 1) * σ := by positivity
    have hca : Continuous fun t => |hfun N σ t| := hcont.abs
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := (2 * N + 1) * σ)
      (hca.intervalIntegrable _ _) (hca.intervalIntegrable _ _)]
    have hz : ∫ t in ((2 * N + 1) * σ)..1, |hfun N σ t| = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun t ht => ?_]
      · simp
      · rw [uIcc_of_le hb] at ht
        show |hfun N σ t| = 0
        rw [hSB.zero t (Or.inr ht.1), abs_zero]
    rw [hz, add_zero]
    have hm := intervalIntegral.integral_mono_on (μ := volume) (f := fun t => |hfun N σ t|)
      (g := fun _ => Scoef N * (2 * B)) hb0 (hca.intervalIntegrable _ _) intervalIntegrable_const
      fun t _ => hsup t
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
    refine hm.trans ?_
    have hX : Scoef N * (2 * B) ≤ Real.exp ((6 + L) * N) := by
      calc Scoef N * (2 * B) ≤ 2 ^ (8 * N) * (2 * B * 32 ^ s) := by
            have : 2 * B ≤ 2 * B * 32 ^ s := by nlinarith
            exact mul_le_mul hS this (by linarith) (by positivity)
        _ ≤ _ := hexp
    have hNe : (2 * N + 1 : ℝ) / 32 ≤ Real.exp N := by
      have := Real.add_one_le_exp (N:ℝ); linarith
    have e1 : (2 * N + 1) * σ * (Scoef N * (2 * B)) =
        ((2 * N + 1 : ℝ) / 32 * (Scoef N * (2 * B))) / K := by
      rw [hσdef]; first | (field_simp; ring) | field_simp
    rw [e1]
    apply div_le_div_of_nonneg_right _ hK0.le
    calc (2 * N + 1 : ℝ) / 32 * (Scoef N * (2 * B)) ≤ Real.exp N * Real.exp ((6 + L) * N) :=
          mul_le_mul hNe hX (by nlinarith) (by positivity)
      _ = Real.exp ((7 + L) * N) := by rw [← Real.exp_add]; ring_nf
  · -- `|𝓗(0)| ≤ N/K`
    have htend : Tendsto (fun k => ‖Hh (hfun N σ) k‖) (𝓝[>] 0) (𝓝 ‖Hh (hfun N σ) 0‖) :=
      ((continuous_norm.comp hcH).tendsto 0).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto htend (eventually_of_mem (Ioo_mem_nhdsGT hK0) fun k hk => ?_)
    have hk0 : 0 < k := hk.1
    have hp := (kH_props hσ hb hk0.ne' (hθk k (by rw [abs_of_pos hk0]; exact hk.2.le))).1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0.le,
      abs_of_pos (by positivity : 0 < 2 * k * σ)] at hp
    have h1 : ‖Hh (hfun N σ) k‖ ≤ (N + 1) * (2 * σ) := by
      by_contra hc; push_neg at hc; nlinarith
    have e : (N + 1 : ℝ) * (2 * σ) * K = (N + 1) / 16 := by
      rw [hσdef]; first | (field_simp; ring) | field_simp
    have h2 : (N + 1 : ℝ) * (2 * σ) ≤ N / K := by
      rw [le_div_iff₀ hK0, e]; linarith
    linarith
  · -- `|k𝓗(k)| ≤ 6`
    intro k hk
    rcases eq_or_ne k 0 with h0 | h0
    · rw [h0]; simp
    · exact (kH_props hσ hb h0 (hθk k hk)).2.1
  · -- 积分下界
    refine int_lower (by omega) hNK
      ((Complex.continuous_re.comp (continuous_ofReal.mul hcH)).continuousOn) fun k hk => ?_
    have hk0 : 0 < k := by linarith [hk.1]
    have hp := (kH_props hσ hb hk0.ne' (hθk k (by rw [abs_of_pos hk0]; exact hk.2))).2.2
    have e : 2 * k * σ = k / (16 * K) := by rw [hσdef]; first | (field_simp; ring) | field_simp
    rw [e, abs_of_pos (by positivity : 0 < k / (16 * K))] at hp
    exact hp

end PaperVerify.IM1

#print axioms PaperVerify.IM1.onesided_i
