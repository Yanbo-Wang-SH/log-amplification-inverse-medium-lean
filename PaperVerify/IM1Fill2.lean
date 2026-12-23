import PaperVerify.IM1Fej3
import PaperVerify.IM1One3

/-!
# 补齐（二）：lem:onesided 的 `h ∈ C_c^∞` 与 (ii) 的 `𝓗(0) > 0`

* `hfunw_smooth`、`hfun_smooth`：构造出的 `h` 是 `C^∞` 的（`Φ` 是 `C^∞` 鼓包的原函数）；
* `int_gstep`：`∫₀¹ g_{σ,m} = mσ`；`alt_choose_mul`：`Σ_l (−1)^l l C(n,l) = −[n = 1]`；
* `Hh_hfunw_zero`：`𝓗(0) = ∫₀¹ h = 2σ Σ_j w_j`（论文：`𝓗(0) = Q'(1)σ₀`）；
* `onesided_i_smooth`、`onesided_ii_full`：lem:onesided (i)、(ii) 的完整陈述（证明与
  `onesided_i`、`onesided_ii` 相同，只多出上述几条）。
-/

open Real Set MeasureTheory intervalIntegral Complex Finset Filter Topology
open scoped Interval ContDiff

namespace PaperVerify.IM1

lemma Phi_smooth : ContDiff ℝ ∞ Phi := contDiff_infty.2 fun n => Phi_contDiff n

lemma gstep_smooth (σ : ℝ) (m : ℕ) : ContDiff ℝ ∞ (gstep σ m) :=
  (Phi_smooth.comp (contDiff_id.div_const σ)).sub
    (Phi_smooth.comp ((contDiff_id.div_const σ).sub contDiff_const))

lemma hfunw_smooth (w : ℕ → ℝ) (N : ℕ) (σ : ℝ) : ContDiff ℝ ∞ (hfunw w N σ) := by
  unfold hfunw
  refine ContDiff.sum fun j _ => contDiff_const.mul ((gstep_smooth σ (j + 1)).sub ?_)
  exact ContDiff.sum fun n _ => contDiff_const.mul
    (ContDiff.sum fun l _ => contDiff_const.mul (gstep_smooth σ l))

lemma hfun_smooth (N : ℕ) (σ : ℝ) : ContDiff ℝ ∞ (hfun N σ) := by
  have : hfun N σ = hfunw (fun _ => 1) N σ := rfl
  rw [this]; exact hfunw_smooth _ N σ

lemma continuous_Phi' : Continuous Phi := (Phi_contDiff 0).continuous

/-- `∫₀¹ g_{σ,m} = mσ`（支集在 `[0,(m+1)σ]` 内） -/
lemma int_gstep {σ : ℝ} (hσ : 0 < σ) (m : ℕ) (hm : ((m:ℝ) + 1) * σ ≤ 1) :
    ∫ t in (0:ℝ)..1, gstep σ m t = m * σ := by
  have hc := continuous_Phi'
  unfold gstep
  rw [intervalIntegral.integral_sub (f := fun t => Phi (t / σ)) (g := fun t => Phi (t / σ - m))
    ((hc.comp (continuous_id.div_const σ)).intervalIntegrable _ _)
    ((hc.comp ((continuous_id.div_const σ).sub continuous_const)).intervalIntegrable _ _)]
  have h1 : ∫ t in (0:ℝ)..1, Phi (t / σ) = σ * ∫ u in (0:ℝ)..1 / σ, Phi u := by
    rw [intervalIntegral.integral_comp_div (fun u => Phi u) hσ.ne', zero_div, smul_eq_mul]
  have h2 : ∫ t in (0:ℝ)..1, Phi (t / σ - m) = σ * ∫ u in -(m:ℝ)..1 / σ - m, Phi u := by
    rw [intervalIntegral.integral_comp_div (fun u => Phi (u - m)) hσ.ne', zero_div, smul_eq_mul,
      intervalIntegral.integral_comp_sub_right (fun u => Phi u), zero_sub]
  rw [h1, h2]
  set Lσ := 1 / σ with hLσ
  have hL : (m:ℝ) + 1 ≤ Lσ := by rw [hLσ, le_div_iff₀ hσ]; exact hm
  have hI : ∀ a b : ℝ, IntervalIntegrable Phi volume a b := fun a b => hc.intervalIntegrable a b
  have hA : ∫ u in (0:ℝ)..Lσ, Phi u = (∫ u in (0:ℝ)..Lσ - m, Phi u) + ∫ u in Lσ - m..Lσ, Phi u :=
    (intervalIntegral.integral_add_adjacent_intervals (hI _ _) (hI _ _)).symm
  have hB : ∫ u in -(m:ℝ)..Lσ - m, Phi u = (∫ u in -(m:ℝ)..0, Phi u) + ∫ u in (0:ℝ)..Lσ - m, Phi u :=
    (intervalIntegral.integral_add_adjacent_intervals (hI _ _) (hI _ _)).symm
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hz : ∫ u in -(m:ℝ)..0, Phi u = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun u hu => ?_]
    · simp
    · rw [Set.uIcc_of_le (by linarith)] at hu
      exact Phi_eq_zero (by linarith [hu.2])
  have ho : ∫ u in Lσ - m..Lσ, Phi u = m := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) fun u hu => ?_]
    · simp
    · rw [Set.uIcc_of_le (by linarith)] at hu
      exact Phi_eq_one (by linarith [hu.1])
  rw [hA, hB, hz, ho]
  ring

/-- `Σ_{l ≤ n} C(n,l)(−1)^l l = −[n = 1]` -/
lemma alt_choose_mul (n : ℕ) :
    ∑ l ∈ range (n + 1), ((n.choose l : ℝ) * (-1) ^ l) * l = if n = 1 then -1 else 0 := by
  rcases n with _ | n
  · simp
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero]
    have hk : ∀ l ∈ range (n + 1), ((((n + 1).choose (l + 1) : ℕ) : ℝ) * (-1) ^ (l + 1)) * ((l + 1 : ℕ) : ℝ) =
        -((n:ℝ) + 1) * (((n.choose l : ℕ) : ℝ) * (-1) ^ l) := by
      intro l _
      have := Nat.add_one_mul_choose_eq n l
      have h' : ((n + 1 : ℕ) : ℝ) * (n.choose l : ℝ) = ((n + 1).choose (l + 1) : ℝ) * ((l + 1 : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at h' ⊢
      rw [pow_succ]
      linear_combination (-1) ^ l * h'
    rw [Finset.sum_congr rfl hk, ← Finset.mul_sum]
    have halt : ∑ l ∈ range (n + 1), (((n.choose l : ℕ) : ℝ) * (-1) ^ l) = if n = 0 then 1 else 0 := by
      have := congrArg (Int.cast : ℤ → ℝ) (Int.alternating_sum_range_choose (n := n))
      push_cast at this
      rw [← this]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [halt]
    rcases n with _ | n <;> simp

/-- `𝓗(0) = ∫₀¹ h = 2σ Σ_j w_j` -/
lemma Hh_hfunw_zero (w : ℕ → ℝ) {σ : ℝ} (hσ : 0 < σ) {N : ℕ} (hN : (2 * N + 1) * σ ≤ 1) :
    Hh (hfunw w N σ) 0 = ((2 * σ * ∑ j ∈ range N, w j : ℝ) : ℂ) := by
  have hcg : ∀ m, Continuous (gstep σ m) := fun m => continuous_gstep σ m
  have hgi : ∀ m : ℕ, m ≤ 2 * N → ∫ t in (0:ℝ)..1, gstep σ m t = m * σ := fun m hm =>
    int_gstep hσ m (by
      have : (m:ℝ) ≤ 2 * N := by exact_mod_cast hm
      nlinarith [hσ, hN])
  -- 内层
  have hin : ∀ n ∈ range (2 * N + 1), ∫ t in (0:ℝ)..1,
      ∑ l ∈ range (n + 1), ((n.choose l : ℝ) * (-1) ^ l) * gstep σ l t =
      σ * (if n = 1 then -1 else 0) := by
    intro n hn
    have hn' : n ≤ 2 * N := by simp at hn; omega
    rw [intervalIntegral.integral_finsetSum (f := fun l t => ((n.choose l : ℝ) * (-1) ^ l) * gstep σ l t)
      fun l _ => ((continuous_const.mul (hcg l)).intervalIntegrable _ _)]
    rw [← alt_choose_mul n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' : l ≤ 2 * N := by simp at hl; omega
    rw [intervalIntegral.integral_const_mul, hgi l hl']
    ring
  have hterm : ∀ j ∈ range N, ∫ t in (0:ℝ)..1, (w j / ((j:ℝ) + 1)) * (gstep σ (j + 1) t -
      ∑ n ∈ range (2 * N + 1), ((n + j).choose j : ℝ) *
        ∑ l ∈ range (n + 1), ((n.choose l : ℝ) * (-1) ^ l) * gstep σ l t) = 2 * σ * w j := by
    intro j hj
    have hj' : j + 1 ≤ 2 * N := by simp at hj; omega
    have hsc : ∀ n : ℕ, Continuous fun t => ((n + j).choose j : ℝ) *
        ∑ l ∈ range (n + 1), ((n.choose l : ℝ) * (-1) ^ l) * gstep σ l t := fun n =>
      continuous_const.mul (continuous_finsetSum (f := fun l t => ((n.choose l : ℝ) * (-1) ^ l) * gstep σ l t)
        (Finset.range (n + 1)) fun l _ => continuous_const.mul (hcg l))
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      ((hcg _).intervalIntegrable _ _)
      ((continuous_finsetSum (f := fun n t => ((n + j).choose j : ℝ) *
        ∑ l ∈ range (n + 1), ((n.choose l : ℝ) * (-1) ^ l) * gstep σ l t) (Finset.range (2 * N + 1)) fun n _ => hsc n).intervalIntegrable _ _),
      intervalIntegral.integral_finsetSum (f := fun n t => ((n + j).choose j : ℝ) *
        ∑ l ∈ range (n + 1), ((n.choose l : ℝ) * (-1) ^ l) * gstep σ l t)
        fun n _ => (hsc n).intervalIntegrable _ _, hgi _ hj']
    have hs : ∑ n ∈ range (2 * N + 1), ∫ t in (0:ℝ)..1, ((n + j).choose j : ℝ) *
        ∑ l ∈ range (n + 1), ((n.choose l : ℝ) * (-1) ^ l) * gstep σ l t =
        -(((j:ℝ) + 1) * σ) := by
      have hc' : ∀ n ∈ range (2 * N + 1), ∫ t in (0:ℝ)..1, ((n + j).choose j : ℝ) *
          ∑ l ∈ range (n + 1), ((n.choose l : ℝ) * (-1) ^ l) * gstep σ l t =
          ((n + j).choose j : ℝ) * (σ * (if n = 1 then -1 else 0)) := fun n hn => by
        rw [intervalIntegral.integral_const_mul, hin n hn]
      rw [Finset.sum_congr rfl hc']
      have h1 : (1:ℕ) ∈ range (2 * N + 1) := by
        simp; have : 1 ≤ N := by simp at hj; omega
        omega
      simp only [mul_ite, mul_neg, mul_one, mul_zero]
      rw [Finset.sum_ite_eq', if_pos h1]
      have : ((1 + j).choose j : ℝ) = (j:ℝ) + 1 := by
        rw [← Nat.choose_symm_add, Nat.choose_one_right]; push_cast; ring
      rw [this]
    rw [hs]
    push_cast
    first | (field_simp; ring) | field_simp
  unfold Hh
  have e0 : ∀ t : ℝ, ((hfunw w N σ t : ℝ) : ℂ) * cexp (2 * I * ((0:ℝ):ℂ) * t) =
      ((hfunw w N σ t : ℝ) : ℂ) := fun t => by simp
  rw [intervalIntegral.integral_congr fun t _ => e0 t, intervalIntegral.integral_ofReal]
  congr 1
  unfold hfunw
  have hci : ∀ j ∈ range N, IntervalIntegrable (fun t => (w j / ((j:ℝ) + 1)) * (gstep σ (j + 1) t -
      ∑ n ∈ range (2 * N + 1), ((n + j).choose j : ℝ) *
        ∑ l ∈ range (n + 1), ((n.choose l : ℝ) * (-1) ^ l) * gstep σ l t)) volume 0 1 := by
    intro j _
    have h1 : Continuous fun t => ∑ n ∈ range (2 * N + 1), ((n + j).choose j : ℝ) *
        ∑ l ∈ range (n + 1), ((n.choose l : ℝ) * (-1) ^ l) * gstep σ l t :=
      continuous_finsetSum (f := fun n t => ((n + j).choose j : ℝ) *
        ∑ l ∈ range (n + 1), ((n.choose l : ℝ) * (-1) ^ l) * gstep σ l t) (Finset.range (2 * N + 1)) fun n _ =>
        continuous_const.mul (continuous_finsetSum
          (f := fun l t => ((n.choose l : ℝ) * (-1) ^ l) * gstep σ l t) (Finset.range (n + 1)) fun l _ =>
          continuous_const.mul (hcg l))
    exact (continuous_const.mul ((hcg _).sub h1)).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hci, Finset.sum_congr rfl hterm, ← Finset.mul_sum]

lemma fejW_sum_pos {N : ℕ} (hN : 1 ≤ N) : 0 < ∑ j ∈ range N, fejW N j := by
  refine Finset.sum_pos' (fun j _ => ?_) ⟨0, by simp; omega, ?_⟩
  · unfold fejW; have := le_max_left (0:ℝ) (1 - ((j:ℝ) + 1) / ((N:ℝ) + 1)); positivity
  · unfold fejW
    have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
    have : 0 < 1 - ((0:ℕ) + 1 : ℝ) / ((N:ℝ) + 1) := by
      rw [sub_pos, div_lt_one (by positivity)]; push_cast; linarith
    have := lt_of_lt_of_le this (le_max_right (0:ℝ) _)
    push_cast at this ⊢
    positivity

theorem onesided_i_smooth (s : ℕ) : ∃ A : ℝ, 0 < A ∧ ∀ K : ℝ, 2 ≤ K → ∀ N : ℕ, 2 ≤ N → (N:ℝ) ≤ K →
    ∃ h : ℝ → ℝ, ContDiff ℝ s h ∧ ContDiff ℝ ∞ h ∧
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
  refine ⟨hfun N σ, hSB.cd, hfun_smooth N σ, fun t ht => hSB.zero t ?_, fun r hr t => ?_, ?_, ?_, ?_, ?_⟩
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


theorem onesided_ii_full (s : ℕ) : ∃ A : ℝ, 0 < A ∧ ∀ K : ℝ, 2 ≤ K → ∀ N : ℕ, 2 ≤ N → (N:ℝ) ≤ K →
    ∃ h : ℝ → ℝ, ContDiff ℝ s h ∧ ContDiff ℝ ∞ h ∧ (Hh h 0).im = 0 ∧ 0 < (Hh h 0).re ∧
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
  have hH0 := Hh_hfunw_zero (fejW N) hσ hb
  have hWpos : 0 < ∑ j ∈ Finset.range N, fejW N j := fejW_sum_pos (by omega)
  refine ⟨hfunw (fejW N) N σ, hSB.cd, hfunw_smooth _ N σ, by rw [hH0]; simp,
    by rw [hH0, Complex.ofReal_re]; positivity, fun t ht => hSB.zero t ?_, fun r hr t => ?_, ?_, ?_, ?_, ?_, ?_⟩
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

#print axioms PaperVerify.IM1.Hh_hfunw_zero
#print axioms PaperVerify.IM1.onesided_i_smooth
#print axioms PaperVerify.IM1.onesided_ii_full
