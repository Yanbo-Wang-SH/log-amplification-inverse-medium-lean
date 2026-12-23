import PaperVerify.IM1One3

/-!
# thm:small Step 3：由 `ℓ` 给出 `‖q̂‖₂` 的下界（截断系统层）

论文 Step 3 的最后一段：由 (eq:rep)、lem:kernel 与 `1 + q_K` 的正下界，`‖E‖₂ ≤ C‖q̂‖₂`；
prop:decomp 给出 `‖E − ℓ‖₂ ≤ Cδ`。于是 `|ℓ|² ≤ C‖q̂‖₂² + Cδ²`（`ell_lower`）。
这里 `ℓ` 是旧包的 `Bao.ell`（不含因子 `2/π`）。
-/

open Complex Real MeasureTheory Set Filter Topology intervalIntegral
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen PaperVerify.Chen.Obs

namespace PaperVerify.IM1

lemma abs_log_sub_log_le {a b n1 : ℝ} (hn1 : 0 < n1) (ha : n1 ≤ a) (hb : n1 ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / n1 := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have h1 : Real.log a - Real.log b ≤ (a - b) / b := by
    rw [← Real.log_div ha0.ne' hb0.ne']
    have := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
    rw [sub_div, div_self hb0.ne']; linarith
  have h2 : Real.log b - Real.log a ≤ (b - a) / a := by
    rw [← Real.log_div hb0.ne' ha0.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    rw [sub_div, div_self ha0.ne']; linarith
  have h3 : (b - a) / a ≤ |a - b| / n1 :=
    calc (b - a) / a ≤ |b - a| / a := div_le_div_of_nonneg_right (le_abs_self _) ha0.le
      _ ≤ |b - a| / n1 := div_le_div_of_nonneg_left (abs_nonneg _) hn1 ha
      _ = _ := by rw [abs_sub_comm]
  have h4 : (a - b) / b ≤ |a - b| / n1 :=
    calc (a - b) / b ≤ |a - b| / b := div_le_div_of_nonneg_right (le_abs_self _) hb0.le
      _ ≤ |a - b| / n1 := div_le_div_of_nonneg_left (abs_nonneg _) hn1 hb
  rw [abs_le]; constructor <;> linarith

lemma sq_integral_le {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x in (0:ℝ)..1, f x) ^ 2 ≤ ∫ x in (0:ℝ)..1, f x ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ x in (0:ℝ)..1, f x := ⟨_, rfl⟩
  rw [← hm]
  have h0 : 0 ≤ ∫ x in (0:ℝ)..1, (f x - m) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
  have hi1 : IntervalIntegrable (fun x => f x ^ 2) volume 0 1 := (hf.pow 2).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x => 2 * m * f x) volume 0 1 :=
    (continuous_const.mul hf).intervalIntegrable _ _
  have e : ∫ x in (0:ℝ)..1, (f x - m) ^ 2 = (∫ x in (0:ℝ)..1, f x ^ 2) - m ^ 2 := by
    rw [show (fun x => (f x - m) ^ 2) = fun x => (f x ^ 2 - 2 * m * f x) + m ^ 2 by
        funext x; ring,
      intervalIntegral.integral_add (hi1.sub hi2) intervalIntegrable_const,
      intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, ← hm]
    simp only [smul_eq_mul, sub_zero, one_mul]; ring
  linarith

/-- `‖x‖^(2:ℝ)` 形式的积分换成平方 -/
lemma rpow_half_le_sq {G X : ℝ} (hG : 0 ≤ G) (h : G ^ (1 / (2:ℝ)) ≤ X) : G ≤ X ^ 2 := by
  have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hG _) h 2
  have e : (G ^ (1 / (2:ℝ))) ^ 2 = G := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hG]; norm_num
  rwa [e] at h1

/-- 截断系统层的下界：`|ℓ|² ≤ 4((π/(2n₁))² + C_K²) ∫ q̂² + 2(2 C_dec δ)²` -/
theorem ell_lower {k0 : ℝ} {M Mt : TS k0} {b B c1 c2 c3 c5 n1 Cr σ0 δ : ℝ} {m : ℕ}
    (hM : ChenBd M b B c1 c2) (hMt : ChenBd Mt b B c1 c2) (hS : Symm M) (hSt : Symm Mt)
    (hC : Close M m c5) (hCt : Close Mt m c5) (hm : 4 ≤ m) (hk0 : 1 ≤ k0) (hc5 : 0 ≤ c5) (hb : 0 < b)
    (hc2 : 0 ≤ c2) (hn1 : 0 < n1) (hl : ∀ x ∈ Icc (0:ℝ) 1, n1 ≤ 1 + M.q x)
    (hlt : ∀ x ∈ Icc (0:ℝ) 1, n1 ≤ 1 + Mt.q x)
    (H : DecHyp M Mt c3 Cr) (ha : ∀ x ∈ Icc (0:ℝ) 1, |H.a x| ≤ 1 / 2)
    {σd : ℝ → ℝ} (hσ : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt H.σ (σd x) x) (hσd : ContinuousOn σd (uIcc 0 1))
    (hσ0 : 0 < σ0) (hlow : ∀ x ∈ Icc (0:ℝ) 1, σ0 ≤ σd x)
    (hHY : ∫ y in H.σ 0..H.σ 1, ‖ghat (k0 := k0) (eps M Mt) y‖ ^ (2:ℝ) ≤
      2 * π * (HiR (k0 := k0) fun k => ‖eps M Mt k * gk k‖ ^ ((2:ℝ) / (2 - 1))) ^ ((2:ℝ) - 1))
    (hδ : ∀ k ∈ Icc (-k0) k0, ‖eps M Mt k‖ ≤ δ) :
    ‖Bao.ell M Mt (eps M Mt)‖ ^ 2 ≤
      4 * ((π / 2 / n1) ^ 2 + CK c1 c5 ^ 2) * (∫ x in (0:ℝ)..1, (M.q x - Mt.q x) ^ 2) +
        2 * (Cdec b c1 c2 c3 Cr σ0 * 2 * δ) ^ 2 := by
  have he := cont_eps M Mt
  have hc1 : 0 ≤ c1 := c1_nonneg' hM hMt (by linarith)
  have hCK : 0 ≤ CK c1 c5 := by unfold CK; positivity
  have hqc : Continuous fun t => |qh M Mt t| := (cont_qh M Mt).abs
  set a := π / 2 / n1 with ha_def
  have ha0 : 0 ≤ a := by positivity
  set S := ∫ t in (0:ℝ)..1, |qh M Mt t| with hS_def
  -- 逐点：`‖E(x)‖ ≤ a|q̂(x)| + C_K S`
  have hpt : ∀ x ∈ Icc (0:ℝ) 1, ‖Edata M Mt x‖ ≤ a * |qh M Mt x| + CK c1 c5 * S := by
    intro x hx
    have hr := rep M Mt hx
    set J := ∫ s in (0:ℝ)..x, ∫ t in (0:ℝ)..s, (qh M Mt t : ℂ) * Kker M Mt s t with hJ
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have eE : Edata M Mt x = (π / 2 : ℂ) * ((Real.log (1 + M.q x) - Real.log (1 + Mt.q x) : ℝ) : ℂ) -
        I * J := by
      rw [hr]; first | (field_simp; ring) | field_simp
    have hlog := abs_log_sub_log_le hn1 (hl x hx) (hlt x hx)
    have e3 : (1 + M.q x) - (1 + Mt.q x) = qh M Mt x := by simp [qh]
    rw [e3] at hlog
    have hJb := kterm_bound M Mt hM hMt hS hSt hC hCt hm hk0 hc5 hx
    have hmono : ∫ t in (0:ℝ)..x, |qh M Mt t| ≤ S := by
      have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := 0) (b := x)
        (c := 1) (hqc.intervalIntegrable 0 x) (hqc.intervalIntegrable x 1)
      have : 0 ≤ ∫ t in x..1, |qh M Mt t| :=
        intervalIntegral.integral_nonneg hx.2 fun t _ => abs_nonneg _
      rw [hS_def]; linarith
    rw [eE]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have e4 : ‖(π / 2 : ℂ)‖ = π / 2 := by
      rw [show (π / 2 : ℂ) = ((π / 2 : ℝ) : ℂ) by first | (push_cast; ring) | push_cast, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [e4]
    have h5 : π / 2 * |Real.log (1 + M.q x) - Real.log (1 + Mt.q x)| ≤ a * |qh M Mt x| := by
      calc π / 2 * |Real.log (1 + M.q x) - Real.log (1 + Mt.q x)| ≤ π / 2 * (|qh M Mt x| / n1) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = a * |qh M Mt x| := by rw [ha_def]; ring
    have h6 : ‖J‖ ≤ CK c1 c5 * S := hJb.trans (mul_le_mul_of_nonneg_left hmono hCK)
    linarith
  -- `∫‖E‖² ≤ 2(a² + C_K²) ∫ q̂²`
  have hEc : Continuous fun x => ‖Edata M Mt x‖ := (cont_EdE M Mt he).norm
  have hq2 : Continuous fun x => (M.q x - Mt.q x) ^ 2 := ((cont_qh M Mt).pow 2)
  have hE2 : ∫ x in (0:ℝ)..1, ‖Edata M Mt x‖ ^ 2 ≤
      2 * (a ^ 2 + CK c1 c5 ^ 2) * ∫ x in (0:ℝ)..1, (M.q x - Mt.q x) ^ 2 := by
    have hSq : S ^ 2 ≤ ∫ x in (0:ℝ)..1, (M.q x - Mt.q x) ^ 2 := by
      have := sq_integral_le hqc
      simp only [sq_abs] at this
      exact this
    have hm := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      ((hEc.pow 2).intervalIntegrable _ _)
      (((continuous_const.mul hq2).add continuous_const).intervalIntegrable _ _)
      (f := fun x => ‖Edata M Mt x‖ ^ 2)
      (g := fun x => 2 * a ^ 2 * (M.q x - Mt.q x) ^ 2 + 2 * CK c1 c5 ^ 2 * S ^ 2)
      fun x hx => by
        have h1 := hpt x hx
        have h2 : (a * |qh M Mt x| + CK c1 c5 * S) ^ 2 ≤
            2 * a ^ 2 * (M.q x - Mt.q x) ^ 2 + 2 * CK c1 c5 ^ 2 * S ^ 2 := by
          have e : |qh M Mt x| ^ 2 = (M.q x - Mt.q x) ^ 2 := by rw [sq_abs]; rfl
          have h3 : (a * |qh M Mt x| + CK c1 c5 * S) ^ 2 ≤
              2 * (a * |qh M Mt x|) ^ 2 + 2 * (CK c1 c5 * S) ^ 2 := by
            nlinarith [sq_nonneg (a * |qh M Mt x| - CK c1 c5 * S)]
          rw [mul_pow, mul_pow, e] at h3
          linarith
        exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    rw [intervalIntegral.integral_add (f := fun x => 2 * a ^ 2 * (M.q x - Mt.q x) ^ 2)
      (g := fun _ => 2 * CK c1 c5 ^ 2 * S ^ 2) ((continuous_const.mul hq2).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero, one_mul] at hm
    have : 2 * CK c1 c5 ^ 2 * S ^ 2 ≤ 2 * CK c1 c5 ^ 2 * ∫ x in (0:ℝ)..1, (M.q x - Mt.q x) ^ 2 :=
      mul_le_mul_of_nonneg_left hSq (by positivity)
    linarith
  -- prop:decomp（`p = 2`）
  have hdec := decomp_Lp hM hMt H hb he hk0 hc2 (p := 2) le_rfl hδ ha hσ hσd hσ0 hlow hHY
  set X := Cdec b c1 c2 c3 Cr σ0 * 2 * δ with hX
  have hG : ∫ x in (0:ℝ)..1, ‖Edata M Mt x - Bao.ell M Mt (eps M Mt)‖ ^ 2 ≤ X ^ 2 := by
    have h1 : (∫ x in (0:ℝ)..1, ‖Edata M Mt x - Bao.ell M Mt (eps M Mt)‖ ^ (2:ℝ)) ^ (1 / (2:ℝ)) ≤ X :=
      hdec
    simp only [Real.rpow_two] at h1
    exact rpow_half_le_sq (intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _) h1
  -- `|ℓ|² ≤ 2∫‖E‖² + 2∫‖E − ℓ‖²`
  set ℓ := Bao.ell M Mt (eps M Mt)
  have hGc : Continuous fun x => ‖Edata M Mt x - ℓ‖ := ((cont_EdE M Mt he).sub continuous_const).norm
  have hl2 : ‖ℓ‖ ^ 2 ≤ ∫ x in (0:ℝ)..1, (2 * ‖Edata M Mt x‖ ^ 2 + 2 * ‖Edata M Mt x - ℓ‖ ^ 2) := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (intervalIntegrable_const (c := ‖ℓ‖ ^ 2))
      ((((hEc.pow 2).const_mul 2).add ((hGc.pow 2).const_mul 2)).intervalIntegrable _ _)
      (f := fun _ => ‖ℓ‖ ^ 2)
      (g := fun x => 2 * ‖Edata M Mt x‖ ^ 2 + 2 * ‖Edata M Mt x - ℓ‖ ^ 2)
      fun x _ => by
        have h1 : ‖ℓ‖ ≤ ‖Edata M Mt x‖ + ‖Edata M Mt x - ℓ‖ := by
          have := norm_sub_le (Edata M Mt x) (Edata M Mt x - ℓ)
          rw [sub_sub_cancel] at this; exact this
        have h0 := norm_nonneg ℓ
        nlinarith [sq_nonneg (‖Edata M Mt x‖ - ‖Edata M Mt x - ℓ‖)]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hm
    exact hm
  rw [intervalIntegral.integral_add (f := fun x => 2 * ‖Edata M Mt x‖ ^ 2)
    (g := fun x => 2 * ‖Edata M Mt x - ℓ‖ ^ 2) (((hEc.pow 2).const_mul 2).intervalIntegrable _ _)
    (((hGc.pow 2).const_mul 2).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hl2
  linarith

end PaperVerify.IM1

#print axioms PaperVerify.IM1.ell_lower
