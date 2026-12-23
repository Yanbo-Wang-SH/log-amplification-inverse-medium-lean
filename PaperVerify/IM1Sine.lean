import PaperVerify.IM1Forward3
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# lem:onesided 的分析部分：正弦积分与正弦和

* `Si x = ∫₀ˣ sinc`：`0 ≤ Si x ≤ x`（`0 ≤ x ≤ 1`），`1/3 ≤ Si x ≤ 4`（`x ≥ 1`）；
* `SN N θ = Σ_{j=1}^N sin(jθ)/j`：Dirichlet 核给出 `|S_N(θ) − Si((N+½)θ)| ≤ θ/2 + θ²/24`（`0 < θ ≤ 1`），
  于是 `|S_N| ≤ 5`（`|θ| ≤ 1`），`|S_N(θ)| ≤ N|θ|`，以及
  `∫_a^{1/16} S_N(θ)/θ dθ ≥ (1/3) log N − 3`（`N a ≤ 1/16`）。
-/

open Real Set MeasureTheory intervalIntegral Finset

namespace PaperVerify.IM1

/-- 正弦积分 -/
noncomputable def Si (x : ℝ) : ℝ := ∫ u in (0:ℝ)..x, sinc u

/-- 正弦和 `S_N(θ) = Σ_{j=1}^N sin(jθ)/j` -/
noncomputable def SN (N : ℕ) (θ : ℝ) : ℝ := ∑ j ∈ range N, Real.sin ((j + 1) * θ) / (j + 1)

lemma Si_small {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ Si x ∧ Si x ≤ x := by
  have hpos : ∀ u ∈ Icc (0:ℝ) x, 0 ≤ sinc u := fun u hu => (sinc_pos (by
    rw [abs_lt]; constructor <;> linarith [hu.1, hu.2, Real.pi_gt_three])).le
  constructor
  · exact intervalIntegral.integral_nonneg hx hpos
  · have := intervalIntegral.integral_mono_on (μ := volume) hx (continuous_sinc.intervalIntegrable _ _)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 x) fun u _ => sinc_le_one u
    simpa [Si] using this

lemma Si_one_ge : 5 / 6 ≤ Si 1 := by
  have h := intervalIntegral.integral_mono_on (μ := volume) (f := fun u : ℝ => 1 - u ^ 2 / 2)
    (g := sinc) zero_le_one
    ((continuous_const.sub ((continuous_pow 2).div_const 2)).intervalIntegrable _ _)
    (continuous_sinc.intervalIntegrable _ _) (fun u hu => by
      have h1 : |u| < π / 2 := by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2, Real.pi_gt_three]
      exact (one_sub_sq_div_two_le_cos).trans (cos_le_sinc h1))
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (((continuous_pow 2).div_const 2).intervalIntegrable _ _), intervalIntegral.integral_div,
    integral_pow] at h
  norm_num at h
  unfold Si
  linarith

lemma Si_large {x : ℝ} (hx : 1 ≤ x) : 1 / 3 ≤ Si x ∧ Si x ≤ 4 := by
  have hx0 : 0 < x := by linarith
  have hsplit : Si x = Si 1 + ∫ u in (1:ℝ)..x, sinc u :=
    (intervalIntegral.integral_add_adjacent_intervals (continuous_sinc.intervalIntegrable _ _)
      (continuous_sinc.intervalIntegrable _ _)).symm
  have hne : ∀ u ∈ uIcc (1:ℝ) x, u ≠ 0 := fun u hu => by
    rw [uIcc_of_le hx] at hu; linarith [hu.1]
  have hsinc : ∫ u in (1:ℝ)..x, sinc u = ∫ u in (1:ℝ)..x, Real.sin u / u :=
    intervalIntegral.integral_congr fun u hu => sinc_of_ne_zero (hne u hu)
  -- `∫₁ˣ (sin u/u + cos u/u²) = cos 1 − cos x / x`
  have hcont1 : ContinuousOn (fun u => Real.sin u / u) (uIcc 1 x) :=
    continuous_sin.continuousOn.div continuousOn_id hne
  have hcont2 : ContinuousOn (fun u => Real.cos u / u ^ 2) (uIcc 1 x) :=
    continuous_cos.continuousOn.div (continuousOn_id.pow 2) fun u hu => pow_ne_zero 2 (hne u hu)
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u => -Real.cos u / u) (f' := fun u => Real.sin u / u + Real.cos u / u ^ 2)
    (fun u hu => by
      have h := ((hasDerivAt_cos u).neg).div (hasDerivAt_id u) (hne u hu)
      refine h.congr_deriv ?_
      have := hne u hu
      simp only [id, Pi.neg_apply]
      field_simp
      ring)
    ((hcont1.add hcont2).intervalIntegrable)
  rw [intervalIntegral.integral_add hcont1.intervalIntegrable hcont2.intervalIntegrable] at hF
  -- `|∫₁ˣ cos u/u²| ≤ ∫₁ˣ 1/u² = 1 − 1/x`
  have hinv : ∫ u in (1:ℝ)..x, 1 / u ^ 2 = 1 - 1 / x := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => -(1 / u))
      (f' := fun u => 1 / u ^ 2) (fun u hu => by
        have h := (hasDerivAt_inv (hne u hu)).neg
        convert h using 1
        · funext y; simp [one_div]
        · rw [neg_neg, one_div])
      ((continuousOn_const.div (continuousOn_id.pow 2) fun u hu =>
        pow_ne_zero 2 (hne u hu)).intervalIntegrable)
    rw [h]; ring
  have hJ : |∫ u in (1:ℝ)..x, Real.cos u / u ^ 2| ≤ 1 - 1 / x := by
    rw [← hinv, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hx (ae_of_all _ fun u hu => ?_)
      ((continuousOn_const.div (continuousOn_id.pow 2) fun u hu =>
        pow_ne_zero 2 (hne u hu)).intervalIntegrable)
    have hu0 : 0 < u := by linarith [hu.1]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < u ^ 2)]
    exact div_le_div_of_nonneg_right (abs_cos_le_one u) (by positivity)
  have hcx : |Real.cos x / x| ≤ 1 / x := by
    rw [abs_div, abs_of_pos hx0]; exact div_le_div_of_nonneg_right (abs_cos_le_one x) hx0.le
  have hc1 : 1 / 2 ≤ Real.cos 1 := by
    have := one_sub_sq_div_two_le_cos (x := (1:ℝ)); norm_num at this; linarith
  have hS1 := Si_one_ge
  have hS1' := (Si_small zero_le_one le_rfl).2
  have hx1 : 1 / x ≤ 1 := by rw [div_le_one hx0]; exact hx
  have hcos1 := Real.cos_le_one 1
  simp only [neg_div, div_one] at hF
  rw [hsplit, hsinc]
  constructor
  · linarith [(abs_le.1 hJ).2, (abs_le.1 hcx).2]
  · linarith [(abs_le.1 hJ).1, (abs_le.1 hcx).1]

lemma abs_Si_le {x : ℝ} (hx : 0 ≤ x) : |Si x| ≤ 4 := by
  rcases le_total x 1 with h | h
  · have := Si_small hx h; rw [abs_le]; constructor <;> linarith
  · have := Si_large h; rw [abs_le]; constructor <;> linarith

/-- Dirichlet 核 -/
lemma dirichlet {t : ℝ} (ht : Real.sin (t / 2) ≠ 0) :
    ∀ N : ℕ, ∑ j ∈ range N, Real.cos ((j + 1) * t) =
      Real.sin ((N + 1 / 2) * t) / (2 * Real.sin (t / 2)) - 1 / 2
  | 0 => by
    simp only [range_zero, sum_empty, CharP.cast_eq_zero, zero_add]
    rw [show 1 / 2 * t = t / 2 by ring]
    field_simp
    ring
  | N + 1 => by
    rw [sum_range_succ, dirichlet ht N]
    have hs : Real.sin (((N:ℝ) + 1) * t + t / 2) = Real.sin (((N:ℝ) + 1) * t - t / 2) +
        2 * Real.sin (t / 2) * Real.cos (((N:ℝ) + 1) * t) := by
      rw [Real.sin_add, Real.sin_sub]; ring
    have e1 : (((N + 1 : ℕ) : ℝ) + 1 / 2) * t = ((N:ℝ) + 1) * t + t / 2 := by push_cast; ring
    have e2 : ((N:ℝ) + 1 / 2) * t = ((N:ℝ) + 1) * t - t / 2 := by ring
    rw [e1, e2, hs]
    field_simp
    ring

lemma continuous_SN (N : ℕ) : Continuous (SN N) := by
  unfold SN
  exact continuous_finsetSum _ fun j _ =>
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).div_const _

lemma SN_eq_int (N : ℕ) (θ : ℝ) :
    SN N θ = ∫ t in (0:ℝ)..θ, ∑ j ∈ range N, Real.cos ((j + 1) * t) := by
  rw [intervalIntegral.integral_finsetSum (f := fun (j : ℕ) (t : ℝ) => Real.cos ((j + 1) * t))
    fun j _ =>
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _]
  unfold SN
  refine sum_congr rfl fun j _ => ?_
  have hj : ((j:ℝ) + 1) ≠ 0 := by positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => Real.sin ((j + 1) * t) / (j + 1))
    (f' := fun t => Real.cos ((j + 1) * t))
    (fun t _ => by
      have h := ((hasDerivAt_id t).const_mul ((j:ℝ) + 1)).sin.div_const ((j:ℝ) + 1)
      refine h.congr_deriv ?_
      simp only [id]
      field_simp)
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  simp

lemma abs_SN_le_lin (N : ℕ) (θ : ℝ) : |SN N θ| ≤ N * |θ| := by
  rw [SN_eq_int, ← Real.norm_eq_abs]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := θ) (C := (N:ℝ))
    (f := fun t => ∑ j ∈ range N, Real.cos ((j + 1) * t)) fun t _ => by
      rw [Real.norm_eq_abs]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j ∈ range N, |Real.cos ((j + 1) * t)| ≤ ∑ j ∈ range N, (1:ℝ) :=
            sum_le_sum fun j _ => abs_cos_le_one _
        _ = N := by simp
  simpa using this

lemma SN_neg (N : ℕ) (θ : ℝ) : SN N (-θ) = -SN N θ := by
  unfold SN
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_neg, Real.sin_neg, neg_div]

/-- `|S_N(θ) − Si((N+½)θ)| ≤ θ/2 + θ²/24`（`0 < θ ≤ 1`） -/
lemma SN_sub_Si (N : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    |SN N θ - Si ((N + 1 / 2) * θ)| ≤ θ / 2 + θ ^ 2 / 24 := by
  set c : ℝ := N + 1 / 2 with hc
  have hc0 : 0 < c := by positivity
  have hSi : Si (c * θ) = ∫ t in (0:ℝ)..θ, c * sinc (c * t) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ hc0.ne',
      mul_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul]
    rfl
  have hg : Continuous fun t => ∑ j ∈ range N, Real.cos ((j + 1) * t) - c * sinc (c * t) :=
    (continuous_finsetSum _ fun j _ => Real.continuous_cos.comp (continuous_const.mul continuous_id)).sub
      (continuous_const.mul (continuous_sinc.comp (continuous_const.mul continuous_id)))
  rw [SN_eq_int, hSi, ← intervalIntegral.integral_sub
    (f := fun t => ∑ j ∈ range N, Real.cos ((j + 1) * t)) (g := fun t => c * sinc (c * t))
    ((continuous_finsetSum _ fun j _ =>
      Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
    ((continuous_const.mul (continuous_sinc.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _),
    ← Real.norm_eq_abs]
  have hb : ∀ t ∈ Ioc (0:ℝ) θ, ‖∑ j ∈ range N, Real.cos ((j + 1) * t) - c * sinc (c * t)‖ ≤
      1 / 2 + t / 12 := by
    intro t ht
    have ht0 := ht.1
    have ht1 : t ≤ 1 := ht.2.trans hθ1
    set s := Real.sin (t / 2) with hs
    have hs1 : t / 2 - (t / 2) ^ 3 / 6 < s := Real.sin_gt_sub_cube (by linarith)
    have hs2 : s ≤ t / 2 := Real.sin_le (by linarith)
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have h3 : t * t ^ 2 ≤ t * 1 := mul_le_mul_of_nonneg_left ht2 ht0.le
    have hs0 : 0 < s := by nlinarith
    have hD := dirichlet hs0.ne' N
    have hsc : c * sinc (c * t) = Real.sin (c * t) / t := by
      rw [sinc_of_ne_zero (by positivity)]; field_simp
    rw [hD, hsc, Real.norm_eq_abs]
    have hR0 : 0 ≤ 1 / (2 * s) - 1 / t := by
      rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hR1 : 1 / (2 * s) - 1 / t ≤ t / 12 := by
      rw [div_sub_div _ _ (by positivity) ht0.ne', div_le_iff₀ (by positivity)]
      have h5 : t ^ 2 * t ^ 3 ≤ 1 * t ^ 3 := mul_le_mul_of_nonneg_right ht2 (by positivity)
      nlinarith [mul_lt_mul_of_pos_right hs1 (pow_pos ht0 2), pow_pos ht0 3]
    have e : Real.sin (c * t) / (2 * s) - 1 / 2 - Real.sin (c * t) / t =
        Real.sin (c * t) * (1 / (2 * s) - 1 / t) - 1 / 2 := by ring
    rw [show (c * t) = (↑N + 1 / 2) * t from rfl] at e
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hR0, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    have := abs_sin_le_one (c * t)
    nlinarith
  refine (intervalIntegral.norm_integral_le_of_norm_le hθ.le (ae_of_all _ hb)
    ((continuous_const.add (continuous_id.div_const 12)).intervalIntegrable _ _)).trans (le_of_eq ?_)
  rw [intervalIntegral.integral_add (f := fun _ : ℝ => (1:ℝ) / 2) (g := fun t : ℝ => t / 12)
    (continuous_const.intervalIntegrable _ _)
    ((continuous_id.div_const 12).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_div, integral_id, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero]
  ring

lemma abs_SN_le (N : ℕ) {θ : ℝ} (hθ : |θ| ≤ 1) : |SN N θ| ≤ 5 := by
  have key : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → |SN N θ| ≤ 5 := by
    intro θ h0 h1
    have h1' := SN_sub_Si N h0 h1
    have h2 := abs_Si_le (x := (N + 1 / 2) * θ) (by positivity)
    have : θ / 2 + θ ^ 2 / 24 ≤ 1 := by nlinarith
    calc |SN N θ| = |(SN N θ - Si ((N + 1 / 2) * θ)) + Si ((N + 1 / 2) * θ)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ 5 := by linarith
  rcases lt_trichotomy θ 0 with h | h | h
  · rw [show θ = -(-θ) by ring, SN_neg, abs_neg]
    exact key (-θ) (by linarith) (by rw [abs_of_neg h] at hθ; linarith)
  · rw [h]; simp [SN]
  · exact key θ h (by rw [abs_of_pos h] at hθ; exact hθ)

end PaperVerify.IM1

#print axioms PaperVerify.IM1.SN_sub_Si
#print axioms PaperVerify.IM1.abs_SN_le
