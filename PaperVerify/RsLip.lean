import PaperVerify.RsCrude

/-!
# Lipschitz dependence of the Riccati pair on `q`
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory
open PaperVerify.RLM PaperVerify.Bao
open scoped ComplexConjugate Real

namespace PaperVerify.Chen

/-- Duhamel bound: if `w' = A w + g`, `w(0) = 0`, `|A| ≤ α` on `[0,1]`, then
`|w(x)| ≤ e^α ∫₀ˣ |g|` -/
theorem duhamel_bound {w A g : ℝ → ℂ} (hw : ContinuousOn w (Icc 0 1)) (hA : ContinuousOn A (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt w (A x * w x + g x) x)
    (h0 : w 0 = 0) {α : ℝ} (hα : ∀ y ∈ Icc (0:ℝ) 1, ‖A y‖ ≤ α) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖w x‖ ≤ Real.exp α * ∫ t in (0:ℝ)..x, ‖g t‖ := by
  have hα0 : 0 ≤ α := (norm_nonneg _).trans (hα 0 ⟨le_rfl, zero_le_one⟩)
  rw [duhamel hw hA hg hd h0 x hx, ← intervalIntegral.integral_const_mul]
  have hsub : Icc 0 x ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hx.2
  refine intervalIntegral.norm_integral_le_of_norm_le hx.1 (Filter.Eventually.of_forall fun t ht => ?_)
    ((continuousOn_const.mul (continuous_norm.comp_continuousOn (hg.mono hsub))).intervalIntegrable_of_Icc hx.1)
  have htI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.trans hx.2⟩
  rw [norm_mul, Phi_ratio htI hx hA]
  refine mul_le_mul_of_nonneg_right ((norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)) (norm_nonneg _)
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := x) (f := A) (C := α)
    (fun s hs => by
      rw [uIoc_of_le ht.2] at hs
      exact hα s ⟨ht.1.le.trans hs.1.le, hs.2.trans hx.2⟩)
  refine this.trans ?_
  have : |x - t| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hx.1, hx.2]
  nlinarith

namespace RObs

variable {a : ℝ} (T1 T2 : RS a)

theorem p_lip (hd : ∀ k, T1.d k = T2.d k) {B : ℝ}
    (hB1 : ∀ t ∈ Icc (0:ℝ) 1, ∀ k ∈ Icc (-a) a, ‖T1.p t k‖ ≤ B)
    (hB2 : ∀ t ∈ Icc (0:ℝ) 1, ∀ k ∈ Icc (-a) a, ‖T2.p t k‖ ≤ B)
    {k : ℝ} (hk : |k| ≤ a) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖T1.p x k - T2.p x k‖ ≤ Real.exp (a * (2 * B)) * (a * ∫ t in (0:ℝ)..x, |T1.q t - T2.q t|) := by
  have hkI : k ∈ Icc (-a) a := abs_le.1 hk
  have c1 : Continuous fun x => T1.p x k := T1.cp.comp (continuous_id.prodMk continuous_const)
  have c2 : Continuous fun x => T2.p x k := T2.cp.comp (continuous_id.prodMk continuous_const)
  have h := duhamel_bound (w := fun x => T1.p x k - T2.p x k)
    (A := fun x => -(I * k * (T1.p x k + T2.p x k)))
    (g := fun x => I * k * (((T1.q x - T2.q x : ℝ)) : ℂ)) (α := a * (2 * B))
    (c1.sub c2).continuousOn (continuous_const.mul (c1.add c2)).neg.continuousOn
    (continuous_const.mul (continuous_ofReal.comp (T1.cq.sub T2.cq))).continuousOn
    (fun x hx => by
      refine ((T1.ric k x hx).sub (T2.ric k x hx)).congr_deriv ?_
      push_cast; ring)
    (by simp [T1.init, T2.init, hd])
    (fun y hy => by
      rw [norm_neg, norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
      exact mul_le_mul hk ((norm_add_le _ _).trans (by linarith [hB1 y hy k hkI, hB2 y hy k hkI]))
        (norm_nonneg _) ((abs_nonneg k).trans hk)) hx
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hx.1 ?_ ?_ fun t _ => ?_
  · exact (continuous_norm.comp (continuous_const.mul (continuous_ofReal.comp (T1.cq.sub T2.cq)))).intervalIntegrable _ _
  · exact (continuous_const.mul (T1.cq.sub T2.cq).abs).intervalIntegrable _ _
  · rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)

theorem pm_lip {B : ℝ}
    (hB1 : ∀ t ∈ Icc (0:ℝ) 1, ∀ k ∈ Icc (-a) a, ‖T1.pm t k‖ ≤ B)
    (hB2 : ∀ t ∈ Icc (0:ℝ) 1, ∀ k ∈ Icc (-a) a, ‖T2.pm t k‖ ≤ B)
    {k : ℝ} (hk : |k| ≤ a) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖T1.pm x k - T2.pm x k‖ ≤ Real.exp (a * (2 * B)) * (a * ∫ t in (0:ℝ)..x, |T1.q t - T2.q t|) := by
  have hkI : k ∈ Icc (-a) a := abs_le.1 hk
  have c1 : Continuous fun x => T1.pm x k := T1.cpm.comp (continuous_id.prodMk continuous_const)
  have c2 : Continuous fun x => T2.pm x k := T2.cpm.comp (continuous_id.prodMk continuous_const)
  have h := duhamel_bound (w := fun x => T1.pm x k - T2.pm x k)
    (A := fun x => I * k * (T1.pm x k + T2.pm x k))
    (g := fun x => -(I * k * (((T1.q x - T2.q x : ℝ)) : ℂ))) (α := a * (2 * B))
    (c1.sub c2).continuousOn (continuous_const.mul (c1.add c2)).continuousOn
    (continuous_const.mul (continuous_ofReal.comp (T1.cq.sub T2.cq))).neg.continuousOn
    (fun x hx => by
      refine ((T1.ricm k x hx).sub (T2.ricm k x hx)).congr_deriv ?_
      push_cast; ring)
    (by simp [T1.initm, T2.initm])
    (fun y hy => by
      rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
      exact mul_le_mul hk ((norm_add_le _ _).trans (by linarith [hB1 y hy k hkI, hB2 y hy k hkI]))
        (norm_nonneg _) ((abs_nonneg k).trans hk)) hx
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hx.1 ?_ ?_ fun t _ => ?_
  · exact (continuous_norm.comp (continuous_const.mul (continuous_ofReal.comp (T1.cq.sub T2.cq))).neg).intervalIntegrable _ _
  · exact (continuous_const.mul (T1.cq.sub T2.cq).abs).intervalIntegrable _ _
  · rw [norm_neg, norm_mul, norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)

end RObs

end PaperVerify.Chen
