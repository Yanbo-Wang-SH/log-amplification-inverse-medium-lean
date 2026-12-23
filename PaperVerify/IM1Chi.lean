import PaperVerify.IM1Step2

/-!
# 尖峰用的截断函数 `χ`

`χ = bump0`（中心 `1/2`，内半径 `1/8`，外半径 `1/4`）：光滑，`0 ≤ χ ≤ 1`，
在 `|x − 1/2| ≤ 1/8` 上为 1，`[0,1]` 外各阶导数为零，`0..s` 阶导数一致有界。
-/

open Real Set
open scoped ContDiff

namespace PaperVerify.IM1

lemma bump0_zero {x : ℝ} (hx : x ≤ 1 / 4 ∨ 3 / 4 ≤ x) : bump0 x = 0 := by
  apply bump0.zero_of_le_dist
  rw [show bump0.rOut = 1 / 4 from rfl, Real.dist_eq]
  rcases hx with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

theorem chi_exists (s : ℕ) : ∃ χ : ℝ → ℝ, ∃ Kχ > 0, ContDiff ℝ s χ ∧
    (∀ x, |x - 1 / 2| ≤ 1 / 8 → χ x = 1) ∧ (∀ i ≤ s, ∀ x, |iteratedDeriv i χ x| ≤ Kχ) ∧
    (∀ i ≤ s, ∀ x, x ∉ Icc (0:ℝ) 1 → iteratedDeriv i χ x = 0) ∧ (∀ x, 0 ≤ χ x) ∧
    (∀ x, χ x ≤ 1) := by
  have hcd : ContDiff ℝ ∞ (bump0 : ℝ → ℝ) := bump0.contDiff
  have hb : ∀ j : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedDeriv j (bump0 : ℝ → ℝ) x‖ ≤ C := by
    intro j
    obtain ⟨C, hC⟩ := (hcd.continuous_iteratedFDeriv (m := j)
      (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (bump0.hasCompactSupport.iteratedFDeriv j)
    exact ⟨C, fun x => by rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hC x⟩
  choose C hC using hb
  have hS : 0 ≤ ∑ j ∈ Finset.range (s + 1), |C j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  refine ⟨bump0, 1 + ∑ j ∈ Finset.range (s + 1), |C j|, by linarith, hcd.of_le (by exact_mod_cast le_top),
    fun x hx => ?_, fun i hi x => ?_, fun i _ x hx => ?_, fun x => bump0.nonneg,
    fun x => bump0.le_one⟩
  · apply bump0.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, show bump0.rIn = 1 / 8 from rfl]; exact hx
  · rw [← Real.norm_eq_abs]
    have h1 : |C i| ≤ ∑ j ∈ Finset.range (s + 1), |C j| :=
      Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega))
    linarith [hC i x, le_abs_self (C i)]
  · rcases not_and_or.1 hx with h | h
    · push_neg at h
      exact iteratedDeriv_eq_zero_of_neg (fun y hy => bump0_zero (Or.inl (by linarith))) i x h
    · push_neg at h
      exact iteratedDeriv_eq_zero_of_gt_one (fun y hy => bump0_zero (Or.inr (by linarith))) i x h

end PaperVerify.IM1

#print axioms PaperVerify.IM1.chi_exists
