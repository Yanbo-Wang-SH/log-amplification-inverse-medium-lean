import PaperVerify.LinExist5

/-!
# Existence of the truncated solution, step 1: the Riccati equation with given data

For a continuous `q` with `1 + q ≥ 0` and data `d` with `Re d > 0`, the Riccati equation
`p' = ik(1+q) - ik p²`, `p(0) = d`, has the global solution `p = W/(iU)` on `[0,1]`,
where `(U, W)` solves `U' = kW`, `W' = -k(1+q)U`, `U(0) = 1`, `W(0) = id`; the flux
`Im(conj U · W) = Re d > 0` is conserved, so `U ≠ 0` and `Re p = Re d/|U|² > 0`.
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory
open scoped ComplexConjugate Real

namespace PaperVerify.Chen

namespace Ex

/-- conservation of the flux `Im(conj U · W)` -/
theorem flux_const {U W : ℝ → ℂ} {k : ℝ} {n : ℝ → ℝ} (hU : ContinuousOn U (Icc 0 1))
    (hW : ContinuousOn W (Icc 0 1)) (hn : Continuous n)
    (hUd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt U (k * W x) x)
    (hWd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt W (-(k * ((n x : ℂ) * U x))) x) :
    ∀ x ∈ Icc (0:ℝ) 1, (conj (U x) * W x).im = (conj (U 0) * W 0).im := by
  intro x hx
  set G : ℝ → ℂ := fun y => conj (U y) * W y
  set G' : ℝ → ℂ := fun y => ((k * ‖W y‖ ^ 2 - k * n y * ‖U y‖ ^ 2 : ℝ) : ℂ)
  have hsub : Icc 0 x ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hx.2
  have hGc : ContinuousOn G (Icc 0 x) :=
    ((continuous_conj.comp_continuousOn hU).mul hW).mono hsub
  have hGd : ∀ y ∈ Ioo 0 x, HasDerivAt G (G' y) y := by
    intro y hy
    have hy1 : y ∈ Ioo (0:ℝ) 1 := ⟨hy.1, hy.2.trans_le hx.2⟩
    have h := ((hUd y hy1).star).mul (hWd y hy1)
    refine h.congr_deriv ?_
    simp only [G', star_def, map_mul, conj_ofReal]
    push_cast
    rw [← Complex.mul_conj', ← Complex.mul_conj']
    ring
  have hG'c : ContinuousOn G' (Icc 0 x) := by
    refine (continuous_ofReal.comp_continuousOn ?_)
    exact ((continuousOn_const.mul ((continuous_norm.comp_continuousOn hW).pow 2)).sub
      ((continuousOn_const.mul hn.continuousOn).mul ((continuous_norm.comp_continuousOn hU).pow 2))).mono hsub
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le hx.1 hGc hGd
    ((hG'c.mono (Icc_subset_Icc le_rfl le_rfl)).intervalIntegrable_of_Icc hx.1)
  have h0 : (∫ y in (0:ℝ)..x, G' y).im = 0 := by
    simp only [G']
    rw [intervalIntegral.integral_ofReal, ofReal_im]
  have : G x = G 0 + ∫ y in (0:ℝ)..x, G' y := by rw [hFTC]; ring
  show (G x).im = (G 0).im
  rw [this, add_im, h0, add_zero]

end Ex

end PaperVerify.Chen
