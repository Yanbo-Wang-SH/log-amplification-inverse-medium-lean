import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Fubini on bounded boxes (infrastructure for prop:to)

For a bounded measurable `f` and a measurable set `S` contained in a box,
`∫ₓ∫ᵧ 1_S f = ∫ᵧ∫ₓ 1_S f`. -/

open MeasureTheory Set

namespace PaperVerify.TransOp

theorem swap_box {f : ℝ → ℝ → ℂ} {S : Set (ℝ × ℝ)} {a b c d M : ℝ}
    (hf : Measurable (Function.uncurry f)) (hM : ∀ x y, ‖f x y‖ ≤ M) (hS : MeasurableSet S)
    (hSbox : S ⊆ Icc a b ×ˢ Icc c d) :
    ∫ x, ∫ y, S.indicator (Function.uncurry f) (x, y) =
      ∫ y, ∫ x, S.indicator (Function.uncurry f) (x, y) := by
  apply integral_integral_swap (f := fun x y => S.indicator (Function.uncurry f) (x, y))
  show Integrable (S.indicator (Function.uncurry f)) (volume.prod volume)
  rw [integrable_indicator_iff hS]
  have hfin : (volume.prod volume) S ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono hSbox)
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp) (by simp)
  exact Measure.integrableOn_of_bounded hfin hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => hM p.1 p.2)

/-- Variant with the bound required only on `S`. -/
theorem swap_box' {f : ℝ → ℝ → ℂ} {S : Set (ℝ × ℝ)} {a b c d M : ℝ}
    (hf : Measurable (Function.uncurry f)) (hS : MeasurableSet S)
    (hM : ∀ p ∈ S, ‖Function.uncurry f p‖ ≤ M) (hSbox : S ⊆ Icc a b ×ˢ Icc c d) :
    ∫ x, ∫ y, S.indicator (Function.uncurry f) (x, y) =
      ∫ y, ∫ x, S.indicator (Function.uncurry f) (x, y) := by
  apply integral_integral_swap (f := fun x y => S.indicator (Function.uncurry f) (x, y))
  show Integrable (S.indicator (Function.uncurry f)) (volume.prod volume)
  rw [integrable_indicator_iff hS]
  have hfin : (volume.prod volume) S ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono hSbox)
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp) (by simp)
  exact Measure.integrableOn_of_bounded hfin hf.aestronglyMeasurable
    ((ae_restrict_mem hS).mono fun p hp => hM p hp)

end PaperVerify.TransOp
