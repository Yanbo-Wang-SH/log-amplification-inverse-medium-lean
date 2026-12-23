import PaperVerify.ConcUnique
import PaperVerify.PlancherelL1L2

/-! # paper2, lem:conc — the Plancherel identity `∫_ℝ |Ĝ|² = π ‖G‖²_{L²(0,T)}` -/

open MeasureTheory Set FourierTransform
open scoped Real

namespace PaperVerify.ConcUnique

theorem conc_plancherel {T : ℝ} (hT : 0 ≤ T) {G : ℝ → ℂ}
    (hG : IntervalIntegrable G volume 0 T) (hG2 : MemLp ((Ioc 0 T).indicator G) 2) :
    ∫ k : ℝ, ‖F T G k‖ ^ 2 = π * ∫ θ in Ioc 0 T, ‖G θ‖ ^ 2 := by
  have hint : Integrable ((Ioc 0 T).indicator G) := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 hG
  have hpl := Plancherel.integral_norm_sq_fourier hint hG2
  have e1 : ∀ k : ℝ, F T G k = 𝓕 ((Ioc 0 T).indicator G) ((-π⁻¹) * k) := by
    intro k
    rw [fourier_indicator_eq hT]
    congr 1
    have : π ≠ 0 := Real.pi_ne_zero
    push_cast; field_simp
  simp_rw [e1]
  rw [Measure.integral_comp_mul_left (fun ξ => ‖𝓕 ((Ioc 0 T).indicator G) ξ‖ ^ 2) (-π⁻¹), hpl]
  have e2 : ∫ x, ‖(Ioc 0 T).indicator G x‖ ^ 2 = ∫ θ in Ioc 0 T, ‖G θ‖ ^ 2 := by
    rw [← integral_indicator measurableSet_Ioc]
    congr 1; ext x
    by_cases h : x ∈ Ioc 0 T <;> simp [h]
  rw [e2, inv_neg, abs_neg, inv_inv, abs_of_pos Real.pi_pos, smul_eq_mul]

end PaperVerify.ConcUnique
