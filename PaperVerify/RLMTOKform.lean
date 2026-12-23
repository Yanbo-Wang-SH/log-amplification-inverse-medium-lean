import PaperVerify.RLMTOUnique

/-! # paper2, prop:to — the kernel form `ψ = e^{ikτ} + ∫ K e^{ikσ}`

With `K(τ,σ) = ½ B(τ,(σ-τ)/2)`, the function `ψ(τ) = e^{ikτ} m̃(τ)` reads
`ψ(τ) = e^{ikτ} + ∫_τ^{2T-τ} K(τ,σ) e^{ikσ} dσ`. -/

open MeasureTheory Set

namespace PaperVerify.TransOp

variable {V : ℝ → ℝ} {T : ℝ}

/-- The paper's kernel `K(τ,σ) = ½ B(τ,(σ-τ)/2)`. -/
noncomputable def Kker (V : ℝ → ℝ) (T τ σ : ℝ) : ℝ := Bfun V T τ ((σ - τ) / 2) / 2

theorem psi_K (k : ℝ) {τ : ℝ} (hτ : τ ≤ T) :
    Complex.exp (Complex.I * k * τ) * mt V T k τ = Complex.exp (Complex.I * k * τ) +
      ∫ σ in Ioc τ (2 * T - τ), (Kker V T τ σ : ℂ) * Complex.exp (Complex.I * k * σ) := by
  have h1 : τ ≤ 2 * T - τ := by linarith
  have h0 : (0:ℝ) ≤ T - τ := by linarith
  rw [← intervalIntegral.integral_of_le h1]
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℂ, f = fun y => ((Bfun V T τ y / 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * k * (τ + 2 * y)) := ⟨_, rfl⟩
  have hg : (fun σ : ℝ => (Kker V T τ σ : ℂ) * Complex.exp (Complex.I * k * σ)) =
      fun σ => f (σ / 2 - τ / 2) := by
    funext σ; rw [hf, Kker]
    have e1 : (σ - τ) / 2 = σ / 2 - τ / 2 := by ring
    have e2 : ((τ + 2 * (σ / 2 - τ / 2) : ℝ) : ℂ) = (σ : ℂ) := by push_cast; ring
    rw [e1]; push_cast at e2 ⊢; rw [e2]
  rw [hg, intervalIntegral.integral_comp_div_sub f (two_ne_zero' ℝ) (τ / 2)]
  have e1 : τ / 2 - τ / 2 = 0 := by ring
  have e2 : (2 * T - τ) / 2 - τ / 2 = T - τ := by ring
  rw [e1, e2, intervalIntegral.integral_of_le h0, mt, mul_add, mul_one, ← integral_const_mul,
    ← integral_smul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [hf]
  rw [Complex.real_smul]
  have e3 : Complex.I * (k : ℂ) * ((τ : ℂ) + 2 * (y : ℂ)) =
      Complex.I * k * τ + 2 * Complex.I * k * y := by ring
  push_cast
  rw [e3, Complex.exp_add]
  ring

end PaperVerify.TransOp
