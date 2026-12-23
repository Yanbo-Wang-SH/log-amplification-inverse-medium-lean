import PaperVerify.ChenKernel
import PaperVerify.BaoRep

/-!
# Proposition 2.4, preliminaries: Duhamel's formula and the error equations

For a truncated solution `T : TS a` with the exact data `T.d = d₊` on `[-a,a]`, the errors
`e₊ = T.p - p₊`, `e₋ = T.pm - p₋` satisfy `e₊' = ik h - 2ikp₊e₊ - ike₊²`,
`e₋' = -ik h + 2ikp₋e₋ + ike₋²` with `h = T.q - q`, and `e±(0) = 0`.
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory
open PaperVerify.RLM
open scoped ComplexConjugate Real

namespace PaperVerify.Chen

/-- **Duhamel's formula** with zero initial data -/
theorem duhamel {e A g : ℝ → ℂ} (he : ContinuousOn e (Icc 0 1)) (hA : ContinuousOn A (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt e (A x * e x + g x) x)
    (h0 : e 0 = 0) : ∀ x ∈ Icc (0:ℝ) 1, e x = ∫ t in (0:ℝ)..x, Phi A t / Phi A x * g t := by
  intro x hx
  have hsub : Icc 0 x ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hx.2
  have hPc := continuous_Phi hA
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le hx.1 ((hPc.continuousOn.mul he).mono hsub)
    (fun t ht => by
      have htI : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1, lt_of_lt_of_le ht.2 hx.2⟩
      have := (hasDerivAt_Phi hA t).mul (hd t htI)
      rw [ext01_eq (Ioo_subset_Icc_self htI)] at this
      exact this.congr_deriv (show _ = Phi A t * g t by ring))
    (((hPc.continuousOn.mul hg).mono hsub).intervalIntegrable_of_Icc hx.1)
  simp only [Pi.mul_apply, h0, mul_zero, sub_zero] at hFTC
  rw [show (∫ t in (0:ℝ)..x, Phi A t / Phi A x * g t) = (∫ t in (0:ℝ)..x, Phi A t * g t) / Phi A x by
    rw [← intervalIntegral.integral_div]; congr 1; funext t; ring, hFTC]
  field_simp [Phi_ne A x]

lemma Phi_ratio {A : ℝ → ℂ} {t x : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1)
    (hA : ContinuousOn A (Icc 0 1)) : Phi A t / Phi A x = cexp (∫ s in t..x, A s) := by
  have hc := ext01_cont hA
  rw [Phi, Phi, ← Complex.exp_sub]
  congr 1
  rw [show -(∫ s in (0:ℝ)..t, ext01 A s) - -(∫ s in (0:ℝ)..x, ext01 A s) = ∫ s in t..x, ext01 A s by
    rw [← intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 0 x) (hc.intervalIntegrable 0 t)]
    ring]
  exact integral_congr fun s hs => ext01_eq (uIcc_subset_Icc ht hx hs)

end PaperVerify.Chen
