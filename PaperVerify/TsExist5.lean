import PaperVerify.TsExist4

/-!
# Existence of the truncated solution, step 5: the map `Ψ` preserves the tube `|ℓ| ≤ φ`
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory
open PaperVerify.RLM PaperVerify.Bao
open scoped ComplexConjugate Real

namespace PaperVerify.Chen

namespace Ex

/-- `F_ℓ(s) = ∫_{-a}^{a} (p₊ - p₋)(s,k) dk` for the pair driven by `q_ℓ` -/
noncomputable def Fl (M : Med) (ℓ : ℝ → ℝ) (a s : ℝ) : ℂ :=
  ∫ k in (-a)..a, (pE (qL M ℓ) (dM M) s k - pmE (qL M ℓ) s k)
/-- the map `Ψ(ℓ)(x) = (2/π) ∫₀ˣ Re F_ℓ - log(1+q(x))` -/
noncomputable def Psi (M : Med) (a : ℝ) (ℓ : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 / π * (∫ s in (0:ℝ)..x, (Fl M ℓ a s).re) - Real.log (1 + M.q x)

/-- constants -/
noncomputable def lam0 (μ Q K : ℝ) (m : ℕ) : ℝ := 2 * Obs.cA μ Q K m + 1
noncomputable def Phi0 (μ Q K : ℝ) (m : ℕ) (a : ℝ) : ℝ := 4 * (Obs.cTr μ Q K m + 1) / a ^ (m - 1)
noncomputable def phiL (μ Q K : ℝ) (m : ℕ) (a x : ℝ) : ℝ := Phi0 μ Q K m a * Real.exp (lam0 μ Q K m * cl x)
noncomputable def Hc (μ Q K : ℝ) (m : ℕ) (a : ℝ) : ℝ :=
  2 * (1 + Q) * Phi0 μ Q K m a * Real.exp (lam0 μ Q K m)
noncomputable def Gc (μ Q K : ℝ) (m : ℕ) : ℝ :=
  16 * (Med.Ebar μ Q ^ 2 / μ) * (1 + Q) * (Obs.cTr μ Q K m + 1) * Real.exp (lam0 μ Q K m)
noncomputable def a5 (μ Q K : ℝ) (m : ℕ) : ℝ :=
  max 1 (max (8 * (Obs.cTr μ Q K m + 1) * Real.exp (lam0 μ Q K m))
    (max (4 * (Med.Ebar μ Q ^ 2 / μ) * Gc μ Q K m) (8 / π * (Med.Ebar μ Q ^ 2 / μ) * Gc μ Q K m ^ 2)))

lemma cont_phiL (μ Q K : ℝ) (m : ℕ) (a : ℝ) : Continuous (phiL μ Q K m a) :=
  continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul cl_cont))

variable {M : Med} {μ Q : ℝ} (hZ : M.InZ μ Q)
  {K : ℝ} {m : ℕ} (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
include hZ hq hK

lemma lam0_pos : 0 < lam0 μ Q K m := by
  have := Obs.cA_pos hZ hq hK; unfold lam0; linarith

lemma phiL_nonneg {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 ≤ phiL μ Q K m a x := by
  have := Obs.cTr_nonneg hZ hq hK
  unfold phiL Phi0; positivity

lemma phiL_le_half (hm : 4 ≤ m) {a : ℝ} (ha : a5 μ Q K m ≤ a) (x : ℝ) : phiL μ Q K m a x ≤ 1 / 2 := by
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha
  have ha2 : 8 * (Obs.cTr μ Q K m + 1) * Real.exp (lam0 μ Q K m) ≤ a :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ha
  have hap : 0 < a := by linarith
  have hT := Obs.cTr_nonneg hZ hq hK
  have hl := lam0_pos hZ hq hK
  have hs : a ≤ a ^ (m - 1) := by
    calc a = a ^ 1 := (pow_one a).symm
      _ ≤ a ^ (m - 1) := pow_le_pow_right₀ ha1 (by omega)
  have he : Real.exp (lam0 μ Q K m * cl x) ≤ Real.exp (lam0 μ Q K m) :=
    Real.exp_le_exp.2 (by nlinarith [(cl_mem x).2, (cl_mem x).1])
  unfold phiL Phi0
  calc 4 * (Obs.cTr μ Q K m + 1) / a ^ (m - 1) * Real.exp (lam0 μ Q K m * cl x)
      ≤ 4 * (Obs.cTr μ Q K m + 1) / a * Real.exp (lam0 μ Q K m) := by
        gcongr
    _ ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hap]; linarith

end Ex

end PaperVerify.Chen
