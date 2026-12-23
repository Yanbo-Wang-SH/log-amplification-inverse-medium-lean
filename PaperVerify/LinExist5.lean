import PaperVerify.LinExist4

/-!
# Theorem 3.8 with the linearized solution constructed
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory
open PaperVerify.RLM PaperVerify.Bao
open scoped ComplexConjugate Real

namespace PaperVerify.Chen

namespace Obs

/-- **Theorem 3.8**: the linearized truncated system with data `ε⋆` has a solution, and its
reconstruction `q̇` satisfies the lower bound (no hypothesis on the solutions) -/
theorem thm_lower_exists {a μ Q K δ : ℝ} {m : ℕ} {M : Med} (hZ : M.InZ μ Q)
    (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
    (hm : 4 ≤ m) (ha : a2 μ Q K m ≤ a) (T : TS a) (hd : ∀ k, T.d k = pz M.q k 0) (hδ : 0 ≤ δ) :
    ∃ L : LinSol T (estar T (bC μ Q) δ),
    Bao.cL (bC μ Q) (BC μ Q) (c1C μ Q K m) (c2C μ Q K m) (c5C μ Q K m) (1 + Q + cH μ Q K m) (μ / 2) *
        δ * Real.log a -
      CLc (bC μ Q) (BC μ Q) (c1C μ Q K m) (c2C μ Q K m)
        (C3c (BC μ Q) (c3C μ Q K m) Q (μ / 2) (1 + Q + cH μ Q K m) (cH μ Q K m) (cH' μ Q K m))
        (c5C μ Q K m) (1 + Q + cH μ Q K m) (μ / 2)
        (Crc (bC μ Q) (c3C μ Q K m) Q (μ / 2) (1 + Q + cH μ Q K m)) (2 * Real.sqrt (μ / 2)) * δ ≤
      Real.sqrt (∫ x in (0:ℝ)..1, L.qd x ^ 2) := by
  have haA : a1 μ Q K m ≤ a := (le_max_left _ _).trans ha
  obtain ⟨-, hS, -, -⟩ := chen_pkg T hZ hq hK hm haA hd
  have hb : 0 < bC μ Q := by
    have := Ebar_pos (M := M) hZ; have := hZ.hμ; unfold bC; positivity
  obtain ⟨L⟩ := linSol_exists T hS (cont_estar T hb) (estar_symm T hS)
  exact ⟨L, thm_lower_exact hZ hq hK hm ha T hd hδ L⟩

end Obs

end PaperVerify.Chen
