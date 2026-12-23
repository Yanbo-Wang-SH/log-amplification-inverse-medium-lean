import PaperVerify.TsExist11

/-!
# The main results of the observable-part paper without hypotheses (`m ≥ 4`)

The truncated solutions exist (`ts_exists4`, `m ≥ 4`), so Corollary 3.2, Theorem 3.12 and Theorem 3.8
hold with no assumption beyond the class of the media.
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory
open PaperVerify.RLM PaperVerify.Bao
open scoped ComplexConjugate Real

namespace PaperVerify.Chen

namespace Ex

/-- **Proposition 2.4 with existence**: for `m ≥ 4` the truncated solution exists and is
`C a^{1-m}`-close to the exact impedances and medium -/
theorem prop24_exists {a μ Q K : ℝ} {m : ℕ} {M : Med} (hZ : M.InZ μ Q)
    (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
    (hm : 4 ≤ m) (ha : max (Obs.a0 μ Q K m) (a6 μ Q K m) ≤ a) :
    ∃ T : TS a, (∀ k, T.d k = pz M.q k 0) ∧ ∀ x ∈ Icc (0:ℝ) 1,
      |T.q x - M.q x| ≤ Obs.cH μ Q K m / a ^ (m - 1) ∧ ∀ k, |k| ≤ a →
        ‖T.p x k - pz M.q k x‖ ≤ Obs.cD μ Q K m / 2 / a ^ (m - 1) ∧
        ‖T.pm x k - pm M k x‖ ≤ Obs.cD μ Q K m / 2 / a ^ (m - 1) := by
  obtain ⟨T, hT⟩ := ts_exists4 hZ hq hK hm ((le_max_right _ _).trans ha)
  exact ⟨T, hT, fun x hx => Obs.prop24 T hZ hq hK (by omega) ((le_max_left _ _).trans ha)
    (fun k _ => hT k) hx⟩

/-- **Corollary 3.2 (unconditional)** -/
theorem stab_uncond {a μ Q K : ℝ} {m : ℕ} {M Mt : Med} (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q)
    (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
    (hqt : ContDiff ℝ (m + 1) Mt.q) (hKt : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i Mt.q x| ≤ K)
    (hm : 4 ≤ m) (ha : max (Obs.a1 μ Q K m) (a6 μ Q K m) ≤ a) :
    ∀ x ∈ Icc (0:ℝ) 1, |M.q x - Mt.q x| ≤
      Lam (Obs.bC μ Q) (Obs.c1C μ Q K m) (Obs.c2C μ Q K m) (Obs.c5C μ Q K m) (1 + Q + Obs.cH μ Q K m) *
        Nk (fun k : ℝ => pz M.q k 0 - pz Mt.q k 0) a + 2 * Obs.cH μ Q K m * a ^ ((1:ℝ) - m) := by
  obtain ⟨T, hT⟩ := ts_exists4 hZ hq hK hm ((le_max_right _ _).trans ha)
  obtain ⟨Tt, hTt⟩ := ts_exists4 hZt hqt hKt hm ((le_max_right _ _).trans ha)
  exact Obs.stab_exact hZ hZt hq hK hqt hKt (by omega) ((le_max_left _ _).trans ha) T Tt hT hTt

/-- **Theorem 3.12 for the true media (unconditional)** -/
theorem Lp_uncond {a μ Q K δ p : ℝ} {m : ℕ} {M Mt : Med} (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q)
    (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
    (hqt : ContDiff ℝ (m + 1) Mt.q) (hKt : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i Mt.q x| ≤ K)
    (hm : 4 ≤ m) (ha : max (Obs.a1 μ Q K m) (a6 μ Q K m) ≤ a) (hp : 2 ≤ p)
    (hδ : ∀ k ∈ Icc (-a) a, ‖pz M.q k 0 - pz Mt.q k 0‖ ≤ δ) :
    (∫ x in (0:ℝ)..1, |M.q x - Mt.q x| ^ p) ^ (1 / p) ≤
      2 * (CLp (Obs.bC μ Q) (Obs.c1C μ Q K m) (Obs.c2C μ Q K m)
        (C3c (Obs.BC μ Q) (Obs.c3C μ Q K m) Q μ (1 + Q + Obs.cH μ Q K m) (Obs.cH μ Q K m) (Obs.cH' μ Q K m))
        (Obs.c5C μ Q K m) (1 + Q + Obs.cH μ Q K m)
        (Crc (Obs.bC μ Q) (Obs.c3C μ Q K m) Q μ (1 + Q + Obs.cH μ Q K m))
        (2 * Real.sqrt μ) (Decay.Cr0 μ K m * (1 + Med.Ebar μ Q)) * (p * δ + 1 / a ^ m)) +
      2 * (2 * (Obs.cH μ Q K m / a ^ (m - 1))) := by
  obtain ⟨T, hT⟩ := ts_exists4 hZ hq hK hm ((le_max_right _ _).trans ha)
  obtain ⟨Tt, hTt⟩ := ts_exists4 hZt hqt hKt hm ((le_max_right _ _).trans ha)
  exact Obs.thm_Lp_true_exact hZ hZt hq hK hqt hKt (by omega) ((le_max_left _ _).trans ha) T Tt hT hTt hp hδ

/-- **Theorem 3.8 (unconditional)**: the truncated solution and the solution of the linearized
system with data `ε⋆` exist, and the lower bound holds -/
theorem lower_uncond {a μ Q K δ : ℝ} {m : ℕ} {M : Med} (hZ : M.InZ μ Q)
    (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
    (hm : 4 ≤ m) (ha : max (Obs.a2 μ Q K m) (a6 μ Q K m) ≤ a) (hδ : 0 ≤ δ) :
    ∃ T : TS a, (∀ k, T.d k = pz M.q k 0) ∧ ∃ L : LinSol T (estar T (Obs.bC μ Q) δ),
    Bao.cL (Obs.bC μ Q) (Obs.BC μ Q) (Obs.c1C μ Q K m) (Obs.c2C μ Q K m) (Obs.c5C μ Q K m)
        (1 + Q + Obs.cH μ Q K m) (μ / 2) * δ * Real.log a -
      CLc (Obs.bC μ Q) (Obs.BC μ Q) (Obs.c1C μ Q K m) (Obs.c2C μ Q K m)
        (C3c (Obs.BC μ Q) (Obs.c3C μ Q K m) Q (μ / 2) (1 + Q + Obs.cH μ Q K m) (Obs.cH μ Q K m)
          (Obs.cH' μ Q K m))
        (Obs.c5C μ Q K m) (1 + Q + Obs.cH μ Q K m) (μ / 2)
        (Crc (Obs.bC μ Q) (Obs.c3C μ Q K m) Q (μ / 2) (1 + Q + Obs.cH μ Q K m)) (2 * Real.sqrt (μ / 2)) * δ ≤
      Real.sqrt (∫ x in (0:ℝ)..1, L.qd x ^ 2) := by
  obtain ⟨T, hT⟩ := ts_exists4 hZ hq hK hm ((le_max_right _ _).trans ha)
  exact ⟨T, hT, Obs.thm_lower_exists hZ hq hK (by omega) ((le_max_left _ _).trans ha) T hT hδ⟩

end Ex

end PaperVerify.Chen
