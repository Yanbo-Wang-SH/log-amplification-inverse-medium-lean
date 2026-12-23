import PaperVerify.LinExist1

/-!
# Existence of the solution of the linearized truncated system (eq:lin)

For a truncated solution `M` with the symmetry `p(x,-k) = conj p(x,k)` and continuous data `e`
with `e(-k) = conj e(k)`, the linearized system has a solution (`LinSol`).
-/

open MeasureTheory Set Filter Topology Complex intervalIntegral
open PaperVerify.Bao
open scoped Real ComplexConjugate

namespace PaperVerify.Chen

namespace Lin

variable {k0 : ℝ} (M : TS k0) {e : ℝ → ℂ}

/-- `v₊` in Duhamel form -/
noncomputable def linV (M : TS k0) (e : ℝ → ℂ) (qd : ℝ → ℝ) (s k : ℝ) : ℂ :=
  e k * cexp (-Ap M M 0 s k) + I * k * ∫ t in (0:ℝ)..s, (qd t : ℂ) * cexp (-Ap M M t s k)
/-- `v₋` in Duhamel form -/
noncomputable def linVm (M : TS k0) (qd : ℝ → ℝ) (s k : ℝ) : ℂ :=
  -(I * k * ∫ t in (0:ℝ)..s, (qd t : ℂ) * cexp (Am M M t s k))

lemma linV_def (e : ℝ → ℂ) (qd : ℝ → ℝ) (s k : ℝ) : linV M e qd s k =
    e k * cexp (-Ap M M 0 s k) + I * k * ∫ t in (0:ℝ)..s, (qd t : ℂ) * cexp (-Ap M M t s k) := rfl
lemma linVm_def (qd : ℝ → ℝ) (s k : ℝ) : linVm M qd s k =
    -(I * k * ∫ t in (0:ℝ)..s, (qd t : ℂ) * cexp (Am M M t s k)) := rfl

variable (qd : ℝ → ℝ) (hqd : Continuous qd)
include hqd

lemma int_diff_lin' (he : Continuous e) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ∫ k in -k0..k0, (linV M e qd s k - linVm M qd s k) =
      (∫ k in -k0..k0, e k * cexp (-Ap M M 0 s k)) +
        I * ∫ t in (0:ℝ)..s, (qd t : ℂ) * Kker M M s t := by
  have hG : Continuous (Function.uncurry fun (t k : ℝ) =>
      I * (k : ℂ) * ((qd t : ℂ) * (cexp (-Ap M M t s k) + cexp (Am M M t s k)))) := by
    have h1 := cont_Ap_t M M s
    have h2 := cont_Am_t M M s
    exact (continuous_const.mul (continuous_ofReal.comp continuous_snd)).mul
      ((continuous_ofReal.comp (hqd.comp continuous_fst)).mul
        ((Complex.continuous_exp.comp h1.neg).add (Complex.continuous_exp.comp h2)))
  have hpt : ∀ k, linV M e qd s k - linVm M qd s k =
      e k * cexp (-Ap M M 0 s k) +
        ∫ t in (0:ℝ)..s, I * (k : ℂ) * ((qd t : ℂ) * (cexp (-Ap M M t s k) + cexp (Am M M t s k))) := by
    intro k
    have hu := linV_def M e qd s k
    have hv := linVm_def M qd s k
    have hi1 : IntervalIntegrable (fun t => (qd t : ℂ) * cexp (-Ap M M t s k)) volume 0 s :=
      ((continuous_ofReal.comp hqd).mul (Complex.continuous_exp.comp
        ((cont_Ap_t M M s).comp (continuous_id.prodMk continuous_const)).neg)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t => (qd t : ℂ) * cexp (Am M M t s k)) volume 0 s :=
      ((continuous_ofReal.comp hqd).mul (Complex.continuous_exp.comp
        ((cont_Am_t M M s).comp (continuous_id.prodMk continuous_const)))).intervalIntegrable _ _
    have : ∫ t in (0:ℝ)..s, I * (k : ℂ) * ((qd t : ℂ) * (cexp (-Ap M M t s k) + cexp (Am M M t s k))) =
        I * k * (∫ t in (0:ℝ)..s, (qd t : ℂ) * cexp (-Ap M M t s k)) +
          I * k * ∫ t in (0:ℝ)..s, (qd t : ℂ) * cexp (Am M M t s k) := by
      rw [← mul_add, ← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_const_mul]
      congr 1; funext t; ring
    rw [this]
    linear_combination hu - hv
  rw [intervalIntegral.integral_congr (g := fun k => e k * cexp (-Ap M M 0 s k) +
      ∫ t in (0:ℝ)..s, I * (k : ℂ) * ((qd t : ℂ) * (cexp (-Ap M M t s k) + cexp (Am M M t s k))))
      (fun k _ => hpt k)]
  have hA : Continuous fun (k : ℝ) => e k * cexp (-Ap M M 0 s k) :=
    he.mul (Complex.continuous_exp.comp (cont_Ap_comp M M continuous_const continuous_const continuous_id).neg)
  have hB : Continuous fun (k : ℝ) => ∫ t in (0:ℝ)..s,
      I * (k : ℂ) * ((qd t : ℂ) * (cexp (-Ap M M t s k) + cexp (Am M M t s k))) := by
    have h1 : Continuous fun w : ℝ × ℝ => Ap M M w.2 s w.1 :=
      cont_Ap_comp M M continuous_snd continuous_const continuous_fst
    have h2 : Continuous fun w : ℝ × ℝ => Am M M w.2 s w.1 :=
      cont_Am_comp M M continuous_snd continuous_const continuous_fst
    have hG' : Continuous fun w : ℝ × ℝ =>
        I * (w.1 : ℂ) * ((qd w.2 : ℂ) * (cexp (-Ap M M w.2 s w.1) + cexp (Am M M w.2 s w.1))) :=
      (continuous_const.mul (continuous_ofReal.comp continuous_fst)).mul
        ((continuous_ofReal.comp (hqd.comp continuous_snd)).mul
          ((Complex.continuous_exp.comp h1.neg).add (Complex.continuous_exp.comp h2)))
    exact continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hG' 0 s
  rw [intervalIntegral.integral_add (hA.intervalIntegrable _ _) (hB.intervalIntegrable _ _)]
  congr 1
  rw [← intervalIntegral_intervalIntegral_swap (integrableOn_of_cont hG _ _ _ _),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [Kker]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  congr 1; funext k; ring


theorem rep_lin' (he : Continuous e) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    2 / π * (∫ s in (0:ℝ)..x, ∫ k in -k0..k0, (linV M e qd s k - linVm M qd s k)) =
      2 / π * EdE M M e x + 2 * I / π * ∫ s in (0:ℝ)..x, ∫ t in (0:ℝ)..s, (qd t : ℂ) * Kker M M s t := by
  have hsub : ∀ s ∈ uIcc (0:ℝ) x, s ∈ Icc (0:ℝ) 1 := fun s hs => by
    rw [uIcc_of_le hx.1] at hs; exact ⟨hs.1, hs.2.trans hx.2⟩
  rw [intervalIntegral.integral_congr (fun s hs => int_diff_lin' M qd hqd he (hsub s hs))]
  have hA : Continuous fun s => ∫ k in -k0..k0, e k * cexp (-Ap M M 0 s k) :=
    continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (((he.comp continuous_snd).mul (Complex.continuous_exp.comp (cont_Ap_0 M M).neg)).congr
        fun _ => rfl) _ _
  have hB : Continuous fun s => ∫ t in (0:ℝ)..s, (qd t : ℂ) * Kker M M s t := by
    have hK : Continuous (Function.uncurry fun s t => (qd t : ℂ) * Kker M M s t) := by
      have : Continuous (Function.uncurry fun (z : ℝ × ℝ) (k : ℝ) =>
          (k : ℂ) * (cexp (-Ap M M z.2 z.1 k) + cexp (Am M M z.2 z.1 k))) := by
        have h1 : Continuous fun w : (ℝ × ℝ) × ℝ => Ap M M w.1.2 w.1.1 w.2 :=
          cont_Ap_comp M M (continuous_snd.comp continuous_fst) (continuous_fst.comp continuous_fst)
            continuous_snd
        have h2 : Continuous fun w : (ℝ × ℝ) × ℝ => Am M M w.1.2 w.1.1 w.2 :=
          cont_Am_comp M M (continuous_snd.comp continuous_fst) (continuous_fst.comp continuous_fst)
            continuous_snd
        exact (continuous_ofReal.comp continuous_snd).mul
          ((Complex.continuous_exp.comp h1.neg).add (Complex.continuous_exp.comp h2))
      have hKc : Continuous fun z : ℝ × ℝ => Kker M M z.1 z.2 :=
        continuous_parametric_intervalIntegral_of_continuous' (μ := volume) this _ _
      exact (continuous_ofReal.comp (hqd.comp continuous_snd)).mul hKc
    exact continuous_parametric_intervalIntegral_of_continuous (μ := volume) (a₀ := 0) hK continuous_id
  rw [intervalIntegral.integral_add (f := fun s => ∫ k in -k0..k0, e k * cexp (-Ap M M 0 s k))
    (g := fun s => I * ∫ t in (0:ℝ)..s, (qd t : ℂ) * Kker M M s t) (hA.intervalIntegrable _ _)
    ((continuous_const.mul hB).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  have hswap : ∫ s in (0:ℝ)..x, ∫ k in -k0..k0, e k * cexp (-Ap M M 0 s k) = EdE M M e x := by
    unfold EdE
    rw [intervalIntegral_intervalIntegral_swap (integrableOn_of_cont
      (F := fun s k => e k * cexp (-Ap M M 0 s k))
      ((he.comp continuous_snd).mul (Complex.continuous_exp.comp (cont_Ap_0 M M).neg)) _ _ _ _)]
    refine intervalIntegral.integral_congr fun k _ => ?_
    exact intervalIntegral.integral_const_mul _ _
  rw [hswap]
  ring


end Lin

end PaperVerify.Chen
