import PaperVerify.LinExist3

/-!
# Existence of the solution of the linearized truncated system (eq:lin): assembly
-/

open MeasureTheory Set Filter Topology Complex intervalIntegral
open PaperVerify.Bao
open scoped Real ComplexConjugate

namespace PaperVerify.Chen

namespace Lin

variable {k0 : ℝ} (M : TS k0) {e : ℝ → ℂ}

lemma Ap_split (t s k : ℝ) : Ap M M t s k = Ap M M 0 s k - Ap M M 0 t k := by
  unfold Ap
  rw [← mul_sub, intervalIntegral.integral_interval_sub_left
    ((contP_k M M k).intervalIntegrable _ _) ((contP_k M M k).intervalIntegrable _ _)]

lemma Am_split (t s k : ℝ) : Am M M t s k = Am M M 0 s k - Am M M 0 t k := by
  unfold Am
  rw [← mul_sub, intervalIntegral.integral_interval_sub_left
    ((contPm_k M M k).intervalIntegrable _ _) ((contPm_k M M k).intervalIntegrable _ _)]

variable (qd : ℝ → ℝ) (hqd : Continuous qd)
include hqd

lemma hasDerivAt_linV (e : ℝ → ℂ) (k x : ℝ) :
    HasDerivAt (fun s => linV M e qd s k)
      (I * k * qd x - I * k * (M.p x k + M.p x k) * linV M e qd x k) x := by
  set A : ℝ → ℂ := fun s => Ap M M 0 s k with hA
  have hAc : Continuous A :=
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_Ap0 M M k s).continuousAt
  have hg : Continuous fun t => (qd t : ℂ) * cexp (A t) :=
    (continuous_ofReal.comp hqd).mul (Complex.continuous_exp.comp hAc)
  have hfac : ∀ s, linV M e qd s k =
      cexp (-A s) * (e k + I * k * ∫ t in (0:ℝ)..s, (qd t : ℂ) * cexp (A t)) := by
    intro s
    simp only [linV, hA]
    have : ∫ t in (0:ℝ)..s, (qd t : ℂ) * cexp (-Ap M M t s k) =
        cexp (-Ap M M 0 s k) * ∫ t in (0:ℝ)..s, (qd t : ℂ) * cexp (Ap M M 0 t k) := by
      rw [← intervalIntegral.integral_const_mul]
      refine integral_congr fun t _ => ?_
      rw [Ap_split M t s k, neg_sub, sub_eq_add_neg, Complex.exp_add]; ring
    rw [this]; ring
  have h1 := ((hasDerivAt_Ap0 M M k x).neg).cexp
  have h2 := ((hg.integral_hasStrictDerivAt 0 x).hasDerivAt.const_mul (I * (k : ℂ))).const_add (e k)
  have h3 := h1.mul h2
  rw [show (fun s => linV M e qd s k) = fun s =>
    cexp (-A s) * (e k + I * k * ∫ t in (0:ℝ)..s, (qd t : ℂ) * cexp (A t)) from funext hfac]
  refine h3.congr_deriv ?_
  rw [hfac x]
  have hexp : cexp (-A x) * cexp (A x) = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  simp only [hA] at hexp ⊢
  linear_combination (I * k * (qd x : ℂ)) * hexp

lemma hasDerivAt_linVm (k x : ℝ) :
    HasDerivAt (fun s => linVm M qd s k)
      (-(I * k * qd x) + I * k * (M.pm x k + M.pm x k) * linVm M qd x k) x := by
  set B : ℝ → ℂ := fun s => Am M M 0 s k with hB
  have hBc : Continuous B :=
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_Am0 M M k s).continuousAt
  have hg : Continuous fun t => (qd t : ℂ) * cexp (-B t) :=
    (continuous_ofReal.comp hqd).mul (Complex.continuous_exp.comp hBc.neg)
  have hfac : ∀ s, linVm M qd s k =
      -(I * k * (cexp (B s) * ∫ t in (0:ℝ)..s, (qd t : ℂ) * cexp (-B t))) := by
    intro s
    simp only [linVm, hB]
    have : ∫ t in (0:ℝ)..s, (qd t : ℂ) * cexp (Am M M t s k) =
        cexp (Am M M 0 s k) * ∫ t in (0:ℝ)..s, (qd t : ℂ) * cexp (-Am M M 0 t k) := by
      rw [← intervalIntegral.integral_const_mul]
      refine integral_congr fun t _ => ?_
      rw [Am_split M t s k, sub_eq_add_neg, Complex.exp_add]; ring
    rw [this]
  have h1 := (hasDerivAt_Am0 M M k x).cexp
  have h2 := (hg.integral_hasStrictDerivAt 0 x).hasDerivAt
  have h3 := ((h1.mul h2).const_mul (I * (k : ℂ))).neg
  rw [show (fun s => linVm M qd s k) = fun s =>
    -(I * k * (cexp (B s) * ∫ t in (0:ℝ)..s, (qd t : ℂ) * cexp (-B t))) from funext hfac]
  refine h3.congr_deriv ?_
  rw [hfac x]
  have hexp : cexp (B x) * cexp (-B x) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  simp only [hB] at hexp ⊢
  linear_combination (-(I * k * (qd x : ℂ))) * hexp

lemma cont_linV (he : Continuous e) : Continuous (Function.uncurry (linV M e qd)) := by
  have hA : Continuous fun z : ℝ × ℝ => Ap M M 0 z.1 z.2 :=
    cont_Ap_comp M M continuous_const continuous_fst continuous_snd
  have hF : Continuous (Function.uncurry fun (z : ℝ × ℝ) (t : ℝ) =>
      (qd t : ℂ) * cexp (-Ap M M t z.1 z.2)) :=
    (continuous_ofReal.comp (hqd.comp continuous_snd)).mul (Complex.continuous_exp.comp
      (cont_Ap_comp M M continuous_snd (continuous_fst.comp continuous_fst)
        (continuous_snd.comp continuous_fst)).neg)
  have hI := continuous_parametric_intervalIntegral_of_continuous (μ := volume) (a₀ := 0) hF
    (continuous_fst : Continuous fun z : ℝ × ℝ => z.1)
  exact ((he.comp continuous_snd).mul (Complex.continuous_exp.comp hA.neg)).add
    ((continuous_const.mul (continuous_ofReal.comp continuous_snd)).mul hI)

lemma cont_linVm : Continuous (Function.uncurry (linVm M qd)) := by
  have hF : Continuous (Function.uncurry fun (z : ℝ × ℝ) (t : ℝ) =>
      (qd t : ℂ) * cexp (Am M M t z.1 z.2)) :=
    (continuous_ofReal.comp (hqd.comp continuous_snd)).mul (Complex.continuous_exp.comp
      (cont_Am_comp M M continuous_snd (continuous_fst.comp continuous_fst)
        (continuous_snd.comp continuous_fst)))
  have hI := continuous_parametric_intervalIntegral_of_continuous (μ := volume) (a₀ := 0) hF
    (continuous_fst : Continuous fun z : ℝ × ℝ => z.1)
  exact ((continuous_const.mul (continuous_ofReal.comp continuous_snd)).mul hI).neg

omit hqd in
lemma Ap_zero (k : ℝ) : Ap M M 0 0 k = 0 := by simp [Ap]

end Lin

open Lin in
/-- **Existence for the linearized truncated system (eq:lin)** with symmetric continuous data -/
theorem linSol_exists {k0 : ℝ} (M : TS k0) (hS : Symm M) {e : ℝ → ℂ} (he : Continuous e)
    (hes : ∀ k, e (-k) = conj (e k)) : Nonempty (LinSol M e) := by
  have hEd := cont_EdE M M he
  have hK := cont_Kker M
  obtain ⟨qd, hqd, hV⟩ := volterra_exists
    (f := fun x => (1 + M.q x) * (2 / π * EdE M M e x).re) (c := fun x => 1 + M.q x)
    (κ := fun s t => (2 * I / π * Kker M M s t).re)
    ((continuous_const.add M.cq).mul (Complex.continuous_re.comp (continuous_const.mul hEd)))
    (continuous_const.add M.cq)
    (Complex.continuous_re.comp (continuous_const.mul hK))
  refine ⟨⟨linV M e qd, linVm M qd, qd, cont_linV M qd hqd he, cont_linVm M qd hqd, hqd,
    fun k x _ => hasDerivAt_linV M qd hqd e k x, fun k x _ => hasDerivAt_linVm M qd hqd k x,
    fun k => by simp [linV, Lin.Ap_zero M k], fun k => by simp [linVm], fun x hx => ?_⟩⟩
  rw [rep_lin' M qd hqd he hx]
  have hpos := M.pos x hx
  have hq : qd x / (1 + M.q x) = (2 / π * EdE M M e x).re +
      ∫ s in (0:ℝ)..x, ∫ t in (0:ℝ)..s, (2 * I / π * Kker M M s t).re * qd t := by
    rw [hV x hx]; field_simp
  rw [hq]
  have hE : (2 / π * EdE M M e x : ℂ) = (((2 / π * EdE M M e x).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [EdE_real M hS hes hx]
  have hsub : ∀ s ∈ uIcc (0:ℝ) x, s ∈ Icc (0:ℝ) 1 := fun s hs => by
    rw [uIcc_of_le hx.1] at hs; exact ⟨hs.1, hs.2.trans hx.2⟩
  have hKK : 2 * I / π * ∫ s in (0:ℝ)..x, ∫ t in (0:ℝ)..s, (qd t : ℂ) * Kker M M s t =
      ((∫ s in (0:ℝ)..x, ∫ t in (0:ℝ)..s, (2 * I / π * Kker M M s t).re * qd t : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
    refine integral_congr fun s hs => ?_
    have hs1 := hsub s hs
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
    refine integral_congr fun t ht => ?_
    have ht1 : t ∈ Icc (0:ℝ) 1 := by
      rw [uIcc_of_le hs1.1] at ht; exact ⟨ht.1, ht.2.trans hs1.2⟩
    have hr : (2 * I / π * Kker M M s t : ℂ) = (((2 * I / π * Kker M M s t).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [Kker_real M hS hs1 ht1]
    rw [ofReal_mul, ← hr]; ring
  rw [hKK]
  conv_rhs => rw [hE]
  push_cast; ring

end PaperVerify.Chen
