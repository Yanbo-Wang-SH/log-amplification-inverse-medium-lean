import PaperVerify.RsCrude
import PaperVerify.ChenObs8

/-!
# The integration-by-parts bound for the errors `e±` of a Riccati pair `RS`

A copy of `ep_le`/`em_le` (`ChenObs8.lean`) for the structure `RS` (no trace condition), with
`h = q_a - q` an arbitrary `C¹` function vanishing at `0`.  With a continuous induction this gives
`|e±| ≤ 2 C_e(H, H')` without the factor `a` of the crude bound (`RsCrude.lean`).
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory
open PaperVerify.RLM PaperVerify.Bao
open scoped ComplexConjugate Real

namespace PaperVerify.Chen

namespace RObs

variable {a : ℝ} (T : RS a) {M : Med} {μ Q : ℝ} (hZ : M.InZ μ Q)
include hZ

variable {hh' : ℝ → ℝ} (hhd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (hh T M) (hh' t) t)
  (hh'c : ContinuousOn hh' (Icc 0 1)) (hh0 : hh T M 0 = 0)
include hhd hh'c hh0

variable {X η Hb Hb' : ℝ} (hX : X ≤ 1) (hH : ∀ t ∈ Icc 0 X, |hh T M t| ≤ Hb)
  (hH' : ∀ t ∈ Icc 0 X, |hh' t| ≤ Hb')
include hX hH hH'

theorem ep_ibp {k : ℝ} (hk : |k| ≤ a) (hd : T.d k = pz M.q k 0)
    (He : ∀ t ∈ Icc 0 X, ‖epE T (M := M) k t‖ ≤ η) {x : ℝ} (hx : x ∈ Icc 0 X) :
    ‖epE T (M := M) k x‖ ≤ Obs.Ce μ Q Hb Hb' + Med.Ebar μ Q ^ 2 / μ * (a * η ^ 2) := by
  have hx1 : x ∈ Icc (0:ℝ) 1 := ⟨hx.1, hx.2.trans hX⟩
  have hE := Obs.Ebar_pos (M := M) hZ
  have hb : 0 < μ / Med.Ebar μ Q := div_pos hZ.hμ hE
  have hΦ : Continuous fun t => ΦpE M x k t := by
    have h3 := (cont_ΦpE hZ (M := M) x).comp (continuous_const.prodMk continuous_id :
      Continuous fun t : ℝ => ((k, t) : ℝ × ℝ))
    simp only [Function.comp_def] at h3
    exact h3
  have hhc := cont_hh T hZ
  have hec : Continuous fun t => epE T (M := M) k t :=
    (cont_epE T hZ).comp (continuous_const.prodMk continuous_id :
      Continuous fun t : ℝ => ((k, t) : ℝ × ℝ))
  rw [epE_rep T hZ hd hx1]
  have e1 : (∫ t in (0:ℝ)..x, ΦpE M x k t * (I * k * hh T M t - I * k * epE T (M := M) k t ^ 2)) =
      (∫ t in (0:ℝ)..x, cexp (-(2 * I * k) * ∫ τ in t..x, pzE M.q k τ) *
        (-(-(2 * I * k)) / 2 * hh T M t)) -
      ∫ t in (0:ℝ)..x, ΦpE M x k t * (I * k * epE T (M := M) k t ^ 2) := by
    rw [← intervalIntegral.integral_sub]
    · refine integral_congr fun t _ => ?_
      simp only [ΦpE]; ring
    · exact (hΦ.mul (continuous_const.mul (continuous_ofReal.comp hhc))).intervalIntegrable _ _
    · exact (hΦ.mul (continuous_const.mul (hec.pow 2))).intervalIntegrable _ _
  rw [e1]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine ibp_bound (P := fun τ => pzE M.q k τ)
      (P' := fun t => I * k * ((1 + M.q t : ℝ) : ℂ) - I * k * pzE M.q k t ^ 2) (hh' := hh')
      hX hb (pzE_cont_τ hZ k) (fun t ht => Obs.hasDerivAt_pzE hZ k ht) ?_ ?_ ?_ hhc.continuousOn
      hhd hh'c hh0 hH hH' hx ?_
    · exact (continuous_const.mul (continuous_ofReal.comp (continuous_const.add M.qc))).sub
        (continuous_const.mul ((pzE_cont_τ hZ k).pow 2)) |>.continuousOn
    · intro t ht; rw [pzE_eq k ht]; exact (pz_bound_real hZ k ht).2
    · intro t ht; rw [pzE_eq k ht]; exact deriv_bound_real hZ k ht
    · intro t ht
      exact norm_ΦpE hZ (M := M) (k := k) ⟨ht.1, ht.2.trans hx1.2⟩ hx1
  · have hC : ∀ t ∈ Set.uIoc (0:ℝ) x,
        ‖ΦpE M x k t * (I * k * epE T (M := M) k t ^ 2)‖ ≤ Med.Ebar μ Q ^ 2 / μ * (a * η ^ 2) := by
      intro t ht
      rw [uIoc_of_le hx.1] at ht
      have ht1 : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.trans hx1.2⟩
      have h1 := norm_ΦpE hZ (M := M) (k := k) ht1 hx1
      have h2 := He t ⟨ht.1.le, ht.2.trans hx.2⟩
      rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, norm_pow]
      have h3 : ‖epE T (M := M) k t‖ ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      have h4 : 0 ≤ Med.Ebar μ Q ^ 2 / μ := div_nonneg (sq_nonneg _) hZ.hμ.le
      have h5 : 0 ≤ a := (abs_nonneg k).trans hk
      gcongr
    have := norm_integral_le_of_norm_le_const hC
    refine this.trans ?_
    have h0 : 0 ≤ Med.Ebar μ Q ^ 2 / μ * (a * η ^ 2) := by
      have : 0 ≤ a := (abs_nonneg k).trans hk
      exact mul_nonneg (div_nonneg (sq_nonneg _) hZ.hμ.le) (mul_nonneg this (sq_nonneg _))
    rw [sub_zero, abs_of_nonneg hx.1]
    exact mul_le_of_le_one_right h0 hx1.2

theorem em_ibp {k : ℝ} (hk : |k| ≤ a)
    (He : ∀ t ∈ Icc 0 X, ‖emE T (M := M) k t‖ ≤ η) {x : ℝ} (hx : x ∈ Icc 0 X) :
    ‖emE T (M := M) k x‖ ≤ Obs.Ce μ Q Hb Hb' + Med.Ebar μ Q ^ 2 / μ * (a * η ^ 2) := by
  have hx1 : x ∈ Icc (0:ℝ) 1 := ⟨hx.1, hx.2.trans hX⟩
  have hE := Obs.Ebar_pos (M := M) hZ
  have hb : 0 < μ / Med.Ebar μ Q := div_pos hZ.hμ hE
  have hΦ : Continuous fun t => ΦmE M x k t := by
    have h3 := (cont_ΦmE hZ (M := M) x).comp (continuous_const.prodMk continuous_id :
      Continuous fun t : ℝ => ((k, t) : ℝ × ℝ))
    simp only [Function.comp_def] at h3
    exact h3
  have hhc := cont_hh T hZ
  have hec : Continuous fun t => emE T (M := M) k t :=
    (cont_emE T hZ).comp (continuous_const.prodMk continuous_id :
      Continuous fun t : ℝ => ((k, t) : ℝ × ℝ))
  have hPc := pzE_refl_cont_τ hZ k
  rw [emE_rep T hZ k hx1]
  have e1 : (∫ t in (0:ℝ)..x, ΦmE M x k t * (-(I * k * hh T M t) + I * k * emE T (M := M) k t ^ 2)) =
      (∫ t in (0:ℝ)..x, cexp (2 * I * k * ∫ τ in t..x, pzE (Med.refl M).q k (1 - τ)) *
        (-(2 * I * k) / 2 * hh T M t)) +
      ∫ t in (0:ℝ)..x, ΦmE M x k t * (I * k * emE T (M := M) k t ^ 2) := by
    rw [← intervalIntegral.integral_add]
    · refine integral_congr fun t _ => ?_
      simp only [ΦmE]; ring
    · exact (hΦ.mul (continuous_const.mul (continuous_ofReal.comp hhc))).intervalIntegrable _ _
    · exact (hΦ.mul (continuous_const.mul (hec.pow 2))).intervalIntegrable _ _
  rw [e1]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine ibp_bound (P := fun τ => pzE (Med.refl M).q k (1 - τ))
      (P' := fun t => -(I * k * ((1 + M.q t : ℝ) : ℂ)) + I * k * pzE (Med.refl M).q k (1 - t) ^ 2)
      (hh' := hh')
      hX hb hPc (fun t ht => Obs.hasDerivAt_pmE hZ k ht) ?_ ?_ ?_ hhc.continuousOn
      hhd hh'c hh0 hH hH' hx ?_
    · exact ((continuous_const.mul (continuous_ofReal.comp (continuous_const.add M.qc))).neg.add
        (continuous_const.mul (hPc.pow 2))).continuousOn
    · intro t ht
      have : pzE (Med.refl M).q k (1 - t) = pm M k t := by simp only [pm, pzE_eq k (mem_refl ht)]
      simp only [this]; exact (pm_bound_real hZ k ht).2
    · intro t ht
      have : pzE (Med.refl M).q k (1 - t) = pm M k t := by simp only [pm, pzE_eq k (mem_refl ht)]
      simp only [this]; exact pm_deriv_bound_real hZ k ht
    · intro t ht
      exact norm_ΦmE hZ (M := M) (k := k) ⟨ht.1, ht.2.trans hx1.2⟩ hx1
  · have hC : ∀ t ∈ Set.uIoc (0:ℝ) x,
        ‖ΦmE M x k t * (I * k * emE T (M := M) k t ^ 2)‖ ≤ Med.Ebar μ Q ^ 2 / μ * (a * η ^ 2) := by
      intro t ht
      rw [uIoc_of_le hx.1] at ht
      have ht1 : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.trans hx1.2⟩
      have h1 := norm_ΦmE hZ (M := M) (k := k) ht1 hx1
      have h2 := He t ⟨ht.1.le, ht.2.trans hx.2⟩
      rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, norm_pow]
      have h3 : ‖emE T (M := M) k t‖ ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      have h4 : 0 ≤ Med.Ebar μ Q ^ 2 / μ := div_nonneg (sq_nonneg _) hZ.hμ.le
      have h5 : 0 ≤ a := (abs_nonneg k).trans hk
      gcongr
    have := norm_integral_le_of_norm_le_const hC
    refine this.trans ?_
    have h0 : 0 ≤ Med.Ebar μ Q ^ 2 / μ * (a * η ^ 2) := by
      have : 0 ≤ a := (abs_nonneg k).trans hk
      exact mul_nonneg (div_nonneg (sq_nonneg _) hZ.hμ.le) (mul_nonneg this (sq_nonneg _))
    rw [sub_zero, abs_of_nonneg hx.1]
    exact mul_le_of_le_one_right h0 hx1.2

end RObs

namespace RObs

variable {a : ℝ} (T : RS a) {M : Med} {μ Q : ℝ} (hZ : M.InZ μ Q)
include hZ

/-- `|e₊| ≤ 2 C_e(H, H')` by continuous induction -/
theorem ep_sharp {hh' : ℝ → ℝ} (hhd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (hh T M) (hh' t) t)
    (hh'c : ContinuousOn hh' (Icc 0 1)) (hh0 : hh T M 0 = 0) {Hb Hb' : ℝ}
    (hH : ∀ t ∈ Icc (0:ℝ) 1, |hh T M t| ≤ Hb) (hH' : ∀ t ∈ Icc (0:ℝ) 1, |hh' t| ≤ Hb')
    (hCe : 0 < Obs.Ce μ Q Hb Hb')
    (hsm : Med.Ebar μ Q ^ 2 / μ * a * (2 * Obs.Ce μ Q Hb Hb') ≤ 1 / 4)
    {k : ℝ} (hk : |k| ≤ a) (hd : T.d k = pz M.q k 0) :
    ∀ x ∈ Icc (0:ℝ) 1, ‖epE T (M := M) k x‖ ≤ 2 * Obs.Ce μ Q Hb Hb' := by
  set c1 := Med.Ebar μ Q ^ 2 / μ
  have hc1 : 0 < c1 := div_pos (pow_pos (Obs.Ebar_pos (M := M) hZ) 2) hZ.hμ
  have ha : 0 ≤ a := (abs_nonneg k).trans hk
  set C := Obs.Ce μ Q Hb Hb'
  set η := 2 * C
  have hη : 0 < η := by positivity
  have hfc : ContinuousOn (fun x => ‖epE T (M := M) k x‖) (Icc 0 1) :=
    (continuous_norm.comp ((cont_epE T hZ).comp (continuous_const.prodMk continuous_id :
      Continuous fun t : ℝ => ((k, t) : ℝ × ℝ)))).continuousOn
  suffices h : ∀ ε > 0, ε ≤ η → ∀ x ∈ Icc (0:ℝ) 1, ‖epE T (M := M) k x‖ < η + ε by
    intro x hx
    by_contra hc; push_neg at hc
    have := h (min ((‖epE T (M := M) k x‖ - η) / 2) η) (lt_min (by linarith) hη) (min_le_right _ _) x hx
    have := min_le_left ((‖epE T (M := M) k x‖ - η) / 2) η
    linarith
  intro ε hε hεη
  refine fun x hx => cont_induction hfc ?_ ?_ x hx
  · have : epE T (M := M) k 0 = 0 := by
      rw [epE_eq T hZ ⟨le_rfl, zero_le_one⟩]; exact ep_zero T M hd
    simp only [this, norm_zero]; linarith
  · intro X hX P
    have hb := ep_ibp T hZ hhd hh'c hh0 hX.2 (fun t ht => hH t ⟨ht.1, ht.2.trans hX.2⟩)
      (fun t ht => hH' t ⟨ht.1, ht.2.trans hX.2⟩) hk hd P ⟨hX.1, le_rfl⟩
    refine lt_of_le_of_lt hb ?_
    have e2 : c1 * a * (η + ε) ≤ 1 / 2 := by
      have : c1 * a * η ≤ 1 / 4 := hsm
      nlinarith [mul_le_mul_of_nonneg_left hεη (by positivity : 0 ≤ c1 * a)]
    have e3 : c1 * (a * (η + ε) ^ 2) ≤ (η + ε) / 2 := by
      have := mul_le_mul_of_nonneg_right e2 (by linarith : 0 ≤ η + ε)
      nlinarith
    have : C = η / 2 := by simp only [η]; ring
    show C + c1 * (a * (η + ε) ^ 2) < η + ε
    linarith

/-- `|e₋| ≤ 2 C_e(H, H')` by continuous induction -/
theorem em_sharp {hh' : ℝ → ℝ} (hhd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (hh T M) (hh' t) t)
    (hh'c : ContinuousOn hh' (Icc 0 1)) (hh0 : hh T M 0 = 0) {Hb Hb' : ℝ}
    (hH : ∀ t ∈ Icc (0:ℝ) 1, |hh T M t| ≤ Hb) (hH' : ∀ t ∈ Icc (0:ℝ) 1, |hh' t| ≤ Hb')
    (hCe : 0 < Obs.Ce μ Q Hb Hb')
    (hsm : Med.Ebar μ Q ^ 2 / μ * a * (2 * Obs.Ce μ Q Hb Hb') ≤ 1 / 4)
    {k : ℝ} (hk : |k| ≤ a) :
    ∀ x ∈ Icc (0:ℝ) 1, ‖emE T (M := M) k x‖ ≤ 2 * Obs.Ce μ Q Hb Hb' := by
  set c1 := Med.Ebar μ Q ^ 2 / μ
  have hc1 : 0 < c1 := div_pos (pow_pos (Obs.Ebar_pos (M := M) hZ) 2) hZ.hμ
  have ha : 0 ≤ a := (abs_nonneg k).trans hk
  set C := Obs.Ce μ Q Hb Hb'
  set η := 2 * C
  have hη : 0 < η := by positivity
  have hfc : ContinuousOn (fun x => ‖emE T (M := M) k x‖) (Icc 0 1) :=
    (continuous_norm.comp ((cont_emE T hZ).comp (continuous_const.prodMk continuous_id :
      Continuous fun t : ℝ => ((k, t) : ℝ × ℝ)))).continuousOn
  suffices h : ∀ ε > 0, ε ≤ η → ∀ x ∈ Icc (0:ℝ) 1, ‖emE T (M := M) k x‖ < η + ε by
    intro x hx
    by_contra hc; push_neg at hc
    have := h (min ((‖emE T (M := M) k x‖ - η) / 2) η) (lt_min (by linarith) hη) (min_le_right _ _) x hx
    have := min_le_left ((‖emE T (M := M) k x‖ - η) / 2) η
    linarith
  intro ε hε hεη
  refine fun x hx => cont_induction hfc ?_ ?_ x hx
  · have : emE T (M := M) k 0 = 0 := by
      rw [emE_eq T hZ ⟨le_rfl, zero_le_one⟩]; exact em_zero T M k
    simp only [this, norm_zero]; linarith
  · intro X hX P
    have hb := em_ibp T hZ hhd hh'c hh0 hX.2 (fun t ht => hH t ⟨ht.1, ht.2.trans hX.2⟩)
      (fun t ht => hH' t ⟨ht.1, ht.2.trans hX.2⟩) hk P ⟨hX.1, le_rfl⟩
    refine lt_of_le_of_lt hb ?_
    have e2 : c1 * a * (η + ε) ≤ 1 / 2 := by
      have : c1 * a * η ≤ 1 / 4 := hsm
      nlinarith [mul_le_mul_of_nonneg_left hεη (by positivity : 0 ≤ c1 * a)]
    have e3 : c1 * (a * (η + ε) ^ 2) ≤ (η + ε) / 2 := by
      have := mul_le_mul_of_nonneg_right e2 (by linarith : 0 ≤ η + ε)
      nlinarith
    have : C = η / 2 := by simp only [η]; ring
    show C + c1 * (a * (η + ε) ^ 2) < η + ε
    linarith

end RObs

end PaperVerify.Chen
