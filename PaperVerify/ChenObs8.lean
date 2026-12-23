import PaperVerify.ChenObs7

/-!
# Proposition 2.4: the bounds for `e₊ = p₊^{(a)} - p₊` and `e₋ = p₋^{(a)} - p₋`
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory
open PaperVerify.RLM PaperVerify.Bao
open scoped ComplexConjugate Real

namespace PaperVerify.Chen

namespace Obs

/-- `h'` -/
noncomputable def dh {a : ℝ} (T : TS a) (M : Med) (t : ℝ) : ℝ :=
  (1 + T.q t) * ell' T M t + M.q1 t * hh T M t / (1 + M.q t)

/-- the constant of the integration by parts -/
noncomputable def Ce (μ Q H H' : ℝ) : ℝ :=
  H / (2 * (μ / Med.Ebar μ Q)) + Med.Ebar μ Q ^ 2 / μ *
    (H' / (2 * (μ / Med.Ebar μ Q)) + H * (Med.Hbar μ Q * (Med.Nbar Q + Med.Ebar μ Q)) /
      (2 * (μ / Med.Ebar μ Q) ^ 2))

variable {a : ℝ} (T : TS a) {M : Med} {μ Q : ℝ} (hZ : M.InZ μ Q)
include hZ

lemma Ebar_pos : 0 < Med.Ebar μ Q := by unfold Med.Ebar; positivity

lemma cont_dh : ContinuousOn (dh T M) (Icc 0 1) := by
  refine ((continuous_const.add T.cq).mul (cont_ell' T M hZ)).continuousOn.add ?_
  exact (M.hc1.mul (cont_hh T hZ)).continuousOn.div (continuous_const.add M.qc).continuousOn
    fun x _ => (onepq_pos M hZ x).ne'

lemma hasDerivAt_pzE (k : ℝ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun τ => pzE M.q k τ)
      (I * k * ((1 + M.q t : ℝ) : ℂ) - I * k * pzE M.q k t ^ 2) t := by
  have hψ := psi_ne_zero M.qc (UHP.hN hZ) (UHP.hqN hZ) (UHP.hpos hZ) (k := (k : ℂ)) (by simp)
    (Ioo_subset_Icc_self ht)
  have h := hasDerivAt_pz M.qc (UHP.hN hZ) (UHP.hqN hZ) (k : ℂ) ht.2 hψ
  rw [pzE_eq k (Ioo_subset_Icc_self ht)]
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with τ hτ using pzE_eq k hτ

lemma hasDerivAt_pmE (k : ℝ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun τ => pzE (Med.refl M).q k (1 - τ))
      (-(I * k * ((1 + M.q t : ℝ) : ℂ)) + I * k * pzE (Med.refl M).q k (1 - t) ^ 2) t := by
  have h := hasDerivAt_pm hZ (k := (k : ℂ)) (by simp) ht
  have e : ∀ τ ∈ Icc (0:ℝ) 1, pzE (Med.refl M).q k (1 - τ) = pm M k τ := fun τ hτ => by
    simp only [pm, pzE_eq k (mem_refl hτ)]
  rw [e t (Ioo_subset_Icc_self ht)]
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with τ hτ using e τ hτ

variable {X η Hb Hb' : ℝ} (hX : X ≤ 1) (hH : ∀ t ∈ Icc 0 X, |hh T M t| ≤ Hb)
  (hH' : ∀ t ∈ Icc 0 X, |dh T M t| ≤ Hb')
include hX hH hH'

theorem ep_le {k : ℝ} (hk : |k| ≤ a) (hd : T.d k = pz M.q k 0)
    (He : ∀ t ∈ Icc 0 X, ‖epE T (M := M) k t‖ ≤ η) {x : ℝ} (hx : x ∈ Icc 0 X) :
    ‖epE T (M := M) k x‖ ≤ Ce μ Q Hb Hb' + Med.Ebar μ Q ^ 2 / μ * (a * η ^ 2) := by
  have hx1 : x ∈ Icc (0:ℝ) 1 := ⟨hx.1, hx.2.trans hX⟩
  have hE := Ebar_pos (M := M) hZ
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
      (P' := fun t => I * k * ((1 + M.q t : ℝ) : ℂ) - I * k * pzE M.q k t ^ 2) (hh' := dh T M)
      hX hb (pzE_cont_τ hZ k) (fun t ht => hasDerivAt_pzE hZ k ht) ?_ ?_ ?_ hhc.continuousOn
      (fun t ht => hasDerivAt_hh' T M hZ ht) (cont_dh T hZ) (hh_zero T M) hH hH' hx ?_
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

theorem em_le {k : ℝ} (hk : |k| ≤ a)
    (He : ∀ t ∈ Icc 0 X, ‖emE T (M := M) k t‖ ≤ η) {x : ℝ} (hx : x ∈ Icc 0 X) :
    ‖emE T (M := M) k x‖ ≤ Ce μ Q Hb Hb' + Med.Ebar μ Q ^ 2 / μ * (a * η ^ 2) := by
  have hx1 : x ∈ Icc (0:ℝ) 1 := ⟨hx.1, hx.2.trans hX⟩
  have hE := Ebar_pos (M := M) hZ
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
      (hh' := dh T M)
      hX hb hPc (fun t ht => hasDerivAt_pmE hZ k ht) ?_ ?_ ?_ hhc.continuousOn
      (fun t ht => hasDerivAt_hh' T M hZ ht) (cont_dh T hZ) (hh_zero T M) hH hH' hx ?_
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

end Obs

end PaperVerify.Chen
