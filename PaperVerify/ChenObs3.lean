import PaperVerify.ChenObs2

/-!
# Proposition 2.4: the integration-by-parts bound (Chen's (5.75))

`|∫₀ˣ e^{κ∫ₜˣP}(-κ/2) h(t) dt| ≤ H/(2b) + c₁(H'/(2b) + Hc₂/(2b²))` when `h(0) = 0`, `|h| ≤ H`,
`|h'| ≤ H'`, `Re P ≥ b`, `|P'| ≤ c₂` and `|e^{κ∫ₜˣP}| ≤ c₁`.
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory
open scoped Real

namespace PaperVerify.Chen

theorem ibp_bound {P P' : ℝ → ℂ} {hh hh' : ℝ → ℝ} {κ : ℂ} {X b c1 c2 H H' : ℝ}
    (hX : X ≤ 1) (hb : 0 < b) (hPc : Continuous P) (hPd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt P (P' t) t)
    (hP'c : ContinuousOn P' (Icc 0 1)) (hre : ∀ t ∈ Icc (0:ℝ) 1, b ≤ (P t).re)
    (hP' : ∀ t ∈ Icc (0:ℝ) 1, ‖P' t‖ ≤ c2)
    (hhc : ContinuousOn hh (Icc 0 1)) (hhd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt hh (hh' t) t)
    (hh'c : ContinuousOn hh' (Icc 0 1)) (hh0 : hh 0 = 0)
    (hH : ∀ t ∈ Icc 0 X, |hh t| ≤ H) (hH' : ∀ t ∈ Icc 0 X, |hh' t| ≤ H')
    {x : ℝ} (hx : x ∈ Icc 0 X)
    (hosc : ∀ t ∈ Icc 0 x, ‖cexp (κ * ∫ τ in t..x, P τ)‖ ≤ c1) :
    ‖∫ t in (0:ℝ)..x, cexp (κ * ∫ τ in t..x, P τ) * (-κ / 2 * hh t)‖ ≤
      H / (2 * b) + c1 * (H' / (2 * b) + H * c2 / (2 * b ^ 2)) := by
  have hx1 : x ≤ 1 := hx.2.trans hX
  have hsub : Icc 0 x ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hx1
  have hsubX : Icc 0 x ⊆ Icc 0 X := Icc_subset_Icc le_rfl hx.2
  have hP0 : ∀ t ∈ Icc (0:ℝ) 1, P t ≠ 0 := fun t ht h => by
    have := hre t ht; rw [h] at this; simp at this; linarith
  have hPn : ∀ t ∈ Icc (0:ℝ) 1, b ≤ ‖P t‖ := fun t ht => (hre t ht).trans (Complex.re_le_norm _)
  set v : ℝ → ℂ := fun t => cexp (κ * ∫ τ in t..x, P τ)
  set u : ℝ → ℂ := fun t => (hh t : ℂ) / (2 * P t)
  set u' : ℝ → ℂ := fun t => (hh' t : ℂ) / (2 * P t) - (hh t : ℂ) * (2 * P' t) / (2 * P t) ^ 2
  have hv : ∀ t, HasDerivAt v (-κ * P t * v t) t := fun t => by
    have h1 := (intervalIntegral.integral_hasDerivAt_left (hPc.intervalIntegrable t x)
      hPc.aestronglyMeasurable.stronglyMeasurableAtFilter hPc.continuousAt).const_mul κ
    exact (h1.cexp).congr_deriv (by simp only [v]; ring)
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun t => (hv t).continuousAt
  have hud : ∀ t ∈ Ioo (0:ℝ) x, HasDerivAt u (u' t) t := fun t ht => by
    have htI : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1, lt_of_lt_of_le ht.2 hx1⟩
    have := ((hhd t htI).ofReal_comp).div ((hPd t htI).const_mul 2)
      (mul_ne_zero two_ne_zero (hP0 t (Ioo_subset_Icc_self htI)))
    have hPt := hP0 t (Ioo_subset_Icc_self htI)
    exact this.congr_deriv (by simp only [u']; field_simp)
  have huc : ContinuousOn u (Icc 0 x) :=
    ((continuous_ofReal.comp_continuousOn hhc).div (continuousOn_const.mul hPc.continuousOn)
      fun t ht => mul_ne_zero two_ne_zero (hP0 t ht)).mono hsub
  have hu'c : ContinuousOn u' (Icc 0 x) := by
    refine (((continuous_ofReal.comp_continuousOn hh'c).div (continuousOn_const.mul hPc.continuousOn)
      fun t ht => mul_ne_zero two_ne_zero (hP0 t ht)).sub
      (((continuous_ofReal.comp_continuousOn hhc).mul (continuousOn_const.mul hP'c)).div
        ((continuousOn_const.mul hPc.continuousOn).pow 2) fun t ht =>
          pow_ne_zero 2 (mul_ne_zero two_ne_zero (hP0 t ht)))).mono hsub
  -- integration by parts
  have hibp := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := 0) (b := x) (u := u) (v := v)
    (u' := u') (v' := fun t => -κ * P t * v t)
    (by rw [uIcc_of_le hx.1]; exact huc) hvc.continuousOn
    (fun t ht => by rw [min_eq_left hx.1, max_eq_right hx.1] at ht; exact hud t ht)
    (fun t _ => hv t)
    (hu'c.intervalIntegrable_of_Icc hx.1)
    (((continuous_const.mul hPc).mul hvc).intervalIntegrable _ _)
  have e : ∫ t in (0:ℝ)..x, cexp (κ * ∫ τ in t..x, P τ) * (-κ / 2 * hh t) =
      ∫ t in (0:ℝ)..x, u t * (-κ * P t * v t) := by
    refine integral_congr fun t ht => ?_
    rw [uIcc_of_le hx.1] at ht
    have := hP0 t (hsub ht)
    simp only [u, v]; field_simp
  rw [e, hibp]
  have hv1 : v x = 1 := by simp [v]
  have hu0 : u 0 = 0 := by simp [u, hh0]
  rw [hv1, hu0, zero_mul, sub_zero, mul_one]
  have hc1 : 0 ≤ c1 := (norm_nonneg _).trans (hosc x ⟨hx.1, le_rfl⟩)
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH 0 ⟨le_rfl, hx.1.trans hx.2⟩)
  have hH'0 : 0 ≤ H' := (abs_nonneg _).trans (hH' 0 ⟨le_rfl, hx.1.trans hx.2⟩)
  -- the boundary term
  have hb1 : ‖u x‖ ≤ H / (2 * b) := by
    simp only [u]; rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
    exact div_le_div₀ hH0 (hH x hx) (mul_pos two_pos hb) (by linarith [hPn x (hsub ⟨hx.1, le_rfl⟩)])
  -- the integral term
  have hb2 : ‖∫ t in (0:ℝ)..x, u' t * v t‖ ≤ c1 * (H' / (2 * b) + H * c2 / (2 * b ^ 2)) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := c1 * (H' / (2 * b) + H * c2 / (2 * b ^ 2)))
      fun t ht => ?_).trans ?_
    · rw [uIoc_of_le hx.1] at ht
      have htI : t ∈ Icc 0 x := Ioc_subset_Icc_self ht
      have hPt := hPn t (hsub htI)
      rw [norm_mul, mul_comm]
      refine mul_le_mul (hosc t htI) ?_ (norm_nonneg _) hc1
      simp only [u']
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
        exact div_le_div₀ hH'0 (hH' t (hsubX htI)) (mul_pos two_pos hb) (by linarith)
      · rw [norm_div, norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs]
        have h1 : |hh t| * (2 * ‖P' t‖) ≤ H * (2 * c2) :=
          mul_le_mul (hH t (hsubX htI)) (by linarith [hP' t (hsub htI)]) (by positivity) hH0
        have h2 : (2 * b) ^ 2 ≤ (2 * ‖P t‖) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        calc |hh t| * (2 * ‖P' t‖) / (2 * ‖P t‖) ^ 2 ≤ H * (2 * c2) / (2 * b) ^ 2 :=
              div_le_div₀ (mul_nonneg hH0 (by linarith [norm_nonneg (P' t), hP' t (hsub htI)])) h1
                (pow_pos (mul_pos two_pos hb) 2) h2
          _ = H * c2 / (2 * b ^ 2) := by field_simp
    · rw [sub_zero, abs_of_nonneg hx.1]
      have hc20 : 0 ≤ c2 := (norm_nonneg _).trans (hP' 0 ⟨le_rfl, zero_le_one⟩)
      have : 0 ≤ c1 * (H' / (2 * b) + H * c2 / (2 * b ^ 2)) := by positivity
      nlinarith [hx.2, hX]
  exact (norm_sub_le _ _).trans (add_le_add hb1 hb2)

end PaperVerify.Chen
