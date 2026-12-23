import PaperVerify.BaoSharp

/-!
# Bao paper, §3.4: Lemma datah (the data difference of the spike is `O(δ')`, uniformly in `w`)

`d̃ - d = -ik ∫₀¹ h_w Φ` with `Φ' = ikΠΦ`; integration by parts and the odd kernel
`κ = L_w' = y/(y²+w²)` give `|d̃ - d| ≤ C_* δ'` for all real `k`.
Chen's bounds (`|Φ| ≤ c₁`, `|Π| ≥ 2b`, `|Π'| ≤ 2c₂`) enter as hypotheses.
-/

open MeasureTheory Set Filter Topology Complex intervalIntegral
open scoped Real

namespace PaperVerify.Bao

/-- `κ = L_w'` -/
noncomputable def kap (w y : ℝ) : ℝ := y / (y ^ 2 + w ^ 2)
/-- `κ'` -/
noncomputable def kap1 (w y : ℝ) : ℝ := (w ^ 2 - y ^ 2) / (y ^ 2 + w ^ 2) ^ 2

section kap
variable {w : ℝ} (hw : 0 < w)
include hw

lemma kpos (y : ℝ) : 0 < y ^ 2 + w ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg y) (pow_pos hw 2)

lemma hasDerivAt_Lw (y : ℝ) : HasDerivAt (Lw w) (kap w y) y := by
  have h := (((hasDerivAt_pow 2 y).add_const (w ^ 2)).log (kpos hw y).ne').div_const 2
  unfold Lw kap
  refine h.congr_deriv ?_
  field_simp; ring

lemma hasDerivAt_kap (y : ℝ) : HasDerivAt (kap w) (kap1 w y) y := by
  have h := (hasDerivAt_id y).div ((hasDerivAt_pow 2 y).add_const (w ^ 2)) (kpos hw y).ne'
  unfold kap kap1
  refine h.congr_deriv ?_
  simp only [id]; field_simp; ring

lemma cont_kap : Continuous (kap w) :=
  continuous_iff_continuousAt.2 fun y => (hasDerivAt_kap hw y).continuousAt

lemma cont_kap1 : Continuous (kap1 w) := by
  unfold kap1
  exact (continuous_const.sub (continuous_pow 2)).div (((continuous_pow 2).add continuous_const).pow 2)
    fun y => pow_ne_zero 2 (kpos hw y).ne'

lemma kap_neg (y : ℝ) : kap w (-y) = -kap w y := by unfold kap; rw [neg_sq]; ring

lemma abs_kap_mul (y : ℝ) : |kap w y| * |y| ≤ 1 := by
  unfold kap
  rw [abs_div, abs_of_pos (kpos hw y), div_mul_eq_mul_div, div_le_one (kpos hw y), ← abs_mul,
    abs_mul_self]
  nlinarith [sq_nonneg w]

lemma abs_kap_le {y : ℝ} (hy : y ≠ 0) : |kap w y| ≤ 1 / |y| := by
  rw [le_div_iff₀ (abs_pos.2 hy)]; exact abs_kap_mul hw y

lemma abs_kap1_le {y : ℝ} (hy : y ≠ 0) : |kap1 w y| ≤ 1 / y ^ 2 := by
  unfold kap1
  have h1 := kpos hw y
  have hy2 : 0 < y ^ 2 := by positivity
  rw [abs_div, abs_of_pos (pow_pos h1 2), div_le_div_iff₀ (pow_pos h1 2) hy2]
  have : |w ^ 2 - y ^ 2| ≤ y ^ 2 + w ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg w, sq_nonneg y]
  nlinarith [mul_le_mul_of_nonneg_right this hy2.le, sq_nonneg w]

end kap

/-- hypotheses of Lemma datah for one real frequency `k` (Chen's bounds for `Φ`, `Π`; the cut-off `χ`) -/
structure DatHyp (k xs a0 b c1 c2 D : ℝ) where
  Φ : ℝ → ℂ
  Pi : ℝ → ℂ
  Pi1 : ℝ → ℂ
  χ : ℝ → ℝ
  χ1 : ℝ → ℝ
  dΦ : ∀ t, HasDerivAt Φ (I * k * Pi t * Φ t) t
  dPi : ∀ t, HasDerivAt Pi (Pi1 t) t
  cPi1 : Continuous Pi1
  dχ : ∀ t, HasDerivAt χ (χ1 t) t
  cχ1 : Continuous χ1
  bΦ : ∀ t ∈ Icc (0:ℝ) 1, ‖Φ t‖ ≤ c1
  lPi : ∀ t, 2 * b ≤ ‖Pi t‖
  bPi1 : ∀ t ∈ Icc (0:ℝ) 1, ‖Pi1 t‖ ≤ 2 * c2
  χ0 : ∀ t, 0 ≤ χ t
  χle : ∀ t, χ t ≤ 1
  χone : ∀ t, |t - xs| ≤ a0 → χ t = 1
  χ1zero : ∀ t, |t - xs| ≤ a0 → χ1 t = 0
  bχ1 : ∀ t, |χ1 t| ≤ D
  χe0 : χ 0 = 0
  χe1 : χ 1 = 0

section dat
variable {k xs a0 b c1 c2 D : ℝ} (Hd : DatHyp k xs a0 b c1 c2 D) (hb : 0 < b)
include Hd hb

lemma Pi_ne (t : ℝ) : Hd.Pi t ≠ 0 := fun h => by
  have := Hd.lPi t; rw [h, norm_zero] at this; linarith

lemma cont_Φ : Continuous Hd.Φ := continuous_iff_continuousAt.2 fun t => (Hd.dΦ t).continuousAt
lemma cont_Pi : Continuous Hd.Pi := continuous_iff_continuousAt.2 fun t => (Hd.dPi t).continuousAt
lemma cont_χ : Continuous Hd.χ := continuous_iff_continuousAt.2 fun t => (Hd.dχ t).continuousAt

/-- `G = χΦ/Π` -/
noncomputable def Gf (t : ℝ) : ℂ := (Hd.χ t : ℂ) * Hd.Φ t / Hd.Pi t

lemma cont_Gf : Continuous (Gf Hd) := by
  unfold Gf
  exact ((continuous_ofReal.comp (cont_χ Hd hb)).mul (cont_Φ Hd hb)).div (cont_Pi Hd hb)
    fun t => Pi_ne Hd hb t

/-- the inner part: `|∫_{|t-x_*|≤ρ} κ(t-x_*) G(t) dt| ≤ 2M`, `ρ ≤ min(a₀, 1/|k|)` -/
lemma inner_est {w ρ : ℝ} (hw : 0 < w) (hk : 1 ≤ |k|) (hρ : 0 < ρ) (hρa : ρ ≤ a0) (hρk : ρ * |k| ≤ 1)
    (hxa : 0 ≤ xs - a0) (hxb : xs + a0 ≤ 1) :
    ‖∫ t in (xs - ρ)..(xs + ρ), (kap w (t - xs) : ℂ) * Gf Hd t‖ ≤
      2 * (c1 + c1 * (2 * c2) / (2 * b) ^ 2) := by
  set M := c1 + c1 * (2 * c2) / (2 * b) ^ 2
  have hc1 : 0 ≤ c1 := (norm_nonneg _).trans (Hd.bΦ 0 ⟨le_rfl, zero_le_one⟩)
  have hc2 : 0 ≤ c2 := by have := (norm_nonneg _).trans (Hd.bPi1 0 ⟨le_rfl, zero_le_one⟩); linarith
  have hM : 0 ≤ M := by positivity
  set F : ℝ → ℂ := fun t => (kap w (t - xs) : ℂ) * Gf Hd t
  have hF : Continuous F :=
    (continuous_ofReal.comp ((cont_kap hw).comp (continuous_id.sub continuous_const))).mul (cont_Gf Hd hb)
  -- reduce to `∫₀^ρ κ(y)(G(x_*+y) - G(x_*-y))`
  have hred : ∫ t in (xs - ρ)..(xs + ρ), F t =
      ∫ y in (0:ℝ)..ρ, (kap w y : ℂ) * (Gf Hd (xs + y) - Gf Hd (xs - y)) := by
    have hFp : Continuous fun y => F (xs + y) := hF.comp (continuous_const.add continuous_id)
    have hFm : Continuous fun y => F (xs + -y) := hF.comp (continuous_const.add continuous_neg)
    have h1 := intervalIntegral.integral_comp_add_left F xs (a := -ρ) (b := ρ)
    rw [show xs + -ρ = xs - ρ by ring] at h1
    rw [← h1, ← intervalIntegral.integral_add_adjacent_intervals (f := fun y => F (xs + y)) (b := 0)
      (hFp.intervalIntegrable _ _) (hFp.intervalIntegrable _ _)]
    have h2 := intervalIntegral.integral_comp_neg (a := 0) (b := ρ) (fun y => F (xs + y))
    simp only [neg_zero] at h2
    rw [← h2, ← intervalIntegral.integral_add (f := fun y => F (xs + -y)) (g := fun y => F (xs + y))
      (hFm.intervalIntegrable _ _) (hFp.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [F, add_sub_cancel_left, ← sub_eq_add_neg]
    rw [show xs - y - xs = -y by ring, kap_neg hw]
    push_cast; ring
  rw [hred]
  -- derivative bound for `Φ/Π` near `x_*`
  have hder : ∀ t, |t - xs| ≤ a0 → ‖I * k * Hd.Φ t - Hd.Φ t * Hd.Pi1 t / Hd.Pi t ^ 2‖ ≤ |k| * M := by
    intro t ht
    have ht01 : t ∈ Icc (0:ℝ) 1 := ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩
    have hΦ := Hd.bΦ t ht01
    have hP1 := Hd.bPi1 t ht01
    have hP := Hd.lPi t
    have h2 : ‖Hd.Φ t * Hd.Pi1 t / Hd.Pi t ^ 2‖ ≤ c1 * (2 * c2) / (2 * b) ^ 2 := by
      rw [norm_div, norm_mul, norm_pow]
      exact div_le_div₀ (by positivity) (mul_le_mul hΦ hP1 (norm_nonneg _) hc1) (by positivity)
        (pow_le_pow_left₀ (by positivity) hP 2)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have : c1 * (2 * c2) / (2 * b) ^ 2 ≤ |k| * (c1 * (2 * c2) / (2 * b) ^ 2) := by
      have : 0 ≤ c1 * (2 * c2) / (2 * b) ^ 2 := by positivity
      nlinarith
    simp only [M]; nlinarith [mul_le_mul_of_nonneg_left hΦ (abs_nonneg k)]
  have hmvt : ∀ y ∈ Icc (0:ℝ) ρ, ‖Gf Hd (xs + y) - Gf Hd (xs - y)‖ ≤ |k| * M * (2 * y) := by
    intro y hy
    have hseg : ∀ t ∈ Icc (xs - y) (xs + y), |t - xs| ≤ a0 := fun t ht => by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hy.2]
    have hd : ∀ t ∈ Icc (xs - y) (xs + y), HasDerivWithinAt (fun t => Hd.Φ t / Hd.Pi t)
        (I * k * Hd.Φ t - Hd.Φ t * Hd.Pi1 t / Hd.Pi t ^ 2) (Icc (xs - y) (xs + y)) t := fun t _ => by
      have := (Hd.dΦ t).div (Hd.dPi t) (Pi_ne Hd hb t)
      refine (this.congr_deriv ?_).hasDerivWithinAt
      have := Pi_ne Hd hb t
      field_simp
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd (fun t ht => hder t (hseg t ht))
      (convex_Icc _ _) (left_mem_Icc.2 (by linarith [hy.1])) (right_mem_Icc.2 (by linarith [hy.1]))
    have hy1 : |xs + y - xs| ≤ a0 := by rw [add_sub_cancel_left, abs_of_nonneg hy.1]; exact hy.2.trans hρa
    have hy2 : |xs - y - xs| ≤ a0 := by
      rw [show xs - y - xs = -y by ring, abs_neg, abs_of_nonneg hy.1]; exact hy.2.trans hρa
    have e1 : Gf Hd (xs + y) = Hd.Φ (xs + y) / Hd.Pi (xs + y) := by
      unfold Gf; rw [Hd.χone _ hy1]; simp only [ofReal_one, one_mul]
    have e2 : Gf Hd (xs - y) = Hd.Φ (xs - y) / Hd.Pi (xs - y) := by
      unfold Gf; rw [Hd.χone _ hy2]; simp only [ofReal_one, one_mul]
    rw [e1, e2]
    refine h.trans (le_of_eq ?_)
    rw [show xs + y - (xs - y) = 2 * y by ring, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hy.1] : (0:ℝ) ≤ 2 * y)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := ρ) (C := 2 * (|k| * M))
    (f := fun y => (kap w y : ℂ) * (Gf Hd (xs + y) - Gf Hd (xs - y))) fun y hy => by
      rw [uIoc_of_le hρ.le] at hy
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := hmvt y ⟨hy.1.le, hy.2⟩
      have h2 := abs_kap_mul hw y
      rw [abs_of_pos hy.1] at h2
      calc |kap w y| * ‖Gf Hd (xs + y) - Gf Hd (xs - y)‖ ≤ |kap w y| * (|k| * M * (2 * y)) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = 2 * (|k| * M) * (|kap w y| * y) := by ring
        _ ≤ 2 * (|k| * M) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2 * (|k| * M) := mul_one _
  refine this.trans ?_
  rw [sub_zero, abs_of_pos hρ]
  nlinarith [mul_le_mul_of_nonneg_left hρk hM]

end dat

section dat2
variable {k xs a0 b c1 c2 D : ℝ} (Hd : DatHyp k xs a0 b c1 c2 D) (hb : 0 < b)
include Hd hb

/-- the outer parts: integration by parts with `Φ = Φ'/(ikΠ)` on an interval `[α,β]` at distance
`≥ ρ` from `x_*` -/
lemma outer_est {w ρ α β J1 J2 E1 : ℝ} (hw : 0 < w) (hk : 1 ≤ |k|) (hαβ : α ≤ β) (hα0 : 0 ≤ α)
    (hβ1 : β ≤ 1) (hρ : 0 < ρ) (hfar : ∀ t ∈ Icc α β, ρ ≤ |t - xs|)
    (hbdry : |kap w (β - xs)| * Hd.χ β + |kap w (α - xs)| * Hd.χ α ≤ 1 / ρ)
    (hJ1 : ∫ t in α..β, 1 / (t - xs) ^ 2 ≤ J1) (hJ2 : ∫ t in α..β, 1 / |t - xs| ≤ J2)
    (hE1 : ∫ t in α..β, |Hd.χ1 t| * |kap w (t - xs)| ≤ E1) :
    ‖∫ t in α..β, (kap w (t - xs) : ℂ) * Gf Hd t‖ ≤
      1 / |k| * (c1 / (2 * b) ^ 2 * (1 / ρ) +
        c1 * (J1 / (2 * b) ^ 2 + E1 / (2 * b) ^ 2 + 2 * (2 * c2) / (2 * b) ^ 3 * J2)) := by
  have hk0 : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 fun h => by rw [h, abs_zero] at hk; linarith
  have hκ : I * (k : ℂ) ≠ 0 := mul_ne_zero I_ne_zero hk0
  have hc1 : 0 ≤ c1 := (norm_nonneg _).trans (Hd.bΦ 0 ⟨le_rfl, zero_le_one⟩)
  have hc2 : 0 ≤ c2 := by have := (norm_nonneg _).trans (Hd.bPi1 0 ⟨le_rfl, zero_le_one⟩); linarith
  have hsub : ∀ t ∈ Icc α β, t ∈ Icc (0:ℝ) 1 := fun t ht => ⟨hα0.trans ht.1, ht.2.trans hβ1⟩
  have hne : ∀ t ∈ Icc α β, t - xs ≠ 0 := fun t ht h => by
    have := hfar t ht; rw [h, abs_zero] at this; linarith
  have hPc := cont_Pi Hd hb
  have hPne := Pi_ne Hd hb
  -- `u = κχ/Π²`, `u' = (κ'χ + κχ')/Π² - 2κχΠ'/Π³`
  set u : ℝ → ℂ := fun t => (kap w (t - xs) * Hd.χ t : ℝ) / Hd.Pi t ^ 2
  set u' : ℝ → ℂ := fun t => ((kap1 w (t - xs) * Hd.χ t + kap w (t - xs) * Hd.χ1 t : ℝ)) / Hd.Pi t ^ 2 -
    2 * (kap w (t - xs) * Hd.χ t : ℝ) * Hd.Pi1 t / Hd.Pi t ^ 3
  have hu : ∀ t, HasDerivAt u (u' t) t := fun t => by
    have h1 : HasDerivAt (fun t => kap w (t - xs) * Hd.χ t)
        (kap1 w (t - xs) * Hd.χ t + kap w (t - xs) * Hd.χ1 t) t := by
      have hc := (hasDerivAt_kap hw (t - xs)).comp t ((hasDerivAt_id t).sub_const xs)
      have := hc.mul (Hd.dχ t)
      convert this using 1
      all_goals first | rfl | simp
    have h2 := (h1.ofReal_comp).div ((Hd.dPi t).pow 2) (pow_ne_zero 2 (hPne t))
    refine h2.congr_deriv ?_
    simp only [u', Pi.pow_apply]; have := hPne t; push_cast; field_simp
  have hu'c : Continuous u' := by
    simp only [u']
    have hk1 : Continuous fun t => kap1 w (t - xs) := (cont_kap1 hw).comp (continuous_id.sub continuous_const)
    have hk2 : Continuous fun t => kap w (t - xs) := (cont_kap hw).comp (continuous_id.sub continuous_const)
    refine ((continuous_ofReal.comp ((hk1.mul (cont_χ Hd hb)).add (hk2.mul Hd.cχ1))).div (hPc.pow 2)
      fun t => pow_ne_zero 2 (hPne t)).sub ?_
    exact ((continuous_const.mul (continuous_ofReal.comp (hk2.mul (cont_χ Hd hb)))).mul Hd.cPi1).div
      (hPc.pow 3) fun t => pow_ne_zero 3 (hPne t)
  have hΦc := cont_Φ Hd hb
  have hΦ'c : Continuous fun t => I * k * Hd.Pi t * Hd.Φ t := (continuous_const.mul hPc).mul hΦc
  -- `∫ κ G = (1/(ik)) ∫ u Φ'`
  have e1 : ∫ t in α..β, (kap w (t - xs) : ℂ) * Gf Hd t =
      (1 / (I * k)) * ∫ t in α..β, u t * (I * k * Hd.Pi t * Hd.Φ t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [u, Gf]; have := hPne t; push_cast; field_simp
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := α) (b := β) (u := u) (v := Hd.Φ)
    (u' := u') (v' := fun t => I * k * Hd.Pi t * Hd.Φ t) (fun t _ => hu t) (fun t _ => Hd.dΦ t)
    (hu'c.intervalIntegrable _ _) (hΦ'c.intervalIntegrable _ _)
  rw [e1, hibp]
  -- bounds
  have hP2 : ∀ t, (2 * b) ^ 2 ≤ ‖Hd.Pi t‖ ^ 2 := fun t => pow_le_pow_left₀ (by positivity) (Hd.lPi t) 2
  have hP3 : ∀ t, (2 * b) ^ 3 ≤ ‖Hd.Pi t‖ ^ 3 := fun t => pow_le_pow_left₀ (by positivity) (Hd.lPi t) 3
  have hb1 : ‖u β * Hd.Φ β - u α * Hd.Φ α‖ ≤ c1 / (2 * b) ^ 2 * (1 / ρ) := by
    have hu_le : ∀ t ∈ Icc (0:ℝ) 1, ‖u t * Hd.Φ t‖ ≤ |kap w (t - xs)| * Hd.χ t * (c1 / (2 * b) ^ 2) := by
      intro t ht
      simp only [u]
      rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Hd.χ0 t)]
      have h1 := Hd.bΦ t ht
      have h0 : 0 ≤ |kap w (t - xs)| * Hd.χ t := mul_nonneg (abs_nonneg _) (Hd.χ0 t)
      calc |kap w (t - xs)| * Hd.χ t / ‖Hd.Pi t‖ ^ 2 * ‖Hd.Φ t‖
          ≤ |kap w (t - xs)| * Hd.χ t / (2 * b) ^ 2 * c1 := by
            gcongr; exact Hd.lPi t
        _ = _ := by ring
    have hβ' := hu_le β (hsub β ⟨hαβ, le_rfl⟩)
    have hα' := hu_le α (hsub α ⟨le_rfl, hαβ⟩)
    refine (norm_sub_le _ _).trans ?_
    have : 0 ≤ c1 / (2 * b) ^ 2 := by positivity
    nlinarith
  have hb2 : ‖∫ t in α..β, u' t * Hd.Φ t‖ ≤
      c1 * (J1 / (2 * b) ^ 2 + E1 / (2 * b) ^ 2 + 2 * (2 * c2) / (2 * b) ^ 3 * J2) := by
    set g : ℝ → ℝ := fun t => c1 * (1 / (t - xs) ^ 2 / (2 * b) ^ 2 +
      |Hd.χ1 t| * |kap w (t - xs)| / (2 * b) ^ 2 + 2 * (2 * c2) / (2 * b) ^ 3 * (1 / |t - xs|))
    have hgc : ContinuousOn g (uIcc α β) := by
      rw [uIcc_of_le hαβ]
      have h1 : ContinuousOn (fun t : ℝ => 1 / (t - xs) ^ 2) (Icc α β) :=
        continuousOn_const.div ((continuous_id.sub continuous_const).pow 2).continuousOn
          fun t ht => pow_ne_zero 2 (hne t ht)
      have h2 : ContinuousOn (fun t : ℝ => 1 / |t - xs|) (Icc α β) :=
        continuousOn_const.div (continuous_id.sub continuous_const).abs.continuousOn
          fun t ht => abs_ne_zero.2 (hne t ht)
      have h3 : Continuous fun t => |Hd.χ1 t| * |kap w (t - xs)| :=
        Hd.cχ1.abs.mul ((cont_kap hw).comp (continuous_id.sub continuous_const)).abs
      exact continuousOn_const.mul (((h1.div_const _).add (h3.continuousOn.div_const _)).add
        (continuousOn_const.mul h2))
    refine (intervalIntegral.norm_integral_le_of_norm_le hαβ (ae_of_all _ fun t ht => ?_)
      hgc.intervalIntegrable).trans ?_
    · have ht' : t ∈ Icc α β := ⟨ht.1.le, ht.2⟩
      have ht01 := hsub t ht'
      have hy := hne t ht'
      simp only [u', g]
      rw [norm_mul]
      have hΦt := Hd.bΦ t ht01
      have hP1t := Hd.bPi1 t ht01
      have hA : ‖((kap1 w (t - xs) * Hd.χ t + kap w (t - xs) * Hd.χ1 t : ℝ) : ℂ) / Hd.Pi t ^ 2‖ ≤
          1 / (t - xs) ^ 2 / (2 * b) ^ 2 + |Hd.χ1 t| * |kap w (t - xs)| / (2 * b) ^ 2 := by
        rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← add_div]
        refine div_le_div₀ (by positivity) ?_ (by positivity) (hP2 t)
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (Hd.χ0 t)]
        have := abs_kap1_le hw hy
        have h1 : |kap1 w (t - xs)| * Hd.χ t ≤ 1 / (t - xs) ^ 2 :=
          (mul_le_mul_of_nonneg_left (Hd.χle t) (abs_nonneg _)).trans (by rw [mul_one]; exact this)
        linarith [mul_comm (|kap w (t - xs)|) (|Hd.χ1 t|)]
      have hB : ‖2 * ((kap w (t - xs) * Hd.χ t : ℝ) : ℂ) * Hd.Pi1 t / Hd.Pi t ^ 3‖ ≤
          2 * (2 * c2) / (2 * b) ^ 3 * (1 / |t - xs|) := by
        rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Hd.χ0 t)]
        have h1 : |kap w (t - xs)| * Hd.χ t ≤ 1 / |t - xs| :=
          (mul_le_mul_of_nonneg_left (Hd.χle t) (abs_nonneg _)).trans (by rw [mul_one]; exact abs_kap_le hw hy)
        have h2 : ‖(2:ℂ)‖ = 2 := by simp
        rw [h2]
        calc 2 * (|kap w (t - xs)| * Hd.χ t) * ‖Hd.Pi1 t‖ / ‖Hd.Pi t‖ ^ 3
            ≤ 2 * (1 / |t - xs|) * (2 * c2) / (2 * b) ^ 3 := by
              apply div_le_div₀ (by positivity) _ (by positivity) (hP3 t)
              exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hP1t (norm_nonneg _)
                (by positivity)
          _ = _ := by ring
      have := (norm_sub_le _ _).trans (add_le_add hA hB)
      calc ‖_‖ * ‖Hd.Φ t‖ ≤ (1 / (t - xs) ^ 2 / (2 * b) ^ 2 + |Hd.χ1 t| * |kap w (t - xs)| / (2 * b) ^ 2 +
            2 * (2 * c2) / (2 * b) ^ 3 * (1 / |t - xs|)) * c1 :=
            mul_le_mul this hΦt (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · simp only [g]
      have i1 : IntervalIntegrable (fun t : ℝ => 1 / (t - xs) ^ 2) volume α β :=
        (continuousOn_const.div ((continuous_id.sub continuous_const).pow 2).continuousOn
          fun t ht => pow_ne_zero 2 (hne t (by rwa [uIcc_of_le hαβ] at ht))).intervalIntegrable
      have i2 : IntervalIntegrable (fun t : ℝ => 1 / |t - xs|) volume α β :=
        (continuousOn_const.div (continuous_id.sub continuous_const).abs.continuousOn
          fun t ht => abs_ne_zero.2 (hne t (by rwa [uIcc_of_le hαβ] at ht))).intervalIntegrable
      have i3 : IntervalIntegrable (fun t => |Hd.χ1 t| * |kap w (t - xs)|) volume α β :=
        (Hd.cχ1.abs.mul ((cont_kap hw).comp (continuous_id.sub continuous_const)).abs).intervalIntegrable _ _
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add ((i1.div_const _).add
        (i3.div_const _)) (i2.const_mul _), intervalIntegral.integral_add (i1.div_const _) (i3.div_const _),
        intervalIntegral.integral_div, intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ hc1
      have : 0 ≤ 2 * (2 * c2) / (2 * b) ^ 3 := by positivity
      gcongr
  rw [norm_mul, norm_div, norm_one, show ‖I * (k : ℂ)‖ = |k| by simp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_sub_le _ _).trans (add_le_add hb1 hb2)

end dat2

/-! ### elementary integrals -/

lemma J1R {xs ρ : ℝ} (hρ : 0 < ρ) (h1 : xs + ρ ≤ 1) : ∫ t in (xs + ρ)..1, 1 / (t - xs) ^ 2 ≤ 1 / ρ := by
  have hne : ∀ t ∈ uIcc (xs + ρ) 1, t - xs ≠ 0 := fun t ht => by
    rw [uIcc_of_le h1] at ht; linarith [ht.1]
  have hd : ∀ t ∈ uIcc (xs + ρ) 1, HasDerivAt (fun t => -(1 / (t - xs))) (1 / (t - xs) ^ 2) t :=
    fun t ht => by
      have := (((hasDerivAt_id t).sub_const xs).inv (hne t ht)).neg
      refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [one_div])
      simp only [id]; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuousOn_const.div
    ((continuous_id.sub continuous_const).pow 2).continuousOn fun t ht => pow_ne_zero 2 (hne t ht)).intervalIntegrable)]
  have : 0 < 1 - xs := by linarith
  simp only [add_sub_cancel_left]
  have : 0 ≤ 1 / (1 - xs) := by positivity
  linarith

lemma J1L {xs ρ : ℝ} (hρ : 0 < ρ) (h0 : ρ ≤ xs) : ∫ t in (0:ℝ)..(xs - ρ), 1 / (t - xs) ^ 2 ≤ 1 / ρ := by
  have hle : (0:ℝ) ≤ xs - ρ := by linarith
  have hne : ∀ t ∈ uIcc 0 (xs - ρ), t - xs ≠ 0 := fun t ht => by
    rw [uIcc_of_le hle] at ht; linarith [ht.2]
  have hd : ∀ t ∈ uIcc 0 (xs - ρ), HasDerivAt (fun t => -(1 / (t - xs))) (1 / (t - xs) ^ 2) t :=
    fun t ht => by
      have := (((hasDerivAt_id t).sub_const xs).inv (hne t ht)).neg
      refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [one_div])
      simp only [id]; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuousOn_const.div
    ((continuous_id.sub continuous_const).pow 2).continuousOn fun t ht => pow_ne_zero 2 (hne t ht)).intervalIntegrable)]
  have hx : 0 < xs := by linarith
  rw [show xs - ρ - xs = -ρ by ring, zero_sub]
  have : 0 ≤ 1 / xs := by positivity
  rw [div_neg, div_neg, neg_neg]
  linarith

lemma J2R {xs ρ : ℝ} (hρ : 0 < ρ) (h1 : xs + ρ ≤ 1) (hx : 0 ≤ xs) :
    ∫ t in (xs + ρ)..1, 1 / |t - xs| ≤ Real.log (1 / ρ) := by
  have hpos : ∀ t ∈ uIcc (xs + ρ) 1, 0 < t - xs := fun t ht => by
    rw [uIcc_of_le h1] at ht; linarith [ht.1]
  rw [intervalIntegral.integral_congr (g := fun t => 1 / (t - xs)) fun t ht => by
    simp only [abs_of_pos (hpos t ht)]]
  rw [intervalIntegral.integral_comp_sub_right (fun t => 1 / t) xs, add_sub_cancel_left,
    integral_one_div_of_pos hρ (by linarith)]
  rw [one_div, Real.log_inv, Real.log_div (by linarith) hρ.ne']
  have := Real.log_nonpos (by linarith) (show 1 - xs ≤ 1 by linarith)
  linarith

lemma J2L {xs ρ : ℝ} (hρ : 0 < ρ) (h0 : ρ ≤ xs) (hx1 : xs ≤ 1) :
    ∫ t in (0:ℝ)..(xs - ρ), 1 / |t - xs| ≤ Real.log (1 / ρ) := by
  have hle : (0:ℝ) ≤ xs - ρ := by linarith
  have hneg : ∀ t ∈ uIcc 0 (xs - ρ), t - xs < 0 := fun t ht => by
    rw [uIcc_of_le hle] at ht; linarith [ht.2]
  rw [intervalIntegral.integral_congr (g := fun t => 1 / (xs - t)) fun t ht => by
    simp only [abs_of_neg (hneg t ht), neg_sub]]
  rw [intervalIntegral.integral_comp_sub_left (fun t => 1 / t) xs, sub_sub_cancel, sub_zero,
    integral_one_div_of_pos hρ (by linarith)]
  rw [one_div, Real.log_inv, Real.log_div (by linarith) hρ.ne']
  have := Real.log_nonpos (by linarith) hx1
  linarith

/-! ### the bound on `I = ∫ κ(t-x_*) χΦ/Π` -/

/-- the constant of the outer parts -/
noncomputable def Cout (a0 b c1 c2 D : ℝ) : ℝ :=
  c1 / (2 * b) ^ 2 * (1 / a0) +
    c1 * (1 / a0 / (2 * b) ^ 2 + D / a0 / (2 * b) ^ 2 + 2 * (2 * c2) / (2 * b) ^ 3 * (1 + Real.log (1 / a0)))

section dat3
variable {k xs a0 b c1 c2 D : ℝ} (Hd : DatHyp k xs a0 b c1 c2 D) (hb : 0 < b)
include Hd hb

lemma E1_bound {w α β : ℝ} (hw : 0 < w) (hαβ : α ≤ β) (hlen : β - α ≤ 1) (ha0 : 0 < a0) :
    ∫ t in α..β, |Hd.χ1 t| * |kap w (t - xs)| ≤ D / a0 := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (Hd.bχ1 0)
  have := intervalIntegral.integral_mono_on (f := fun t => |Hd.χ1 t| * |kap w (t - xs)|) hαβ
    ((Hd.cχ1.abs.mul ((cont_kap hw).comp (continuous_id.sub continuous_const)).abs).intervalIntegrable
      (μ := volume) _ _)
    (intervalIntegrable_const (c := D / a0)) fun t _ => by
      show |Hd.χ1 t| * |kap w (t - xs)| ≤ D / a0
      by_cases h : |t - xs| ≤ a0
      · rw [Hd.χ1zero t h, abs_zero, zero_mul]; positivity
      · push Not at h
        have hy : t - xs ≠ 0 := fun e => by rw [e, abs_zero] at h; linarith
        have h1 := abs_kap_le hw hy
        have h2 : 1 / |t - xs| ≤ 1 / a0 := one_div_le_one_div_of_le ha0 h.le
        calc |Hd.χ1 t| * |kap w (t - xs)| ≤ D * (1 / a0) :=
              mul_le_mul (Hd.bχ1 t) (h1.trans h2) (abs_nonneg _) hD
          _ = D / a0 := by ring
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  have : 0 ≤ D / a0 := by positivity
  nlinarith

/-- `|I| ≤ 2M + 2C_out`, uniformly in `w` and `|k| ≥ 1` -/
theorem I_bound {w : ℝ} (hw : 0 < w) (hk : 1 ≤ |k|) (ha0 : 0 < a0) (ha1 : a0 ≤ 1)
    (hxa : 0 ≤ xs - a0) (hxb : xs + a0 ≤ 1) :
    ‖∫ t in (0:ℝ)..1, (kap w (t - xs) : ℂ) * Gf Hd t‖ ≤
      2 * (c1 + c1 * (2 * c2) / (2 * b) ^ 2) + 2 * Cout a0 b c1 c2 D := by
  have hkp : 0 < |k| := by linarith
  set ρ := min a0 (1 / |k|)
  have hρ : 0 < ρ := lt_min ha0 (by positivity)
  have hρa : ρ ≤ a0 := min_le_left _ _
  have hρk : ρ * |k| ≤ 1 := by
    have : ρ ≤ 1 / |k| := min_le_right _ _
    rwa [le_div_iff₀ hkp] at this
  have hc1 : 0 ≤ c1 := (norm_nonneg _).trans (Hd.bΦ 0 ⟨le_rfl, zero_le_one⟩)
  have hc2 : 0 ≤ c2 := by have := (norm_nonneg _).trans (Hd.bPi1 0 ⟨le_rfl, zero_le_one⟩); linarith
  have hD : 0 ≤ D := (abs_nonneg _).trans (Hd.bχ1 0)
  set F : ℝ → ℂ := fun t => (kap w (t - xs) : ℂ) * Gf Hd t
  have hF : Continuous F :=
    (continuous_ofReal.comp ((cont_kap hw).comp (continuous_id.sub continuous_const))).mul (cont_Gf Hd hb)
  have hsplit : ∫ t in (0:ℝ)..1, F t = (∫ t in (0:ℝ)..(xs - ρ), F t) +
      (∫ t in (xs - ρ)..(xs + ρ), F t) + ∫ t in (xs + ρ)..1, F t := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)]
  -- `(1/|k|)(1/ρ) ≤ 1/a₀`, `(1/|k|) log(1/ρ) ≤ 1 + log(1/a₀)`
  have hX : 1 / |k| * (1 / ρ) ≤ 1 / a0 := by
    rcases le_total a0 (1 / |k|) with h | h
    · rw [show ρ = a0 from min_eq_left h]
      have : 1 / |k| ≤ 1 := by rw [div_le_one hkp]; exact hk
      calc 1 / |k| * (1 / a0) ≤ 1 * (1 / a0) := by gcongr
        _ = 1 / a0 := one_mul _
    · rw [show ρ = 1 / |k| from min_eq_right h, one_div_one_div, one_div_mul_cancel hkp.ne']
      rw [le_div_iff₀ ha0]; linarith
  have hlog : Real.log (1 / ρ) ≤ Real.log (1 / a0) + Real.log |k| := by
    rw [← Real.log_mul (by positivity) hkp.ne']
    refine Real.log_le_log (by positivity) ?_
    rcases le_total a0 (1 / |k|) with h | h
    · rw [show ρ = a0 from min_eq_left h]; nlinarith [one_div_pos.2 ha0]
    · rw [show ρ = 1 / |k| from min_eq_right h, one_div_one_div]
      have : 1 ≤ 1 / a0 := by rw [le_div_iff₀ ha0]; linarith
      nlinarith
  have hZ : 1 / |k| * Real.log (1 / ρ) ≤ 1 + Real.log (1 / a0) := by
    have hla : 0 ≤ Real.log (1 / a0) := Real.log_nonneg (by rw [le_div_iff₀ ha0]; linarith)
    have hlk : Real.log |k| ≤ |k| := (Real.log_le_sub_one_of_pos hkp).trans (by linarith)
    have hik : 1 / |k| ≤ 1 := by rw [div_le_one hkp]; exact hk
    have hikp : 0 < 1 / |k| := by positivity
    calc 1 / |k| * Real.log (1 / ρ) ≤ 1 / |k| * (Real.log (1 / a0) + Real.log |k|) :=
          mul_le_mul_of_nonneg_left hlog hikp.le
      _ = 1 / |k| * Real.log (1 / a0) + Real.log |k| / |k| := by ring
      _ ≤ 1 * Real.log (1 / a0) + 1 := by
          gcongr
          rw [div_le_one hkp]; exact hlk
      _ = _ := by ring
  have hY : 1 / |k| ≤ 1 := by rw [div_le_one hkp]; exact hk
  -- the outer bound, in a common form
  have hout : ∀ J1 J2 E1 : ℝ, J1 ≤ 1 / ρ → J2 ≤ Real.log (1 / ρ) → E1 ≤ D / a0 → 0 ≤ E1 →
      1 / |k| * (c1 / (2 * b) ^ 2 * (1 / ρ) +
        c1 * (J1 / (2 * b) ^ 2 + E1 / (2 * b) ^ 2 + 2 * (2 * c2) / (2 * b) ^ 3 * J2)) ≤ Cout a0 b c1 c2 D := by
    intro J1 J2 E1 h1 h2 h3 h4
    have hb2 : 0 < (2 * b) ^ 2 := by positivity
    have hb3 : 0 < (2 * b) ^ 3 := by positivity
    have e : 1 / |k| * (c1 / (2 * b) ^ 2 * (1 / ρ) +
        c1 * (J1 / (2 * b) ^ 2 + E1 / (2 * b) ^ 2 + 2 * (2 * c2) / (2 * b) ^ 3 * J2)) =
        c1 / (2 * b) ^ 2 * (1 / |k| * (1 / ρ)) + c1 * ((1 / |k| * J1) / (2 * b) ^ 2 +
          (1 / |k| * E1) / (2 * b) ^ 2 + 2 * (2 * c2) / (2 * b) ^ 3 * (1 / |k| * J2)) := by ring
    rw [e]; unfold Cout
    have hik0 : 0 ≤ 1 / |k| := by positivity
    have q1 : 1 / |k| * J1 ≤ 1 / a0 := (mul_le_mul_of_nonneg_left h1 hik0).trans hX
    have q2 : 1 / |k| * E1 ≤ D / a0 := (mul_le_mul_of_nonneg_right hY h4).trans (by linarith)
    have q3 : 1 / |k| * J2 ≤ 1 + Real.log (1 / a0) := (mul_le_mul_of_nonneg_left h2 hik0).trans hZ
    gcongr
  have hρx : ρ ≤ xs := by linarith
  have hρ1 : xs + ρ ≤ 1 := by linarith
  have hkapρ : |kap w ρ| ≤ 1 / ρ := by
    have := abs_kap_le hw hρ.ne'; rwa [abs_of_pos hρ] at this
  -- right outer part
  have hR := outer_est Hd hb (α := xs + ρ) (β := 1) (ρ := ρ) (J1 := 1 / ρ) (J2 := Real.log (1 / ρ))
    (E1 := D / a0) hw hk hρ1 (by linarith) le_rfl hρ
    (fun t ht => by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1])
    (by rw [Hd.χe1, mul_zero, zero_add, add_sub_cancel_left]
        exact (mul_le_mul_of_nonneg_left (Hd.χle _) (abs_nonneg _)).trans (by rw [mul_one]; exact hkapρ))
    (J1R hρ hρ1) (J2R hρ hρ1 (by linarith)) (E1_bound Hd hb hw hρ1 (by linarith) ha0)
  -- left outer part
  have hL := outer_est Hd hb (α := 0) (β := xs - ρ) (ρ := ρ) (J1 := 1 / ρ) (J2 := Real.log (1 / ρ))
    (E1 := D / a0) hw hk (by linarith) le_rfl (by linarith) hρ
    (fun t ht => by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2])
    (by rw [Hd.χe0, mul_zero, add_zero, show xs - ρ - xs = -ρ by ring, kap_neg hw, abs_neg]
        exact (mul_le_mul_of_nonneg_left (Hd.χle _) (abs_nonneg _)).trans (by rw [mul_one]; exact hkapρ))
    (J1L hρ hρx) (J2L hρ hρx (by linarith)) (E1_bound Hd hb hw (by linarith) (by linarith) ha0)
  have hI := inner_est Hd hb hw hk hρ hρa hρk hxa hxb
  have hDa : 0 ≤ D / a0 := by positivity
  have hRb := hR.trans (hout _ _ _ le_rfl le_rfl le_rfl hDa)
  have hLb := hL.trans (hout _ _ _ le_rfl le_rfl le_rfl hDa)
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  simp only [F] at *
  linarith

end dat3

/-- the constant `C_*` of Lemma datah -/
noncomputable def Cstar (a0 b c1 c2 D : ℝ) : ℝ :=
  max (4 * c1) (c1 * (D * (1 + Real.log (1 / a0))) / (2 * b) +
    (2 * (c1 + c1 * (2 * c2) / (2 * b) ^ 2) + 2 * Cout a0 b c1 c2 D) + c1 * (2 * c2) / (2 * b) ^ 2 * 4)

section dat4
variable {k xs a0 b c1 c2 D : ℝ} (Hd : DatHyp k xs a0 b c1 c2 D) (hb : 0 < b)
include Hd hb

lemma hasDerivAt_hspike {δ' w : ℝ} (hw : 0 < w) (t : ℝ) :
    HasDerivAt (hspike Hd.χ δ' w xs)
      (δ' * (Hd.χ1 t * Lw w (t - xs) + Hd.χ t * kap w (t - xs))) t := by
  have h1 : HasDerivAt (fun y => Lw w (y - xs)) (kap w (t - xs)) t :=
    HasDerivAt.comp_sub_const t xs (hasDerivAt_Lw hw (t - xs))
  have h2 := ((Hd.dχ t).const_mul δ').mul h1
  unfold hspike
  exact h2.congr_deriv (by ring)

/-- **Lemma datah** (core estimate): `|-ik ∫₀¹ h_w Φ| ≤ C_* δ'` for every real `k`, uniformly in `w` -/
theorem datah {δ' w : ℝ} (hw : 0 < w) (hw2 : w ≤ 1 / 2) (hδ : 0 ≤ δ') (ha0 : 0 < a0) (ha1 : a0 ≤ 1)
    (hxa : 0 ≤ xs - a0) (hxb : xs + a0 ≤ 1) :
    ‖-(I * k) * ∫ t in (0:ℝ)..1, (hspike Hd.χ δ' w xs t : ℂ) * Hd.Φ t‖ ≤ Cstar a0 b c1 c2 D * δ' := by
  have hc1 : 0 ≤ c1 := (norm_nonneg _).trans (Hd.bΦ 0 ⟨le_rfl, zero_le_one⟩)
  have hc2 : 0 ≤ c2 := by have := (norm_nonneg _).trans (Hd.bPi1 0 ⟨le_rfl, zero_le_one⟩); linarith
  have hD : 0 ≤ D := (abs_nonneg _).trans (Hd.bχ1 0)
  have hχc := cont_χ Hd hb
  have hhc : Continuous (hspike Hd.χ δ' w xs) := cont_hspike hχc hw
  have hL1 := hsize_L1 (xs := xs) (δ' := δ') (w := w) hχc Hd.χ0 Hd.χle hw hw2 hδ (by linarith) (by linarith)
  have hΦc := cont_Φ Hd hb
  have hPc := cont_Pi Hd hb
  have hPne := Pi_ne Hd hb
  -- `‖∫ h f‖ ≤ C ∫|h|` for `‖f‖ ≤ C` on `[0,1]`
  have hbnd : ∀ (f : ℝ → ℂ) (C : ℝ), 0 ≤ C → (∀ t ∈ Icc (0:ℝ) 1, ‖f t‖ ≤ C) →
      ‖∫ t in (0:ℝ)..1, (hspike Hd.χ δ' w xs t : ℂ) * f t‖ ≤ C * (4 * δ') := by
    intro f C hC hf
    have hgi : IntervalIntegrable (fun t => |hspike Hd.χ δ' w xs t| * C) volume 0 1 :=
      (hhc.abs.mul continuous_const).intervalIntegrable _ _
    have hpt : ∀ᵐ t ∂volume, t ∈ Ioc (0:ℝ) 1 →
        ‖(hspike Hd.χ δ' w xs t : ℂ) * f t‖ ≤ |hspike Hd.χ δ' w xs t| * C := by
      refine ae_of_all _ fun t ht => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hf t ⟨ht.1.le, ht.2⟩) (abs_nonneg _)
    refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one hpt hgi).trans ?_
    rw [intervalIntegral.integral_mul_const, mul_comm]
    exact mul_le_mul_of_nonneg_left hL1 hC
  rcases le_or_gt |k| 1 with hk | hk
  · -- `|k| ≤ 1`
    rw [norm_mul, norm_neg, show ‖I * (k : ℂ)‖ = |k| by simp]
    have := hbnd Hd.Φ c1 hc1 Hd.bΦ
    calc |k| * ‖∫ t in (0:ℝ)..1, (hspike Hd.χ δ' w xs t : ℂ) * Hd.Φ t‖ ≤ 1 * (c1 * (4 * δ')) :=
          mul_le_mul hk this (norm_nonneg _) zero_le_one
      _ = 4 * c1 * δ' := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hδ
  · -- `|k| ≥ 1`: integrate by parts once
    have hk1 : 1 ≤ |k| := hk.le
    set h := hspike Hd.χ δ' w xs
    set h1 : ℝ → ℝ := fun t => δ' * (Hd.χ1 t * Lw w (t - xs) + Hd.χ t * kap w (t - xs))
    have hh : ∀ t, HasDerivAt h (h1 t) t := hasDerivAt_hspike Hd hb hw
    have hh1c : Continuous h1 := continuous_const.mul ((Hd.cχ1.mul ((cont_Lw hw).comp
      (continuous_id.sub continuous_const))).add (hχc.mul ((cont_kap hw).comp (continuous_id.sub continuous_const))))
    set u : ℝ → ℂ := fun t => (h t : ℂ) / Hd.Pi t
    set u' : ℝ → ℂ := fun t => (h1 t : ℂ) / Hd.Pi t - (h t : ℂ) * Hd.Pi1 t / Hd.Pi t ^ 2
    have hu : ∀ t, HasDerivAt u (u' t) t := fun t => by
      have := ((hh t).ofReal_comp).div (Hd.dPi t) (hPne t)
      refine this.congr_deriv ?_
      simp only [u']; have := hPne t; field_simp
    have hu'c : Continuous u' :=
      ((continuous_ofReal.comp hh1c).div hPc hPne).sub
        (((continuous_ofReal.comp hhc).mul Hd.cPi1).div (hPc.pow 2) fun t => pow_ne_zero 2 (hPne t))
    have hΦ'c : Continuous fun t => I * k * Hd.Pi t * Hd.Φ t := (continuous_const.mul hPc).mul hΦc
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1) (u := u) (v := Hd.Φ)
      (u' := u') (v' := fun t => I * k * Hd.Pi t * Hd.Φ t) (fun t _ => hu t) (fun t _ => Hd.dΦ t)
      (hu'c.intervalIntegrable _ _) (hΦ'c.intervalIntegrable _ _)
    have hh0 : h 0 = 0 := by simp [h, hspike, Hd.χe0]
    have hh1 : h 1 = 0 := by simp [h, hspike, Hd.χe1]
    have e1 : ∫ t in (0:ℝ)..1, u t * (I * k * Hd.Pi t * Hd.Φ t) =
        I * k * ∫ t in (0:ℝ)..1, (h t : ℂ) * Hd.Φ t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [u]; have := hPne t; field_simp
    rw [e1] at hibp
    simp only [u, hh0, hh1, ofReal_zero, zero_div, zero_mul, sub_zero, zero_sub] at hibp
    have hkey : -(I * k) * ∫ t in (0:ℝ)..1, (h t : ℂ) * Hd.Φ t = ∫ t in (0:ℝ)..1, u' t * Hd.Φ t := by
      rw [neg_mul, hibp, neg_neg]
    rw [hkey]
    -- split `u'Φ`
    have hsplit : ∀ t, u' t * Hd.Φ t = (δ' : ℂ) * (((Hd.χ1 t * Lw w (t - xs) : ℝ) : ℂ) / Hd.Pi t * Hd.Φ t) +
        (δ' : ℂ) * ((kap w (t - xs) : ℂ) * Gf Hd t) - (h t : ℂ) * (Hd.Pi1 t / Hd.Pi t ^ 2 * Hd.Φ t) := by
      intro t; simp only [u', h1, Gf]; have := hPne t; push_cast; field_simp
    have i1 : Continuous fun t => (δ' : ℂ) * (((Hd.χ1 t * Lw w (t - xs) : ℝ) : ℂ) / Hd.Pi t * Hd.Φ t) :=
      continuous_const.mul (((continuous_ofReal.comp (Hd.cχ1.mul ((cont_Lw hw).comp
        (continuous_id.sub continuous_const)))).div hPc hPne).mul hΦc)
    have i2 : Continuous fun t => (δ' : ℂ) * ((kap w (t - xs) : ℂ) * Gf Hd t) :=
      continuous_const.mul ((continuous_ofReal.comp ((cont_kap hw).comp (continuous_id.sub continuous_const))).mul
        (cont_Gf Hd hb))
    have i3 : Continuous fun t => (h t : ℂ) * (Hd.Pi1 t / Hd.Pi t ^ 2 * Hd.Φ t) :=
      (continuous_ofReal.comp hhc).mul ((Hd.cPi1.div (hPc.pow 2) fun t => pow_ne_zero 2 (hPne t)).mul hΦc)
    rw [intervalIntegral.integral_congr (fun t _ => hsplit t)]
    rw [intervalIntegral.integral_sub (f := fun t => (δ' : ℂ) * (((Hd.χ1 t * Lw w (t - xs) : ℝ) : ℂ) /
        Hd.Pi t * Hd.Φ t) + (δ' : ℂ) * ((kap w (t - xs) : ℂ) * Gf Hd t))
      (g := fun t => (h t : ℂ) * (Hd.Pi1 t / Hd.Pi t ^ 2 * Hd.Φ t))
      ((i1.add i2).intervalIntegrable _ _) (i3.intervalIntegrable _ _),
      intervalIntegral.integral_add (f := fun t => (δ' : ℂ) * (((Hd.χ1 t * Lw w (t - xs) : ℝ) : ℂ) /
        Hd.Pi t * Hd.Φ t)) (g := fun t => (δ' : ℂ) * ((kap w (t - xs) : ℂ) * Gf Hd t))
      (i1.intervalIntegrable _ _) (i2.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    -- three bounds
    have hlogA : 0 ≤ Real.log (1 / a0) := Real.log_nonneg (by rw [le_div_iff₀ ha0]; linarith)
    have hA1 : ‖∫ t in (0:ℝ)..1, ((Hd.χ1 t * Lw w (t - xs) : ℝ) : ℂ) / Hd.Pi t * Hd.Φ t‖ ≤
        c1 * (D * (1 + Real.log (1 / a0))) / (2 * b) := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
        (C := c1 * (D * (1 + Real.log (1 / a0))) / (2 * b))
        (f := fun t => ((Hd.χ1 t * Lw w (t - xs) : ℝ) : ℂ) / Hd.Pi t * Hd.Φ t) fun t ht => by
          rw [uIoc_of_le zero_le_one] at ht
          have ht01 : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2⟩
          have hy1 : |t - xs| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
          have hcl : |Hd.χ1 t * Lw w (t - xs)| ≤ D * (1 + Real.log (1 / a0)) := by
            by_cases hy : |t - xs| ≤ a0
            · rw [Hd.χ1zero t hy, zero_mul, abs_zero]; positivity
            · push Not at hy
              have hne : t - xs ≠ 0 := fun e => by rw [e, abs_zero] at hy; linarith
              have hlo := Lw_ge_log hw hne
              have hup := Lw_upper hw hw2 hy1
              have hl54 : Real.log (5 / 4) / 2 ≤ 1 := by
                have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 5 / 4 by norm_num); linarith
              have hlog : -Real.log (1 / a0) ≤ Real.log (t - xs) := by
                rw [one_div, Real.log_inv, neg_neg]
                calc Real.log a0 ≤ Real.log |t - xs| := Real.log_le_log ha0 hy.le
                  _ = Real.log (t - xs) := Real.log_abs _
              rw [abs_mul]
              exact mul_le_mul (Hd.bχ1 t) (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _) hD
          rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs]
          calc |Hd.χ1 t * Lw w (t - xs)| / ‖Hd.Pi t‖ * ‖Hd.Φ t‖
              ≤ D * (1 + Real.log (1 / a0)) / (2 * b) * c1 := by
                gcongr
                · exact Hd.lPi t
                · exact Hd.bΦ t ht01
            _ = _ := by ring
      simpa using this
    have hA2 := I_bound Hd hb hw hk1 ha0 ha1 hxa hxb
    have hA3 : ‖∫ t in (0:ℝ)..1, (h t : ℂ) * (Hd.Pi1 t / Hd.Pi t ^ 2 * Hd.Φ t)‖ ≤
        c1 * (2 * c2) / (2 * b) ^ 2 * (4 * δ') :=
      hbnd _ _ (by positivity) fun t ht => by
        rw [norm_mul, norm_div, norm_pow]
        calc ‖Hd.Pi1 t‖ / ‖Hd.Pi t‖ ^ 2 * ‖Hd.Φ t‖ ≤ 2 * c2 / (2 * b) ^ 2 * c1 := by
              gcongr
              · exact Hd.bPi1 t ht
              · exact Hd.lPi t
              · exact Hd.bΦ t ht
          _ = _ := by ring
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) hA3).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ]
    have h4 : δ' * ‖∫ t in (0:ℝ)..1, ((Hd.χ1 t * Lw w (t - xs) : ℝ) : ℂ) / Hd.Pi t * Hd.Φ t‖ ≤
        δ' * (c1 * (D * (1 + Real.log (1 / a0))) / (2 * b)) := mul_le_mul_of_nonneg_left hA1 hδ
    have h5 := mul_le_mul_of_nonneg_left hA2 hδ
    have h6 : (c1 * (D * (1 + Real.log (1 / a0))) / (2 * b) +
        (2 * (c1 + c1 * (2 * c2) / (2 * b) ^ 2) + 2 * Cout a0 b c1 c2 D) + c1 * (2 * c2) / (2 * b) ^ 2 * 4) * δ'
        ≤ Cstar a0 b c1 c2 D * δ' := mul_le_mul_of_nonneg_right (le_max_right _ _) hδ
    nlinarith

end dat4

/-- the representation `d̃ - d = ϱ(0) = -ik ∫₀¹ h Φ` from the two Riccati equations, `ϱ(1) = 0` -/
theorem rho_rep {k : ℝ} {pe pte Φ : ℝ → ℂ} {q h : ℝ → ℝ} (hh : Continuous h)
    (hpe : ContinuousOn pe (Icc 0 1)) (hpte : ContinuousOn pte (Icc 0 1))
    (dpe : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt pe (I * k * (1 + q t) - I * k * pe t ^ 2) t)
    (dpte : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt pte (I * k * (1 + (q t + h t)) - I * k * pte t ^ 2) t)
    (dΦ : ∀ t, HasDerivAt Φ (I * k * (pe t + pte t) * Φ t) t) (hΦ0 : Φ 0 = 1) (h1 : pe 1 = pte 1) :
    pte 0 - pe 0 = -(I * k) * ∫ t in (0:ℝ)..1, (h t : ℂ) * Φ t := by
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun t => (dΦ t).continuousAt
  have hgc : Continuous fun t => (h t : ℂ) * Φ t := (continuous_ofReal.comp hh).mul hΦc
  set F : ℝ → ℂ := fun t => (pte t - pe t) * Φ t - I * k * ∫ s in (0:ℝ)..t, (h s : ℂ) * Φ s
  have hFc : ContinuousOn F (Icc 0 1) :=
    ((hpte.sub hpe).mul hΦc.continuousOn).sub (continuousOn_const.mul
      (continuous_primitive (fun a b => hgc.intervalIntegrable a b) 0).continuousOn)
  have hF' : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt F 0 t := by
    intro t ht
    have h1 := ((dpte t ht).sub (dpe t ht)).mul (dΦ t)
    have h2 := ((hgc.integral_hasStrictDerivAt 0 t).hasDerivAt).const_mul (I * (k : ℂ))
    refine (h1.sub h2).congr_deriv ?_
    simp only [Pi.sub_apply]; push_cast; ring
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hFc hF' intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at this
  simp only [F, h1, sub_self, zero_mul, zero_sub, intervalIntegral.integral_same, mul_zero, hΦ0,
    mul_one, sub_zero] at this
  linear_combination this

/-- choice of parameters in Theorem Linf: `δ' = δ/C_*`, `w = (Kδ')^{1/(m+1)}` -/
noncomputable def wch (K Cs δ : ℝ) (m : ℕ) : ℝ := (K * (δ / Cs)) ^ (1 / ((m:ℝ) + 1))

/-- `log(1/w) ≥ log(1/δ)/(2(m+1))` when `Kδ' ≤ δ'^{1/2}` and `C_* ≥ 1` -/
lemma log_wch {K Cs δ : ℝ} {m : ℕ} (hK : 0 < K) (hCs : 1 ≤ Cs) (hδ : 0 < δ) (hsmall : K ^ 2 * (δ / Cs) ≤ 1) :
    Real.log (1 / δ) / (2 * ((m:ℝ) + 1)) ≤ Real.log (1 / wch K Cs δ m) := by
  have hd : 0 < δ / Cs := by positivity
  have hm : (0:ℝ) < (m:ℝ) + 1 := by positivity
  have hKd : 0 < K * (δ / Cs) := by positivity
  unfold wch
  rw [one_div (_ ^ _), Real.log_inv, Real.log_rpow hKd]
  -- `log(Kδ') ≤ ½ log δ' ≤ ½ log δ`
  have h1 : Real.log (K * (δ / Cs)) ≤ Real.log (δ / Cs) / 2 := by
    have : (K * (δ / Cs)) ^ 2 ≤ δ / Cs := by nlinarith
    have := Real.log_le_log (by positivity) this
    rw [Real.log_pow] at this; push_cast at this; linarith
  have h2 : Real.log (δ / Cs) ≤ Real.log δ := Real.log_le_log hd (div_le_self hδ.le hCs)
  rw [one_div, Real.log_inv]
  rw [div_le_iff₀ (by positivity)]
  have : -(1 / ((m:ℝ) + 1) * Real.log (K * (δ / Cs))) * (2 * ((m:ℝ) + 1)) = -2 * Real.log (K * (δ / Cs)) := by
    field_simp
  rw [this]; linarith

/-- **Theorem Linf** (`L^p` lower bound, `2 ≤ p < ∞`; the data bound is Lemma datah):
for `δ` small, `δ' = δ/C_*` and `w = (Kδ')^{1/(m+1)}`, `‖h_w‖_{L^p} ≥ c δ min(p, log 1/δ)` with
`c = c_χ/(2(m+1)C_*)`. -/
theorem thm_Linf {χ : ℝ → ℝ} {xs a0 K Cs δ p : ℝ} {m : ℕ} (hχ : Continuous χ)
    (hχ1 : ∀ x, |x - xs| ≤ a0 → χ x = 1) (ha0 : 0 < a0) (ha1 : a0 < 1 / 2) (hxa : 0 ≤ xs - a0)
    (hxb : xs + a0 ≤ 1) (hK : 0 < K) (hCs : 1 ≤ Cs) (hδ : 0 < δ) (hsmall : K ^ 2 * (δ / Cs) ≤ 1)
    (hwsmall : K * (δ / Cs) ≤ (a0 * Real.exp (-4)) ^ ((m:ℝ) + 1)) (hp : 2 ≤ p) :
    cchi a0 / (2 * ((m:ℝ) + 1) * Cs) * δ * min p (Real.log (1 / δ)) ≤
      (∫ x in (0:ℝ)..1, |hspike χ (δ / Cs) (wch K Cs δ m) xs x| ^ p) ^ (1 / p) := by
  have hm : (0:ℝ) < (m:ℝ) + 1 := by positivity
  have hd : 0 < δ / Cs := by positivity
  set w := wch K Cs δ m
  have hw : 0 < w := Real.rpow_pos_of_pos (by positivity) _
  have hwχ : w ≤ a0 * Real.exp (-4) := by
    have := Real.rpow_le_rpow (by positivity) hwsmall (by positivity : (0:ℝ) ≤ 1 / ((m:ℝ) + 1))
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hm.ne', Real.rpow_one] at this
  have hs := hsize_Lp hχ hχ1 ha0 ha1 (by linarith) hxb hw hwχ hd.le hp
  have hl := log_wch (m := m) hK hCs hδ hsmall
  have hmin : min p (Real.log (1 / δ)) / (2 * ((m:ℝ) + 1)) ≤ min p (Real.log (1 / w)) := by
    have h2 : (1:ℝ) ≤ 2 * ((m:ℝ) + 1) := by nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    apply le_min
    · rcases le_total 0 (min p (Real.log (1 / δ))) with h0 | h0
      · exact (div_le_self h0 h2).trans (min_le_left _ _)
      · have : min p (Real.log (1 / δ)) / (2 * ((m:ℝ) + 1)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg h0 (by positivity)
        linarith
    · exact (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans hl
  have hc0 : 0 ≤ cchi a0 := le_min (le_of_lt (by have := c1s_pos; positivity)) (Real.sqrt_nonneg _)
  calc cchi a0 / (2 * ((m:ℝ) + 1) * Cs) * δ * min p (Real.log (1 / δ))
      = cchi a0 * (δ / Cs) * (min p (Real.log (1 / δ)) / (2 * ((m:ℝ) + 1))) := by
        field_simp
    _ ≤ cchi a0 * (δ / Cs) * min p (Real.log (1 / w)) := by gcongr
    _ ≤ _ := hs

/-- **Theorem Linf**, `p = ∞`: `‖h_w‖_∞ ≥ |h_w(x_*)| ≥ δ log(1/δ)/(2(m+1)C_*)` -/
theorem thm_Linf_sup {χ : ℝ → ℝ} {xs K Cs δ : ℝ} {m : ℕ} (hχx : χ xs = 1) (hK : 0 < K) (hCs : 1 ≤ Cs)
    (hδ : 0 < δ) (hsmall : K ^ 2 * (δ / Cs) ≤ 1) (hw1 : wch K Cs δ m ≤ 1) :
    δ / (2 * ((m:ℝ) + 1) * Cs) * Real.log (1 / δ) ≤ |hspike χ (δ / Cs) (wch K Cs δ m) xs xs| := by
  have hm : (0:ℝ) < (m:ℝ) + 1 := by positivity
  have hw : 0 < wch K Cs δ m := Real.rpow_pos_of_pos (by positivity) _
  rw [hspike_at hχx hw hw1 (by positivity)]
  have hl := log_wch (m := m) hK hCs hδ hsmall
  calc δ / (2 * ((m:ℝ) + 1) * Cs) * Real.log (1 / δ) = δ / Cs * (Real.log (1 / δ) / (2 * ((m:ℝ) + 1))) := by
        field_simp
    _ ≤ δ / Cs * Real.log (1 / wch K Cs δ m) := mul_le_mul_of_nonneg_left hl (by positivity)

/-! ### Corollary sharp (the arithmetic of the two bounds) -/

/-- `L^p ≤ L^∞` on `[0,1]` -/
lemma Lp_le_sup {f : ℝ → ℝ} (hf : Continuous f) {S p : ℝ} (hS : 0 ≤ S) (hp : 0 < p)
    (h : ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ S) : (∫ x in (0:ℝ)..1, |f x| ^ p) ^ (1 / p) ≤ S := by
  have h1 : ∫ x in (0:ℝ)..1, |f x| ^ p ≤ S ^ p := by
    have := intervalIntegral.integral_mono_on zero_le_one
      ((hf.abs.rpow_const fun _ => Or.inr hp.le).intervalIntegrable (μ := volume) _ _)
      (intervalIntegrable_const (c := S ^ p)) fun x hx => Real.rpow_le_rpow (abs_nonneg _) (h x hx) hp.le
    simpa using this
  calc (∫ x in (0:ℝ)..1, |f x| ^ p) ^ (1 / p) ≤ (S ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (intervalIntegral.integral_nonneg zero_le_one fun x _ => by positivity) h1
          (by positivity)
    _ = S := by rw [one_div, Real.rpow_rpow_inv hS hp.ne']

/-- **Corollary sharp**, upper bound: from `X ≤ C(pδ + t)` with `t ≤ δ` (Theorem 3.12, `k₀^{-m} ≤ δ`)
and `X ≤ Cδ log(1/δ)` (Theorem 3.1 at `k₀' = δ^{-1/(m-1)}` with Proposition 2.4),
`X ≤ (3/2) C δ min(p, log 1/δ)` -/
lemma cor_sharp_upper {X C p δ t : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hp : 2 ≤ p) (ht : t ≤ δ)
    (h1 : X ≤ C * (p * δ + t)) (h2 : X ≤ C * δ * Real.log (1 / δ)) :
    X ≤ 3 / 2 * C * δ * min p (Real.log (1 / δ)) := by
  rcases le_total p (Real.log (1 / δ)) with h | h
  · rw [min_eq_left h]
    have : C * (p * δ + t) ≤ C * (p * δ + δ) := mul_le_mul_of_nonneg_left (by linarith) hC
    nlinarith [mul_nonneg hC hδ.le]
  · rw [min_eq_right h]
    have : 0 ≤ C * δ * Real.log (1 / δ) := by
      have : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
      positivity
    linarith

/-- **Corollary sharp**, lower bound: from `‖q - q̃‖_p ≥ cδM` (Theorem Linf) and
`‖q - q̃‖_p ≤ 2‖q_{k₀} - q̃_{k₀}‖_p + 4c₄k₀^{1-m}` (Proposition 2.4), with `K₀ k₀^{1-m} ≤ δ`,
`K₀ ≥ 8c₄/c` and `M ≥ 2`: `‖q_{k₀} - q̃_{k₀}‖_p ≥ (c/4) δ M` -/
lemma cor_sharp_lower {Y Z c δ M c4 s K0 : ℝ} (hc : 0 < c) (hδ : 0 ≤ δ) (hM : 2 ≤ M) (hc4 : 0 ≤ c4)
    (hs : 0 ≤ s) (hK0 : 8 * c4 / c ≤ K0) (hK0s : K0 * s ≤ δ) (hY : c * δ * M ≤ Y)
    (hYZ : Y ≤ 2 * Z + 4 * c4 * s) : c / 4 * δ * M ≤ Z := by
  have h1 : 4 * c4 * s ≤ c / 2 * δ := by
    have : 8 * c4 / c * s ≤ K0 * s := mul_le_mul_of_nonneg_right hK0 hs
    have e : 8 * c4 / c * s * (c / 2) = 4 * c4 * s := by field_simp; ring
    nlinarith
  nlinarith [mul_nonneg hc.le hδ]

end PaperVerify.Bao
