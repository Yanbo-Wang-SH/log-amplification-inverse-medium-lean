/-
  论文：Sharp stability estimates and recursive linearization for the one-dimensional multi-frequency inverse medium problem
  Lemma `lem:basic` 证明中的能量论证（与边界条件无关的 ODE 部分）：
  设 φ'' + k²ν²φ = 0，ν > 0 可导、ν' 连续。
    * 通量守恒：Im(φ̄ φ') 是常数；
    * 能量 𝒲 = |φ'|² + k²ν²|φ|² 满足 𝒲' = 2k²νν'|φ|²，
      从而对 x ∈ [0,1]：𝒲(x) ≤ 𝒲(1) exp(∫₀¹ 2|ν'|/ν)。
-/
import PaperVerify.Fractional.EnergyML

open MeasureTheory Set intervalIntegral Real

namespace PaperVerify.RLM

lemma im_conj_mul_self' (z : ℂ) : ((starRingEnd ℂ) z * z).im = 0 := by
  rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_im]

variable {k : ℝ} {ν ν' : ℝ → ℝ} {φ φ' : ℝ → ℂ}

lemma hasDerivAt_flux
    (hφ : ∀ x, HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x, HasDerivAt φ' (-(((k ^ 2 * ν x ^ 2 : ℝ)) : ℂ) * φ x) x) (x : ℝ) :
    HasDerivAt (fun x => ((starRingEnd ℂ) (φ x) * φ' x).im) 0 x := by
  have hc : HasDerivAt (fun x => (starRingEnd ℂ) (φ x)) ((starRingEnd ℂ) (φ' x)) x :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (hφ x)
  have h2 := hc.mul (hφ' x)
  have h3 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h2)
  refine h3.congr_deriv ?_
  simp only [Complex.imCLM_apply, Complex.add_im]
  have e1 : ((starRingEnd ℂ) (φ' x) * φ' x).im = 0 := im_conj_mul_self' _
  have e2 : ((starRingEnd ℂ) (φ x) * (-(((k ^ 2 * ν x ^ 2 : ℝ)) : ℂ) * φ x)).im = 0 := by
    rw [mul_left_comm, neg_mul, Complex.neg_im, Complex.im_ofReal_mul,
      im_conj_mul_self', mul_zero, neg_zero]
  rw [e1, e2]; simp

/-- **通量守恒**：Im(φ̄φ') 为常数。 -/
theorem flux_const (hφ : ∀ x, HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x, HasDerivAt φ' (-(((k ^ 2 * ν x ^ 2 : ℝ)) : ℂ) * φ x) x) (x y : ℝ) :
    ((starRingEnd ℂ) (φ x) * φ' x).im = ((starRingEnd ℂ) (φ y) * φ' y).im :=
  is_const_of_deriv_eq_zero (fun x => (hasDerivAt_flux hφ hφ' x).differentiableAt)
    (fun x => (hasDerivAt_flux hφ hφ' x).deriv) x y

/-- 能量 `𝒲 = |φ'|² + k²ν²|φ|²`。 -/
noncomputable def energy (k : ℝ) (ν : ℝ → ℝ) (φ φ' : ℝ → ℂ) (x : ℝ) : ℝ :=
  ‖φ' x‖ ^ 2 + k ^ 2 * ν x ^ 2 * ‖φ x‖ ^ 2

lemma hasDerivAt_energy (hν : ∀ x, HasDerivAt ν (ν' x) x)
    (hφ : ∀ x, HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x, HasDerivAt φ' (-(((k ^ 2 * ν x ^ 2 : ℝ)) : ℂ) * φ x) x) (x : ℝ) :
    HasDerivAt (energy k ν φ φ') (2 * k ^ 2 * ν x * ν' x * ‖φ x‖ ^ 2) x := by
  have h1 := Fractional.hasDerivAt_norm_sq (hφ' x)
  have h2 := Fractional.hasDerivAt_norm_sq (hφ x)
  have h3 := ((hν x).pow 2).const_mul (k ^ 2)
  have h := h1.add (h3.mul h2)
  refine h.congr_deriv ?_
  -- 2Re(conj φ' · (-c φ)) + c' |φ|² + c · 2Re(conj φ φ') with c = k²ν²
  have e1 : ((starRingEnd ℂ) (φ' x) * (-(((k ^ 2 * ν x ^ 2 : ℝ)) : ℂ) * φ x)).re
      = -(k ^ 2 * ν x ^ 2) * ((starRingEnd ℂ) (φ x) * φ' x).re := by
    have : ((starRingEnd ℂ) (φ' x) * φ x).re = ((starRingEnd ℂ) (φ x) * φ' x).re := by
      rw [← Complex.conj_re ((starRingEnd ℂ) (φ x) * φ' x), map_mul, Complex.conj_conj,
        mul_comm]
    rw [mul_left_comm, neg_mul, Complex.neg_re, Complex.re_ofReal_mul, this]; ring
  rw [e1]; simp only [Nat.cast_ofNat, Pi.pow_apply]; ring

/-- **能量估计**（lem:basic 的核心）：`𝒲(x) ≤ 𝒲(1) exp(∫₀¹ 2|ν'|/ν)`，x ∈ [0,1]。 -/
theorem energy_le (hνpos : ∀ x, 0 < ν x) (hν : ∀ x, HasDerivAt ν (ν' x) x)
    (hν'c : Continuous ν') (hφ : ∀ x, HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x, HasDerivAt φ' (-(((k ^ 2 * ν x ^ 2 : ℝ)) : ℂ) * φ x) x)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    energy k ν φ φ' x ≤ energy k ν φ φ' 1 * Real.exp (∫ s in (0:ℝ)..1, 2 * |ν' s| / ν s) := by
  set a : ℝ → ℝ := fun s => 2 * |ν' s| / ν s with ha
  have hνc : Continuous ν := continuous_iff_continuousAt.mpr fun x => (hν x).continuousAt
  have hac : Continuous a :=
    (continuous_const.mul hν'c.abs).div hνc (fun s => (hνpos s).ne')
  set A : ℝ → ℝ := fun u => ∫ s in (0:ℝ)..u, a s with hA
  have hAd : ∀ u, HasDerivAt A (a u) u := fun u => (hac.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hW := hasDerivAt_energy hν hφ hφ'
  set W := energy k ν φ φ' with hWdef
  -- H = W · e^{A}，H' = (W' + aW) e^{A} ≥ 0
  set H' : ℝ → ℝ := fun u =>
    (2 * k ^ 2 * ν u * ν' u * ‖φ u‖ ^ 2 + a u * W u) * Real.exp (A u) with hH'
  have hHd : ∀ u, HasDerivAt (fun u => W u * Real.exp (A u)) (H' u) u := by
    intro u
    exact ((hW u).mul ((hAd u).exp)).congr_deriv (by simp only [hH']; ring)
  have hWc : Continuous W := continuous_iff_continuousAt.mpr fun u => (hW u).continuousAt
  have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun u => (hφ u).continuousAt
  have hAc : Continuous A := continuous_iff_continuousAt.mpr fun u => (hAd u).continuousAt
  have hH'c : Continuous H' :=
    ((((continuous_const.mul hνc).mul hν'c).mul (hφc.norm.pow 2)).add (hac.mul hWc)).mul
      (Real.continuous_exp.comp hAc)
  have hH'nn : ∀ u, 0 ≤ H' u := by
    intro u
    have hνu := hνpos u
    have hk : 0 ≤ k ^ 2 * ν u ^ 2 * ‖φ u‖ ^ 2 := by positivity
    have hW' : k ^ 2 * ν u ^ 2 * ‖φ u‖ ^ 2 ≤ W u := by
      simp only [hWdef, energy]; nlinarith [norm_nonneg (φ' u)]
    -- |2k²νν'|φ|²| ≤ a · k²ν²|φ|² ≤ a W
    have key : -(2 * k ^ 2 * ν u * ν' u * ‖φ u‖ ^ 2) ≤ a u * W u := by
      have e : a u * (k ^ 2 * ν u ^ 2 * ‖φ u‖ ^ 2) = 2 * |ν' u| * ν u * k ^ 2 * ‖φ u‖ ^ 2 := by
        simp only [ha]; field_simp
      have h1 : a u * (k ^ 2 * ν u ^ 2 * ‖φ u‖ ^ 2) ≤ a u * W u :=
        mul_le_mul_of_nonneg_left hW' (by simp only [ha]; positivity)
      have h2 : -(2 * k ^ 2 * ν u * ν' u * ‖φ u‖ ^ 2) ≤ 2 * |ν' u| * ν u * k ^ 2 * ‖φ u‖ ^ 2 := by
        have := neg_abs_le (ν' u)
        have hp : 0 ≤ 2 * k ^ 2 * ν u * ‖φ u‖ ^ 2 := by positivity
        nlinarith
      linarith
    simp only [hH']
    exact mul_nonneg (by linarith) (Real.exp_pos _).le
  -- H(x) ≤ H(1)
  have hle : W x * Real.exp (A x) ≤ W 1 * Real.exp (A 1) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x) (b := 1)
      (fun u _ => hHd u) (hH'c.intervalIntegrable _ _)
    have hnn : 0 ≤ ∫ u in x..1, H' u := intervalIntegral.integral_nonneg hx.2 (fun u _ => hH'nn u)
    linarith
  have hAx : 0 ≤ A x := intervalIntegral.integral_nonneg hx.1 (fun s _ => by
    simp only [ha]; exact div_nonneg (by positivity) (hνpos s).le)
  have hW1 : 0 ≤ W 1 := by simp only [hWdef, energy]; positivity
  have hex : 1 ≤ Real.exp (A x) := Real.one_le_exp hAx
  have hWx : 0 ≤ W x := by simp only [hWdef, energy]; positivity
  have : W x ≤ W x * Real.exp (A x) := le_mul_of_one_le_right hWx hex
  calc W x ≤ W 1 * Real.exp (A 1) := this.trans hle
    _ = W 1 * Real.exp (∫ s in (0:ℝ)..1, 2 * |ν' s| / ν s) := rfl


/-- lem:basic：若 `φ' = κ p φ`、`𝓔' = 2κ p 𝓔`、φ 无零点，则 `𝓔 / φ²` 为常数，
  从而 `𝓔(x)/𝓔(t) = (φ(x)/φ(t))²`（论文中 exp(2ik∫_t^x p) = (φ₊(x)/φ₊(t))²）。 -/
theorem exp_int_eq_sq_ratio {κ : ℂ} {p E : ℝ → ℂ} (hφ0 : ∀ x, φ x ≠ 0)
    (hφ : ∀ x, HasDerivAt φ (κ * p x * φ x) x) (hE : ∀ x, HasDerivAt E (2 * κ * p x * E x) x)
    (x t : ℝ) : E x * φ t ^ 2 = E t * φ x ^ 2 := by
  have hd : ∀ y, HasDerivAt (fun y => E y / φ y ^ 2) 0 y := by
    intro y
    have h := (hE y).div ((hφ y).pow 2) (pow_ne_zero 2 (hφ0 y))
    refine h.congr_deriv ?_
    have := hφ0 y
    simp only [Pi.pow_apply]
    field_simp
    ring
  have hc := is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt) (fun y => (hd y).deriv) x t
  have h1 := hφ0 x
  have h2 := hφ0 t
  field_simp at hc
  linear_combination hc

/-- lem:basic：`Re p = |φ|⁻²`，其中 `p = φ'/(ikφ)`，并用通量 `Im(φ̄φ') = k`。 -/
theorem re_impedance {k : ℝ} (hk : k ≠ 0) {z z' : ℂ} (hz : z ≠ 0)
    (hflux : ((starRingEnd ℂ) z * z').im = k) :
    (z' / (Complex.I * k * z)).re = 1 / ‖z‖ ^ 2 := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  set r : ℝ := k * ‖z‖ ^ 2 with hr
  have hr0 : r ≠ 0 := by positivity
  have hcz : (starRingEnd ℂ) z ≠ 0 := by simpa using hz
  have e : z' / (Complex.I * k * z) = (-Complex.I * ((starRingEnd ℂ) z * z')) / (r : ℂ) := by
    have hzz : ((‖z‖ ^ 2 : ℝ) : ℂ) = (starRingEnd ℂ) z * z := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    have hrc : (r : ℂ) = (k : ℂ) * ((starRingEnd ℂ) z * z) := by
      rw [← hzz, hr]; push_cast; ring
    rw [hrc]
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    field_simp
    rw [show Complex.I ^ 2 = -1 from Complex.I_sq]; ring
  rw [e, Complex.div_ofReal_re]
  have : (-Complex.I * ((starRingEnd ℂ) z * z')).re = ((starRingEnd ℂ) z * z').im := by simp
  rw [this, hflux, hr]
  field_simp

end PaperVerify.RLM
