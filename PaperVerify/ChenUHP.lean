import PaperVerify.ChenR

/-!
# Chen's impedance in the closed upper half plane: high-frequency bounds and expansion

For a medium `M : Med` in the class `InZ μ Q` and `Im k ≥ 0`, the local reflection coefficient
`r = (ν - p₊)/(ν + p₊)` of `p₊ = χ/(iψ)` satisfies `RData` with `w = q'/(4ν³)`, uniform constants.
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory
open PaperVerify.RLM
open scoped ComplexConjugate

namespace PaperVerify.Chen

namespace UHP

variable (M : Med)

/-- `ρ = 1/ν` -/
noncomputable def rr (x : ℝ) : ℝ := 1 / nu M.q x
/-- `w = q'/(4ν³) = q'ρ³/4` -/
noncomputable def wf (x : ℝ) : ℝ := M.q1 x * rr M x ^ 3 / 4
/-- `w'` -/
noncomputable def w1f (x : ℝ) : ℝ := M.q2 x * rr M x ^ 3 / 4 - 3 / 8 * M.q1 x ^ 2 * rr M x ^ 5
/-- `w''` -/
noncomputable def w2f (x : ℝ) : ℝ :=
  M.q3 x * rr M x ^ 3 / 4 - 9 / 8 * M.q1 x * M.q2 x * rr M x ^ 5 + 15 / 16 * M.q1 x ^ 3 * rr M x ^ 7

lemma nu_ne (x : ℝ) : nu M.q x ≠ 0 := (M.nu_pos x).ne'

lemma hasDerivAt_nu (x : ℝ) : HasDerivAt (nu M.q) (nu' M.q M.q1 x) x :=
  PaperVerify.RLM.hasDerivAt_nu M.hμ0 M.hd M.hc1 M.h0 M.hμ x

lemma hasDerivAt_rr (x : ℝ) : HasDerivAt (rr M) (-(M.q1 x * rr M x ^ 3 / 2)) x := by
  have h := (hasDerivAt_nu M x).inv (nu_ne M x)
  have hsq := nu_sq M.hμ0 M.hd M.hc1 M.h0 M.hμ x
  convert h using 1
  · funext y; simp [rr]
  · simp only [rr, nu']; field_simp

lemma continuous_rr : Continuous (rr M) :=
  continuous_const.div M.nu_cont (fun x => nu_ne M x)

lemma hasDerivAt_wf {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt (wf M) (w1f M x) x := by
  have h : HasDerivAt (fun y => M.q1 y * rr M y ^ 3 / 4) _ x :=
    ((M.hd2 x hx).mul ((hasDerivAt_rr M x).pow 3)).div_const 4
  exact h.congr_deriv (by simp only [w1f, Pi.pow_apply]; push_cast; ring)

lemma hasDerivAt_w1f {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt (w1f M) (w2f M x) x := by
  have h : HasDerivAt (fun y => M.q2 y * rr M y ^ 3 / 4 - 3 / 8 * M.q1 y ^ 2 * rr M y ^ 5) _ x :=
    (((M.hd3 x hx).mul ((hasDerivAt_rr M x).pow 3)).div_const 4).sub
      ((((M.hd2 x hx).pow 2).const_mul (3 / 8 : ℝ)).mul ((hasDerivAt_rr M x).pow 5))
  exact h.congr_deriv (by simp only [w2f, Pi.pow_apply]; push_cast; ring)

/-- the uniform constant for `|n'|, |w|, |w'|, |w''|` -/
noncomputable def Gc (μ Q : ℝ) : ℝ :=
  Q * (1 / Real.sqrt μ) + Q * (1 / Real.sqrt μ) ^ 3 + 2 * Q ^ 2 * (1 / Real.sqrt μ) ^ 5 +
    Q ^ 3 * (1 / Real.sqrt μ) ^ 7

variable {M} {μ Q : ℝ} (hZ : M.InZ μ Q)
include hZ

lemma rr_pos (x : ℝ) : 0 < rr M x := by unfold rr; exact one_div_pos.2 (M.nu_pos x)

lemma rr_le (x : ℝ) : rr M x ≤ 1 / Real.sqrt μ := by
  unfold rr
  exact one_div_le_one_div_of_le (Real.sqrt_pos.2 hZ.hμ) (hZ.nu_ge x)

lemma Gc_terms : 0 ≤ Q * (1 / Real.sqrt μ) ∧ 0 ≤ Q * (1 / Real.sqrt μ) ^ 3 ∧
    0 ≤ Q ^ 2 * (1 / Real.sqrt μ) ^ 5 ∧ 0 ≤ Q ^ 3 * (1 / Real.sqrt μ) ^ 7 := by
  have := hZ.hQ
  refine ⟨by positivity, by positivity, by positivity, by positivity⟩

lemma n1_le {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : |nu' M.q M.q1 x| ≤ Gc μ Q := by
  have hρ := rr_le hZ x
  have hr := rr_pos hZ x
  have e : nu' M.q M.q1 x = M.q1 x * rr M x / 2 := by simp only [nu', rr]; field_simp
  rw [e, abs_div, abs_mul, abs_of_pos hr, abs_two]
  obtain ⟨t1, t2, t3, t4⟩ := Gc_terms hZ
  have : |M.q1 x| * rr M x ≤ Q * (1 / Real.sqrt μ) :=
    mul_le_mul (hZ.b1 x hx) hρ hr.le hZ.hQ
  unfold Gc; nlinarith

lemma wf_le {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : |wf M x| ≤ Gc μ Q := by
  have hρ := rr_le hZ x
  have hr := rr_pos hZ x
  rw [wf, abs_div, abs_mul, abs_pow, abs_of_pos hr, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  obtain ⟨t1, t2, t3, t4⟩ := Gc_terms hZ
  have : |M.q1 x| * rr M x ^ 3 ≤ Q * (1 / Real.sqrt μ) ^ 3 :=
    mul_le_mul (hZ.b1 x hx) (pow_le_pow_left₀ hr.le hρ 3) (by positivity) hZ.hQ
  unfold Gc; nlinarith

lemma w1f_le {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : |w1f M x| ≤ Gc μ Q := by
  have hρ := rr_le hZ x
  have hr := rr_pos hZ x
  obtain ⟨t1, t2, t3, t4⟩ := Gc_terms hZ
  have a1 : |M.q2 x * rr M x ^ 3 / 4| ≤ Q * (1 / Real.sqrt μ) ^ 3 / 4 := by
    rw [abs_div, abs_mul, abs_pow, abs_of_pos hr, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    exact div_le_div_of_nonneg_right (mul_le_mul (hZ.b2 x hx) (pow_le_pow_left₀ hr.le hρ 3)
      (by positivity) hZ.hQ) (by norm_num)
  have a2 : |3 / 8 * M.q1 x ^ 2 * rr M x ^ 5| ≤ 3 / 8 * (Q ^ 2 * (1 / Real.sqrt μ) ^ 5) := by
    rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hr, abs_of_pos (by norm_num : (0:ℝ) < 3 / 8)]
    have := hZ.b1 x hx
    rw [mul_assoc]; gcongr
  rw [w1f]
  refine (abs_sub _ _).trans ?_
  unfold Gc; nlinarith

lemma w2f_le {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : |w2f M x| ≤ Gc μ Q := by
  have hρ := rr_le hZ x
  have hr := rr_pos hZ x
  obtain ⟨t1, t2, t3, t4⟩ := Gc_terms hZ
  have a1 : |M.q3 x * rr M x ^ 3 / 4| ≤ Q * (1 / Real.sqrt μ) ^ 3 / 4 := by
    rw [abs_div, abs_mul, abs_pow, abs_of_pos hr, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    exact div_le_div_of_nonneg_right (mul_le_mul (hZ.b3 x hx) (pow_le_pow_left₀ hr.le hρ 3)
      (by positivity) hZ.hQ) (by norm_num)
  have a2 : |9 / 8 * M.q1 x * M.q2 x * rr M x ^ 5| ≤ 9 / 8 * (Q ^ 2 * (1 / Real.sqrt μ) ^ 5) := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos hr, abs_of_pos (by norm_num : (0:ℝ) < 9 / 8)]
    have h1 := hZ.b1 x hx; have h2 := hZ.b2 x hx
    have hQ := hZ.hQ
    have : |M.q1 x| * |M.q2 x| * rr M x ^ 5 ≤ Q * Q * (1 / Real.sqrt μ) ^ 5 :=
      mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hQ) (pow_le_pow_left₀ hr.le hρ 5) (by positivity)
        (by positivity)
    nlinarith
  have a3 : |15 / 16 * M.q1 x ^ 3 * rr M x ^ 7| ≤ 15 / 16 * (Q ^ 3 * (1 / Real.sqrt μ) ^ 7) := by
    rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hr, abs_of_pos (by norm_num : (0:ℝ) < 15 / 16)]
    have h1 := hZ.b1 x hx
    have hQ := hZ.hQ
    have : |M.q1 x| ^ 3 * rr M x ^ 7 ≤ Q ^ 3 * (1 / Real.sqrt μ) ^ 7 :=
      mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h1 3) (pow_le_pow_left₀ hr.le hρ 7) (by positivity)
        (by positivity)
    nlinarith
  rw [w2f]
  refine (abs_add_le _ _).trans ?_
  have := abs_sub (M.q3 x * rr M x ^ 3 / 4) (9 / 8 * M.q1 x * M.q2 x * rr M x ^ 5)
  unfold Gc; nlinarith

lemma hqN (t : ℝ) : |1 + M.q t| ≤ 1 + Q := by
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · exact (abs_add_le _ _).trans (by rw [abs_one]; linarith [hZ.b0 t ht])
  · rw [M.h0 t fun h => ht (Ioo_subset_Icc_self h), add_zero, abs_one]; linarith [hZ.hQ]

lemma hN : (1:ℝ) ≤ 1 + Q := by linarith [hZ.hQ]

lemma hpos (t : ℝ) : 0 ≤ 1 + M.q t := le_of_lt (lt_of_lt_of_le hZ.hμ (hZ.lb t))

lemma pz_re_pos {k : ℂ} (hk : 0 ≤ k.im) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 < (pz M.q k x).re := by
  have h1 := pz_re_ge M.qc (hN hZ) (hqN hZ) (hpos hZ) hk hx
  have h2 := psi_ne_zero M.qc (hN hZ) (hqN hZ) (hpos hZ) hk hx
  exact lt_of_lt_of_le (by positivity) h1

lemma den_ne {k : ℂ} (hk : 0 ≤ k.im) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (nu M.q x : ℂ) + pz M.q k x ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
  linarith [M.nu_pos x, pz_re_pos hZ hk hx]

lemma pz_continuousOn {k : ℂ} (hk : 0 ≤ k.im) : ContinuousOn (pz M.q k) (Icc 0 1) :=
  (continuousOn_chi_x M.qc (hN hZ) (hqN hZ) k).div (continuousOn_const.mul (continuousOn_psi_x M.qc (hN hZ)
    (hqN hZ) k)) fun x hx => mul_ne_zero I_ne_zero (psi_ne_zero M.qc (hN hZ) (hqN hZ) (hpos hZ) hk hx)

omit hZ in
variable (M) in
/-- the local reflection coefficient `r = (ν - p₊)/(ν + p₊)` -/
noncomputable def rf (k : ℂ) (x : ℝ) : ℂ := ((nu M.q x : ℂ) - pz M.q k x) / ((nu M.q x : ℂ) + pz M.q k x)

lemma rf_le_one {k : ℂ} (hk : 0 ≤ k.im) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : ‖rf M k x‖ ≤ 1 := by
  rw [rf, norm_div, div_le_one (norm_pos_iff.2 (den_ne hZ hk hx))]
  have hre := pz_re_pos hZ hk hx
  have hn := M.nu_pos x
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im]
  nlinarith

theorem rf_deriv {k : ℂ} (hk : 0 ≤ k.im) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (rf M k) (-(2 * I * k * nu M.q x * rf M k x) +
      nu M.q x * wf M x * (1 - rf M k x ^ 2)) x := by
  have hxI : x ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self hx
  have hψ := psi_ne_zero M.qc (hN hZ) (hqN hZ) (hpos hZ) hk hxI
  have hp := hasDerivAt_pz M.qc (hN hZ) (hqN hZ) k hx.2 hψ
  have hν := (hasDerivAt_nu M x).ofReal_comp
  have hd := den_ne hZ hk hxI
  have h := (hν.sub hp).div (hν.add hp) hd
  refine h.congr_deriv ?_
  have hsq := nu_sq M.hμ0 M.hd M.hc1 M.h0 M.hμ x
  have hsqC : ((nu M.q x : ℝ) : ℂ) ^ 2 = 1 + (M.q x : ℂ) := by exact_mod_cast hsq
  have hn0 : ((nu M.q x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast nu_ne M x
  simp only [rf, wf, rr, nu', Pi.add_apply, Pi.sub_apply]
  push_cast
  rw [← hsqC]
  field_simp
  ring

omit hZ in
lemma pz_one (k : ℂ) : pz M.q k 1 = 1 := by
  simp [pz]

theorem rdata {k : ℂ} (hk : 0 ≤ k.im) :
    RData k (nu M.q) (nu' M.q M.q1) (wf M) (w1f M) (w2f M) (rf M k) (Real.sqrt μ) (Med.Nbar Q) (Gc μ Q) where
  hk := hk
  nc := M.nu_cont
  hnlo := Real.sqrt_pos.2 hZ.hμ
  nlo_le := hZ.nu_ge
  le_nhi := fun x _ => hZ.nu_le x
  dn := fun x _ => hasDerivAt_nu M x
  n1c := (PaperVerify.RLM.continuous_nu' M.hμ0 M.hd M.hc1 M.h0 M.hμ).continuousOn
  n1b := fun x hx => n1_le hZ hx
  wc := ((M.hc1.mul ((continuous_rr M).pow 3)).div_const 4).continuousOn
  wb := fun x hx => wf_le hZ hx
  w_one := by simp [wf, M.q1_one]
  dw := fun x hx => hasDerivAt_wf M hx
  w1c := ((M.hc2.mul ((continuous_rr M).pow 3).continuousOn).div_const 4).sub
    ((continuousOn_const.mul (M.hc1.pow 2).continuousOn).mul ((continuous_rr M).pow 5).continuousOn)
  w1b := fun x hx => w1f_le hZ hx
  dw1 := fun x hx => hasDerivAt_w1f M hx
  w2c := (((M.hc3.mul ((continuous_rr M).pow 3).continuousOn).div_const 4).sub
    (((continuousOn_const.mul M.hc1.continuousOn).mul M.hc2).mul ((continuous_rr M).pow 5).continuousOn)).add
    ((continuousOn_const.mul (M.hc1.pow 3).continuousOn).mul ((continuous_rr M).pow 7).continuousOn)
  w2b := fun x hx => w2f_le hZ hx
  rc := by
    have hν : ContinuousOn (fun x => (nu M.q x : ℂ)) (Icc 0 1) :=
      (continuous_ofReal.comp M.nu_cont).continuousOn
    exact (hν.sub (pz_continuousOn hZ hk)).div (hν.add (pz_continuousOn hZ hk)) fun x hx => den_ne hZ hk hx
  dr := fun x hx => rf_deriv hZ hk hx
  r_one := by
    have h1 : nu M.q 1 = 1 := M.nu_eq_one (by simp)
    simp [rf, h1, pz_one]
  rle := fun x hx => rf_le_one hZ hk hx

/-- `K₀ = max(1, 2C₁)`: beyond it `|r| ≤ 1/2` -/
noncomputable def K0c (μ Q : ℝ) : ℝ := max 1 (2 * RData.C1 (Med.Nbar Q) (Gc μ Q))

lemma rf_small {k : ℂ} (hk : 0 ≤ k.im) (hkK : K0c μ Q ≤ ‖k‖) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖rf M k x‖ ≤ 1 / 2 := by
  have hk1 : 1 ≤ ‖k‖ := (le_max_left _ _).trans hkK
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk1; linarith
  have hkp : 0 < ‖k‖ := by linarith
  have h := (rdata hZ hk).rC1 hk0 hx
  refine h.trans ?_
  rw [div_le_iff₀ hkp]
  have := (le_max_right _ _).trans hkK
  linarith

lemma pz_eq_rf {k : ℂ} (hk : 0 ≤ k.im) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    pz M.q k x = nu M.q x * (1 - rf M k x) / (1 + rf M k x) ∧ 1 + rf M k x ≠ 0 := by
  have hd := den_ne hZ hk hx
  have hn : (nu M.q x : ℂ) ≠ 0 := by exact_mod_cast nu_ne M x
  have h1 : 1 + rf M k x = 2 * nu M.q x / (nu M.q x + pz M.q k x) := by
    rw [rf]; field_simp; ring
  have h1' : 1 + rf M k x ≠ 0 := by rw [h1]; exact div_ne_zero (mul_ne_zero two_ne_zero hn) hd
  refine ⟨?_, h1'⟩
  rw [eq_div_iff h1']
  simp only [rf]; field_simp; ring

/-- **Proposition 2.1 (a), high frequencies, closed upper half plane**:
`|p₊| ≤ 3ν̄`, `Re p₊ ≥ √μ/3` for `|k| ≥ K₀` -/
theorem pz_large {k : ℂ} (hk : 0 ≤ k.im) (hkK : K0c μ Q ≤ ‖k‖) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖pz M.q k x‖ ≤ 3 * Med.Nbar Q ∧ Real.sqrt μ / 3 ≤ (pz M.q k x).re := by
  obtain ⟨he, h1⟩ := pz_eq_rf hZ hk hx
  have hr := rf_small hZ hk hkK hx
  set r := rf M k x
  have hn := M.nu_pos x
  have hnu := hZ.nu_le x
  have hnl := hZ.nu_ge x
  have h1r : 1 / 2 ≤ ‖1 + r‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-r)
    rw [sub_neg_eq_add, norm_one, norm_neg] at this; linarith
  constructor
  · rw [he, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn,
      div_le_iff₀ (by linarith)]
    have : ‖1 - r‖ ≤ 3 / 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    calc nu M.q x * ‖1 - r‖ ≤ Med.Nbar Q * (3 / 2) := mul_le_mul hnu this (norm_nonneg _) (by linarith)
      _ = 3 * Med.Nbar Q * (1 / 2) := by ring
      _ ≤ 3 * Med.Nbar Q * ‖1 + r‖ := by gcongr; linarith
  · -- `Re((1-r)/(1+r)) = (1 - |r|²)/|1+r|²`
    have hre : (pz M.q k x).re = nu M.q x * (1 - ‖r‖ ^ 2) / ‖1 + r‖ ^ 2 := by
      rw [he]
      have hn2 : (‖1 + r‖ ^ 2 : ℂ) = (1 + r) * (1 + conj r) := by
        rw [show (1 + conj r) = conj (1 + r) by simp, Complex.mul_conj']
      have e : (nu M.q x : ℂ) * (1 - r) / (1 + r) =
          (nu M.q x : ℂ) * ((1 - r) * (1 + conj r)) / ((‖1 + r‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; rw [hn2]
        have : (1 + conj r) ≠ 0 := by
          rw [show (1 + conj r) = conj (1 + r) by simp]; exact (map_ne_zero _).2 h1
        field_simp
      rw [e, Complex.div_ofReal_re]
      congr 1
      rw [Complex.re_ofReal_mul]
      congr 1
      have : ((1 - r) * (1 + conj r)).re = 1 - (r.re ^ 2 + r.im ^ 2) := by
        simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      rw [this, Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hre, le_div_iff₀ (by positivity)]
    have h2 : ‖1 + r‖ ≤ 3 / 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    have hr2 : ‖r‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg r]
    have : ‖1 + r‖ ^ 2 ≤ 9 / 4 := by nlinarith [norm_nonneg (1 + r)]
    nlinarith [Real.sqrt_nonneg μ]

/-- the constant of the expansion -/
noncomputable def C3c (μ Q : ℝ) : ℝ :=
  2 * Med.Nbar Q * RData.C2 (Real.sqrt μ) (Med.Nbar Q) (Gc μ Q) + 4 * Med.Nbar Q * RData.C1 (Med.Nbar Q) (Gc μ Q) ^ 2

/-- **Proposition 2.1 (c), closed upper half plane**: for `|k| ≥ K₀`,
`|p₊ - (ν + iq'/(4(1+q)k))| ≤ C₃/|k|²` -/
theorem pz_expansion {k : ℂ} (hk : 0 ≤ k.im) (hkK : K0c μ Q ≤ ‖k‖) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖pz M.q k x - ((nu M.q x : ℂ) + I * M.q1 x / (4 * (1 + M.q x) * k))‖ ≤ C3c μ Q / ‖k‖ ^ 2 := by
  have hk1 : 1 ≤ ‖k‖ := (le_max_left _ _).trans hkK
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk1; linarith
  have hkp : 0 < ‖k‖ := by linarith
  obtain ⟨he, h1⟩ := pz_eq_rf hZ hk hx
  have hr := rf_small hZ hk hkK hx
  have hrC1 := (rdata hZ hk).rC1 hk0 hx
  have hrC2 := (rdata hZ hk).rC2 hk1 hx
  set r := rf M k x
  have hn := M.nu_pos x
  have hnu := hZ.nu_le x
  have hn0 : (nu M.q x : ℂ) ≠ 0 := by exact_mod_cast nu_ne M x
  have hsq := nu_sq M.hμ0 M.hd M.hc1 M.h0 M.hμ x
  have hsqC : ((nu M.q x : ℝ) : ℂ) ^ 2 = 1 + (M.q x : ℂ) := by exact_mod_cast hsq
  set e := r - wf M x / (2 * I * k)
  have key : pz M.q k x - ((nu M.q x : ℂ) + I * M.q1 x / (4 * (1 + M.q x) * k)) =
      -2 * nu M.q x * e + 2 * nu M.q x * r ^ 2 / (1 + r) := by
    rw [he]; simp only [e, wf, rr]
    push_cast
    rw [← hsqC]
    field_simp
    ring_nf
    rw [Complex.I_sq]; ring
  rw [key]
  have h1r : 1 / 2 ≤ ‖1 + r‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-r)
    rw [sub_neg_eq_add, norm_one, norm_neg] at this; linarith
  have hnC : ‖(nu M.q x : ℂ)‖ ≤ Med.Nbar Q := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn]; exact hnu
  have hNb : 0 ≤ Med.Nbar Q := hn.le.trans hnu
  refine (norm_add_le _ _).trans ?_
  have t1 : ‖-2 * (nu M.q x : ℂ) * e‖ ≤ 2 * Med.Nbar Q * (RData.C2 (Real.sqrt μ) (Med.Nbar Q) (Gc μ Q) / ‖k‖ ^ 2) := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat]
    gcongr
  have t2 : ‖2 * (nu M.q x : ℂ) * r ^ 2 / (1 + r)‖ ≤
      4 * Med.Nbar Q * (RData.C1 (Med.Nbar Q) (Gc μ Q) / ‖k‖) ^ 2 := by
    rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, div_le_iff₀ (by linarith)]
    have : ‖r‖ ^ 2 ≤ (RData.C1 (Med.Nbar Q) (Gc μ Q) / ‖k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hrC1 2
    calc 2 * ‖(nu M.q x : ℂ)‖ * ‖r‖ ^ 2 ≤ 2 * Med.Nbar Q * (RData.C1 (Med.Nbar Q) (Gc μ Q) / ‖k‖) ^ 2 := by
          gcongr
      _ = 4 * Med.Nbar Q * (RData.C1 (Med.Nbar Q) (Gc μ Q) / ‖k‖) ^ 2 * (1 / 2) := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ 2 * Med.Nbar Q * (RData.C2 (Real.sqrt μ) (Med.Nbar Q) (Gc μ Q) / ‖k‖ ^ 2) +
        4 * Med.Nbar Q * (RData.C1 (Med.Nbar Q) (Gc μ Q) / ‖k‖) ^ 2 := add_le_add t1 t2
    _ = C3c μ Q / ‖k‖ ^ 2 := by simp only [C3c]; field_simp

end UHP

end PaperVerify.Chen
