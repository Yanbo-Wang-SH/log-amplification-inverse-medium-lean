import PaperVerify.ChenIdent

/-!
# The local reflection coefficient `r = (n - p)/(n + p)` and its high-frequency expansion

`r' = -2ikn r + n w (1 - r²)` on `(0,1)`, `r(1) = 0`, `|r| ≤ 1` (here `n w = γ = n'/(2n)`).
For `Im k ≥ 0`, `|k| ≥ 1`, with explicit constants depending only on bounds of `n, n', w, w', w''`:
* `rC1`: `|r| ≤ C₁/|k|`;
* `rC2`: `|r - w/(2ik)| ≤ C₂/|k|²`.
The proof: `(E r)' = E n w (1 - r²)` with `E = e^{2ikT}`, `|E(t)/E(x)| ≤ 1` (`x ≤ t`), one
integration by parts and a backward Gronwall inequality; then a second integration by parts.
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory

namespace PaperVerify.Chen

/-- backward Gronwall on `[0,1]` -/
theorem gronwall_back {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h : ∀ x ∈ Icc (0:ℝ) 1, φ x ≤ α + β * ∫ t in x..1, φ t) :
    ∀ x ∈ Icc (0:ℝ) 1, φ x ≤ α * Real.exp (β * (1 - x)) := by
  have h01 : (0:ℝ) ≤ 1 := zero_le_one
  set φe : ℝ → ℝ := fun x => φ (projIcc 0 1 h01 x)
  have hφe : Continuous φe := hφ.comp_continuous continuous_projIcc.subtype_val
    fun x => (projIcc 0 1 h01 x).2
  have heq : ∀ x ∈ Icc (0:ℝ) 1, φe x = φ x := fun x hx => by simp [φe, projIcc_of_mem h01 hx]
  have hint : ∀ x ∈ Icc (0:ℝ) 1, ∫ t in x..1, φe t = ∫ t in x..1, φ t := fun x hx =>
    integral_congr fun t ht => by
      rw [uIcc_of_le hx.2] at ht; exact heq t ⟨hx.1.trans ht.1, ht.2⟩
  set Φ : ℝ → ℝ := fun x => ∫ t in x..1, φe t
  have hΦ : ∀ x, HasDerivAt Φ (-φe x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_left (hφe.intervalIntegrable _ _)
      hφe.aestronglyMeasurable.stronglyMeasurableAtFilter hφe.continuousAt
  set H : ℝ → ℝ := fun x => (α + β * Φ x) * Real.exp (β * x)
  have hH : ∀ x, HasDerivAt H ((β * -φe x) * Real.exp (β * x) +
      (α + β * Φ x) * (Real.exp (β * x) * (β * 1))) x := fun x => by
    have h1 := ((hΦ x).const_mul β).const_add α
    have h2 := ((hasDerivAt_id x).const_mul β).exp
    convert h1.mul h2 using 1 <;> first | rfl | simp [id]
  have hmono : MonotoneOn H (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun x _ => (hH x).continuousAt.continuousWithinAt)
      (fun x _ => (hH x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hH x).deriv]
    have hx' := h x (Ioo_subset_Icc_self hx)
    rw [← heq x (Ioo_subset_Icc_self hx), ← hint x (Ioo_subset_Icc_self hx)] at hx'
    have he := Real.exp_pos (β * x)
    have : β * φe x ≤ β * (α + β * Φ x) := mul_le_mul_of_nonneg_left hx' hβ
    nlinarith
  intro x hx
  have hHx : H x ≤ H 1 := hmono hx ⟨h01, le_rfl⟩ hx.2
  simp only [H, Φ, intervalIntegral.integral_same, mul_zero, add_zero, mul_one] at hHx
  have he := Real.exp_pos (β * x)
  have hx' := h x hx
  rw [← hint x hx] at hx'
  have : α + β * Φ x ≤ α * Real.exp (β * (1 - x)) := by
    have e : Real.exp (β * (1 - x)) * Real.exp (β * x) = Real.exp β := by
      rw [← Real.exp_add]; ring_nf
    have : (α + β * Φ x) * Real.exp (β * x) ≤ α * Real.exp (β * (1 - x)) * Real.exp (β * x) := by
      rw [mul_assoc, e]; exact hHx
    exact le_of_mul_le_mul_right this he
  exact hx'.trans this

/-- the data of a Riccati solution in reflection form -/
structure RData (k : ℂ) (n n1 w w1 w2 : ℝ → ℝ) (r : ℝ → ℂ) (nlo nhi G : ℝ) : Prop where
  hk : 0 ≤ k.im
  nc : Continuous n
  hnlo : 0 < nlo
  nlo_le : ∀ x, nlo ≤ n x
  le_nhi : ∀ x ∈ Icc (0:ℝ) 1, n x ≤ nhi
  dn : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt n (n1 x) x
  n1c : ContinuousOn n1 (Icc 0 1)
  n1b : ∀ x ∈ Icc (0:ℝ) 1, |n1 x| ≤ G
  wc : ContinuousOn w (Icc 0 1)
  wb : ∀ x ∈ Icc (0:ℝ) 1, |w x| ≤ G
  w_one : w 1 = 0
  dw : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt w (w1 x) x
  w1c : ContinuousOn w1 (Icc 0 1)
  w1b : ∀ x ∈ Icc (0:ℝ) 1, |w1 x| ≤ G
  dw1 : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt w1 (w2 x) x
  w2c : ContinuousOn w2 (Icc 0 1)
  w2b : ∀ x ∈ Icc (0:ℝ) 1, |w2 x| ≤ G
  rc : ContinuousOn r (Icc 0 1)
  dr : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt r (-(2 * I * k * n x * r x) + n x * w x * (1 - r x ^ 2)) x
  r_one : r 1 = 0
  rle : ∀ x ∈ Icc (0:ℝ) 1, ‖r x‖ ≤ 1

/-- travel time `T(x) = ∫₀ˣ n` -/
noncomputable def Tt (n : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, n t
/-- `E = e^{2ikT}` -/
noncomputable def Ee (k : ℂ) (n : ℝ → ℝ) (x : ℝ) : ℂ := cexp (2 * I * k * Tt n x)

lemma hasDerivAt_Ee {k : ℂ} {n : ℝ → ℝ} (hn : Continuous n) (x : ℝ) :
    HasDerivAt (Ee k n) (2 * I * k * n x * Ee k n x) x := by
  have hT : HasDerivAt (Tt n) (n x) x :=
    intervalIntegral.integral_hasDerivAt_right (hn.intervalIntegrable _ _)
      hn.aestronglyMeasurable.stronglyMeasurableAtFilter hn.continuousAt
  have := ((hT.ofReal_comp).const_mul (2 * I * k)).cexp
  convert this using 1 <;> first | rfl | (simp only [Ee]; ring)

lemma continuous_Ee {k : ℂ} {n : ℝ → ℝ} (hn : Continuous n) : Continuous (Ee k n) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_Ee hn x).continuousAt

lemma Ee_ne (k : ℂ) (n : ℝ → ℝ) (x : ℝ) : Ee k n x ≠ 0 := Complex.exp_ne_zero _

lemma norm_Ee_ratio {k : ℂ} {n : ℝ → ℝ} (hk : 0 ≤ k.im) (hn : Continuous n) (hpos : ∀ x, 0 ≤ n x)
    {x t : ℝ} (hxt : x ≤ t) : ‖Ee k n t / Ee k n x‖ ≤ 1 := by
  rw [Ee, Ee, ← Complex.exp_sub, Complex.norm_exp]
  have hd : 0 ≤ Tt n t - Tt n x := by
    rw [Tt, Tt, intervalIntegral.integral_interval_sub_left (hn.intervalIntegrable _ _)
      (hn.intervalIntegrable _ _)]
    exact intervalIntegral.integral_nonneg hxt fun u _ => hpos u
  have : (2 * I * k * (Tt n t : ℂ) - 2 * I * k * (Tt n x : ℂ)).re = -(2 * k.im * (Tt n t - Tt n x)) := by
    simp [Complex.mul_re, Complex.mul_im]; ring
  rw [this, Real.exp_le_one_iff]
  have := mul_nonneg (mul_nonneg zero_le_two hk) hd
  linarith

namespace RData

variable {k : ℂ} {n n1 w w1 w2 : ℝ → ℝ} {r : ℝ → ℂ} {nlo nhi G : ℝ}
  (D : RData k n n1 w w1 w2 r nlo nhi G)
include D

lemma rpc : ContinuousOn (fun x => -(2 * I * k * n x * r x) + n x * w x * (1 - r x ^ 2)) (Icc 0 1) := by
  have hn : ContinuousOn (fun x => (n x : ℂ)) (Icc 0 1) :=
    (continuous_ofReal.comp D.nc).continuousOn
  have hw : ContinuousOn (fun x => (w x : ℂ)) (Icc 0 1) := continuous_ofReal.comp_continuousOn D.wc
  exact ((continuousOn_const.mul hn).mul D.rc).neg.add ((hn.mul hw).mul (continuousOn_const.sub (D.rc.pow 2)))

lemma fpc : ContinuousOn (fun x => (w1 x : ℂ) * (1 - r x ^ 2) - 2 * w x * r x *
    (-(2 * I * k * n x * r x) + n x * w x * (1 - r x ^ 2))) (Icc 0 1) := by
  have hw : ContinuousOn (fun x => (w x : ℂ)) (Icc 0 1) := continuous_ofReal.comp_continuousOn D.wc
  have hw1 : ContinuousOn (fun x => (w1 x : ℂ)) (Icc 0 1) := continuous_ofReal.comp_continuousOn D.w1c
  exact (hw1.mul (continuousOn_const.sub (D.rc.pow 2))).sub
    (((continuousOn_const.mul hw).mul D.rc).mul D.rpc)

/-- the representation after one integration by parts:
`r(x) = (w(x)(1-r(x)²) + ∫ₓ¹ (E(t)/E(x)) f'(t) dt)/(2ik)` -/
theorem rep (hk0 : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    r x = (w x * (1 - r x ^ 2) + ∫ t in x..1, Ee k n t / Ee k n x *
      ((w1 t : ℂ) * (1 - r t ^ 2) - 2 * w t * r t * (-(2 * I * k * n t * r t) + n t * w t * (1 - r t ^ 2))))
      / (2 * I * k) := by
  set E := Ee k n
  have hE := hasDerivAt_Ee (k := k) D.nc
  have hsub : Icc x 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hx.1 le_rfl
  have hIoo : ∀ t ∈ Ioo x 1, t ∈ Ioo (0:ℝ) 1 := fun t ht => ⟨lt_of_le_of_lt hx.1 ht.1, ht.2⟩
  have hn : ContinuousOn (fun x => (n x : ℂ)) (Icc 0 1) := (continuous_ofReal.comp D.nc).continuousOn
  have hw : ContinuousOn (fun x => (w x : ℂ)) (Icc 0 1) := continuous_ofReal.comp_continuousOn D.wc
  -- (E r)' = E n w (1-r²)
  have h1 : ∫ t in x..1, E t * (n t * w t * (1 - r t ^ 2)) = E 1 * r 1 - E x * r x := by
    refine integral_eq_sub_of_hasDerivAt_of_le hx.2
      (((continuous_Ee D.nc).continuousOn.mul D.rc).mono hsub) (fun t ht => ?_) ?_
    · have := (hE t).mul (D.dr t (hIoo t ht))
      convert this using 1; ring
    · exact (((continuous_Ee D.nc).continuousOn.mul ((hn.mul hw).mul
        (continuousOn_const.sub (D.rc.pow 2)))).mono hsub).intervalIntegrable_of_Icc hx.2
  -- integration by parts
  have h2 := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := x) (b := 1)
    (u := fun t => (w t : ℂ) * (1 - r t ^ 2)) (v := E)
    (u' := fun t => (w1 t : ℂ) * (1 - r t ^ 2) - 2 * w t * r t *
      (-(2 * I * k * n t * r t) + n t * w t * (1 - r t ^ 2)))
    (v' := fun t => 2 * I * k * n t * E t)
    (by rw [uIcc_of_le hx.2]; exact (hw.mul (continuousOn_const.sub (D.rc.pow 2))).mono hsub)
    (continuous_Ee D.nc).continuousOn
    (fun t ht => by
      rw [min_eq_left hx.2, max_eq_right hx.2] at ht
      have hdw := (D.dw t (hIoo t ht)).ofReal_comp
      have hdr := D.dr t (hIoo t ht)
      have := hdw.mul ((hdr.pow 2).const_sub 1)
      convert this using 1 <;> simp only [Pi.pow_apply] <;> push_cast <;> ring)
    (fun t _ => hE t)
    ((D.fpc.mono hsub).intervalIntegrable_of_Icc hx.2)
    ((((continuousOn_const.mul hn).mul (continuous_Ee D.nc).continuousOn).mono hsub).intervalIntegrable_of_Icc hx.2)
  rw [D.w_one, D.r_one] at h2
  simp only [Complex.ofReal_zero, zero_mul, zero_sub] at h2
  have hEx : E x ≠ 0 := Ee_ne _ _ _
  have hk2 : (2 * I * k) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hk0
  -- combine
  have e1 : ∫ t in x..1, E t * (n t * w t * (1 - r t ^ 2)) =
      (∫ t in x..1, (w t : ℂ) * (1 - r t ^ 2) * (2 * I * k * n t * E t)) / (2 * I * k) := by
    rw [← intervalIntegral.integral_div]; congr 1; funext t; field_simp
  rw [e1, h2, D.r_one, mul_zero] at h1
  have e2 : ∫ t in x..1, E t / E x * ((w1 t : ℂ) * (1 - r t ^ 2) - 2 * w t * r t *
      (-(2 * I * k * n t * r t) + n t * w t * (1 - r t ^ 2))) =
      (∫ t in x..1, ((w1 t : ℂ) * (1 - r t ^ 2) - 2 * w t * r t *
      (-(2 * I * k * n t * r t) + n t * w t * (1 - r t ^ 2))) * E t) / E x := by
    rw [← intervalIntegral.integral_div]; congr 1; funext t; ring
  rw [e2]
  set I1 := ∫ t in x..1, ((w1 t : ℂ) * (1 - r t ^ 2) - 2 * w t * r t *
      (-(2 * I * k * n t * r t) + n t * w t * (1 - r t ^ 2))) * E t with hI1
  rw [div_eq_iff hk2] at h1
  have : I1 = -((w x : ℂ) * (1 - r x ^ 2) * E x) + E x * r x * (2 * I * k) := by linear_combination -h1
  rw [this]; field_simp; ring

lemma G_nonneg : 0 ≤ G := (abs_nonneg _).trans (D.wb 0 ⟨le_rfl, zero_le_one⟩)
lemma nhi_pos : 0 < nhi := lt_of_lt_of_le D.hnlo ((D.nlo_le 0).trans (D.le_nhi 0 ⟨le_rfl, zero_le_one⟩))

lemma norm_n_le {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ‖(n t : ℂ)‖ ≤ nhi := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le D.hnlo (D.nlo_le t))]
  exact D.le_nhi t ht

lemma norm_one_sub_sq {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ‖1 - r t ^ 2‖ ≤ 2 := by
  have h := D.rle t ht
  calc ‖1 - r t ^ 2‖ ≤ ‖(1:ℂ)‖ + ‖r t ^ 2‖ := norm_sub_le _ _
    _ ≤ 2 := by rw [norm_one, norm_pow]; nlinarith [norm_nonneg (r t)]

/-- `|w₁r² + 2wr r'| ≤ G|r|² + 4Gn̄|k||r|² + 4n̄G²|r|` -/
lemma tail_le {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖(w1 t : ℂ) * r t ^ 2 + 2 * w t * r t * (-(2 * I * k * n t * r t) + n t * w t * (1 - r t ^ 2))‖ ≤
      G * ‖r t‖ ^ 2 + 4 * G * nhi * ‖k‖ * ‖r t‖ ^ 2 + 4 * nhi * G ^ 2 * ‖r t‖ := by
  have hw : ‖(w t : ℂ)‖ ≤ G := by rw [Complex.norm_real, Real.norm_eq_abs]; exact D.wb t ht
  have hw1 : ‖(w1 t : ℂ)‖ ≤ G := by rw [Complex.norm_real, Real.norm_eq_abs]; exact D.w1b t ht
  have hn := D.norm_n_le ht
  have h1 := D.norm_one_sub_sq ht
  have hG := D.G_nonneg
  have hr := norm_nonneg (r t)
  have hk := norm_nonneg k
  have hnh := D.nhi_pos.le
  have hrp : ‖-(2 * I * k * n t * r t) + n t * w t * (1 - r t ^ 2)‖ ≤
      2 * ‖k‖ * nhi * ‖r t‖ + nhi * G * 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
    gcongr
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_pow, Complex.norm_ofNat]
  calc ‖(w1 t : ℂ)‖ * ‖r t‖ ^ 2 + 2 * ‖(w t : ℂ)‖ * ‖r t‖ *
        ‖-(2 * I * k * n t * r t) + n t * w t * (1 - r t ^ 2)‖
      ≤ G * ‖r t‖ ^ 2 + 2 * G * ‖r t‖ * (2 * ‖k‖ * nhi * ‖r t‖ + nhi * G * 2) := by gcongr
    _ = _ := by ring

/-- `|f'| ≤ (2G + 4n̄G²) + 4Gn̄|k||r|` -/
lemma fp_le {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖(w1 t : ℂ) * (1 - r t ^ 2) - 2 * w t * r t * (-(2 * I * k * n t * r t) + n t * w t * (1 - r t ^ 2))‖ ≤
      (2 * G + 4 * nhi * G ^ 2) + 4 * G * nhi * ‖k‖ * ‖r t‖ := by
  have e : (w1 t : ℂ) * (1 - r t ^ 2) - 2 * w t * r t * (-(2 * I * k * n t * r t) + n t * w t * (1 - r t ^ 2)) =
      w1 t - ((w1 t : ℂ) * r t ^ 2 + 2 * w t * r t * (-(2 * I * k * n t * r t) + n t * w t * (1 - r t ^ 2))) := by
    ring
  rw [e]
  have hw1 : ‖(w1 t : ℂ)‖ ≤ G := by rw [Complex.norm_real, Real.norm_eq_abs]; exact D.w1b t ht
  have h := D.tail_le ht
  have hr := D.rle t ht
  have hr0 := norm_nonneg (r t)
  have hG := D.G_nonneg
  have hnh := D.nhi_pos.le
  have hk := norm_nonneg k
  have h2 : ‖r t‖ ^ 2 ≤ ‖r t‖ := by nlinarith
  refine (norm_sub_le _ _).trans ?_
  have : G * ‖r t‖ ^ 2 ≤ G := by nlinarith
  have : 4 * G * nhi * ‖k‖ * ‖r t‖ ^ 2 ≤ 4 * G * nhi * ‖k‖ * ‖r t‖ := by
    have : 0 ≤ 4 * G * nhi * ‖k‖ := by positivity
    nlinarith
  have : 4 * nhi * G ^ 2 * ‖r t‖ ≤ 4 * nhi * G ^ 2 := by
    have : 0 ≤ 4 * nhi * G ^ 2 := by positivity
    nlinarith
  linarith

/-- the first-order constant -/
noncomputable def C1 (nhi G : ℝ) : ℝ := (2 * G + 2 * nhi * G ^ 2) * Real.exp (2 * nhi * G)

/-- **`|r| ≤ C₁/|k|`** for `Im k ≥ 0`, `k ≠ 0` -/
theorem rC1 (hk0 : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : ‖r x‖ ≤ C1 nhi G / ‖k‖ := by
  have hkp : 0 < ‖k‖ := norm_pos_iff.2 hk0
  have hG := D.G_nonneg
  have hnh := D.nhi_pos.le
  have hrc : ContinuousOn (fun t => ‖r t‖) (Icc 0 1) := D.rc.norm
  have key : ∀ x ∈ Icc (0:ℝ) 1, ‖r x‖ ≤ (2 * G + 2 * nhi * G ^ 2) / ‖k‖ +
      2 * nhi * G * ∫ t in x..1, ‖r t‖ := by
    intro x hx
    have hsub : Icc x 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hx.1 le_rfl
    rw [D.rep (by exact hk0) hx]
    rw [norm_div]
    have hden : ‖2 * I * k‖ = 2 * ‖k‖ := by simp [norm_mul]
    rw [hden]
    have hI : ‖∫ t in x..1, Ee k n t / Ee k n x * ((w1 t : ℂ) * (1 - r t ^ 2) - 2 * w t * r t *
        (-(2 * I * k * n t * r t) + n t * w t * (1 - r t ^ 2)))‖ ≤
        (2 * G + 4 * nhi * G ^ 2) + 4 * G * nhi * ‖k‖ * ∫ t in x..1, ‖r t‖ := by
      refine (intervalIntegral.norm_integral_le_integral_norm hx.2).trans ?_
      have hint1 : IntervalIntegrable (fun t => (2 * G + 4 * nhi * G ^ 2) + 4 * G * nhi * ‖k‖ * ‖r t‖)
          volume x 1 :=
        ((continuousOn_const.add (continuousOn_const.mul hrc)).mono hsub).intervalIntegrable_of_Icc hx.2
      refine (intervalIntegral.integral_mono_on hx.2 ?_ hint1 fun t ht => ?_).trans ?_
      · exact (((((continuous_Ee D.nc).continuousOn.div continuousOn_const fun _ _ => Ee_ne _ _ _).mul
          D.fpc).norm).mono hsub).intervalIntegrable_of_Icc hx.2
      · rw [norm_mul]
        have h1 := norm_Ee_ratio (k := k) D.hk D.nc (fun u => (D.hnlo.le.trans (D.nlo_le u))) ht.1
        have h2 := D.fp_le (hsub ht)
        calc _ ≤ 1 * ((2 * G + 4 * nhi * G ^ 2) + 4 * G * nhi * ‖k‖ * ‖r t‖) :=
              mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
          _ = _ := one_mul _
      · rw [intervalIntegral.integral_add (f := fun _ : ℝ => 2 * G + 4 * nhi * G ^ 2)
          (g := fun u => 4 * G * nhi * ‖k‖ * ‖r u‖) intervalIntegrable_const
          (((continuousOn_const.mul hrc).mono hsub).intervalIntegrable_of_Icc hx.2),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
        simp only [smul_eq_mul]
        have : (1 - x) * (2 * G + 4 * nhi * G ^ 2) ≤ 2 * G + 4 * nhi * G ^ 2 := by
          have hc0 : 0 ≤ 2 * G + 4 * nhi * G ^ 2 := by positivity
          nlinarith [mul_nonneg hc0 hx.1]
        linarith
    have hw : ‖(w x : ℂ) * (1 - r x ^ 2)‖ ≤ 2 * G := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |w x| * ‖1 - r x ^ 2‖ ≤ G * 2 := mul_le_mul (D.wb x hx) (D.norm_one_sub_sq hx)
            (norm_nonneg _) hG
        _ = 2 * G := by ring
    rw [div_le_iff₀ (by positivity)]
    have := (norm_add_le _ _).trans (add_le_add hw hI)
    calc _ ≤ _ := this
      _ = ((2 * G + 2 * nhi * G ^ 2) / ‖k‖ + 2 * nhi * G * ∫ t in x..1, ‖r t‖) * (2 * ‖k‖) := by
        field_simp; ring
  have hg := gronwall_back hrc (α := (2 * G + 2 * nhi * G ^ 2) / ‖k‖) (β := 2 * nhi * G)
    (by positivity) (by positivity) key x hx
  refine hg.trans ?_
  rw [C1, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hkp.le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg (mul_nonneg hnh hG) hx.1])

set_option maxHeartbeats 1000000 in
/-- the oscillatory integral of `w₁`: `|E(x)⁻¹∫ₓ¹ E w₁| ≤ K/(2|k|)` -/
lemma J1_le (hk0 : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖∫ t in x..1, Ee k n t / Ee k n x * w1 t‖ ≤
      (2 * G / nlo + (G * nhi + G * G) / nlo ^ 2) / (2 * ‖k‖) := by
  set E := Ee k n
  have hE := hasDerivAt_Ee (k := k) D.nc
  have hsub : Icc x 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hx.1 le_rfl
  have hIoo : ∀ t ∈ Ioo x 1, t ∈ Ioo (0:ℝ) 1 := fun t ht => ⟨lt_of_le_of_lt hx.1 ht.1, ht.2⟩
  have hnpos : ∀ t, 0 < n t := fun t => lt_of_lt_of_le D.hnlo (D.nlo_le t)
  have hnc : ContinuousOn (fun x => (n x : ℂ)) (Icc 0 1) := (continuous_ofReal.comp D.nc).continuousOn
  have hn0 : ∀ t, (n t : ℂ) ≠ 0 := fun t => by exact_mod_cast (hnpos t).ne'
  have hw1c : ContinuousOn (fun x => (w1 x : ℂ)) (Icc 0 1) := continuous_ofReal.comp_continuousOn D.w1c
  have hw2c : ContinuousOn (fun x => (w2 x : ℂ)) (Icc 0 1) := continuous_ofReal.comp_continuousOn D.w2c
  have hn1c : ContinuousOn (fun x => (n1 x : ℂ)) (Icc 0 1) := continuous_ofReal.comp_continuousOn D.n1c
  have hk2 : (2 * I * k) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hk0
  have hG := D.G_nonneg
  have hnh := D.nhi_pos
  -- integration by parts with `u = w₁/n`
  have h2 := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := x) (b := 1)
    (u := fun t => (w1 t : ℂ) / n t) (v := E)
    (u' := fun t => ((w2 t : ℂ) * n t - w1 t * n1 t) / (n t) ^ 2)
    (v' := fun t => 2 * I * k * n t * E t)
    (by rw [uIcc_of_le hx.2]; exact (hw1c.div hnc fun t _ => hn0 t).mono hsub)
    (continuous_Ee D.nc).continuousOn
    (fun t ht => by
      rw [min_eq_left hx.2, max_eq_right hx.2] at ht
      exact ((D.dw1 t (hIoo t ht)).ofReal_comp).div ((D.dn t (hIoo t ht)).ofReal_comp) (hn0 t))
    (fun t _ => hE t)
    ((((hw2c.mul hnc).sub (hw1c.mul hn1c)).div (hnc.pow 2) fun t _ => pow_ne_zero 2 (hn0 t)).mono hsub
      |>.intervalIntegrable_of_Icc hx.2)
    ((((continuousOn_const.mul hnc).mul (continuous_Ee D.nc).continuousOn).mono hsub).intervalIntegrable_of_Icc hx.2)
  have e1 : ∫ t in x..1, E t / E x * w1 t =
      (∫ t in x..1, (w1 t : ℂ) / n t * (2 * I * k * n t * E t)) / (2 * I * k) / E x := by
    rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_div]; congr 1; funext t
    field_simp [hn0 t]
  rw [e1, h2]
  have hEx : E x ≠ 0 := Ee_ne _ _ _
  rw [norm_div, norm_div]
  have hden : ‖2 * I * k‖ = 2 * ‖k‖ := by simp [norm_mul]
  rw [hden]
  have hkp : 0 < ‖k‖ := norm_pos_iff.2 hk0
  have hExn : 0 < ‖E x‖ := norm_pos_iff.2 hEx
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  -- bound the three terms by `‖E x‖ * K`
  have hu : ∀ t ∈ Icc (0:ℝ) 1, ‖(w1 t : ℂ) / n t‖ ≤ G / nlo := fun t ht => by
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (hnpos t)]
    exact div_le_div₀ hG (D.w1b t ht) D.hnlo (D.nlo_le t)
  have hu' : ∀ t ∈ Icc (0:ℝ) 1, ‖((w2 t : ℂ) * n t - w1 t * n1 t) / (n t) ^ 2‖ ≤ (G * nhi + G * G) / nlo ^ 2 :=
    fun t ht => by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hnpos t)]
      apply div_le_div₀ (by nlinarith) _ (pow_pos D.hnlo 2) (pow_le_pow_left₀ D.hnlo.le (D.nlo_le t) 2)
      refine (norm_sub_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (hnpos t)]
      exact add_le_add (mul_le_mul (D.w2b t ht) (D.le_nhi t ht) (hnpos t).le hG)
        (mul_le_mul (D.w1b t ht) (D.n1b t ht) (abs_nonneg _) hG)
  have hratio : ∀ t, x ≤ t → ‖E t‖ ≤ ‖E x‖ := fun t ht => by
    have := norm_Ee_ratio (k := k) D.hk D.nc (fun u => (D.hnlo.le.trans (D.nlo_le u))) ht
    rw [norm_div, div_le_one hExn] at this; exact this
  have hint : ‖∫ t in x..1, ((w2 t : ℂ) * n t - w1 t * n1 t) / (n t) ^ 2 * E t‖ ≤
      (G * nhi + G * G) / nlo ^ 2 * ‖E x‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hx.2).trans ?_
    refine (intervalIntegral.integral_mono_on (g := fun _ => (G * nhi + G * G) / nlo ^ 2 * ‖E x‖) hx.2 ?_
      intervalIntegrable_const fun t ht => ?_).trans ?_
    · exact (((((hw2c.mul hnc).sub (hw1c.mul hn1c)).div (hnc.pow 2) fun t _ => pow_ne_zero 2 (hn0 t)).mul
        (continuous_Ee D.nc).continuousOn).norm.mono hsub).intervalIntegrable_of_Icc hx.2
    · rw [norm_mul]
      exact mul_le_mul (hu' t (hsub ht)) (hratio t ht.1) (norm_nonneg _)
        (div_nonneg (by nlinarith) (sq_nonneg _))
    · rw [intervalIntegral.integral_const, smul_eq_mul]
      have : 0 ≤ (G * nhi + G * G) / nlo ^ 2 * ‖E x‖ :=
        mul_nonneg (div_nonneg (by nlinarith) (sq_nonneg _)) (norm_nonneg _)
      nlinarith [hx.1]
  have h1 : ‖(w1 1 : ℂ) / n 1 * E 1‖ ≤ G / nlo * ‖E x‖ := by
    rw [norm_mul]; exact mul_le_mul (hu 1 ⟨zero_le_one, le_rfl⟩) (hratio 1 hx.2) (norm_nonneg _)
      (div_nonneg hG D.hnlo.le)
  have h0 : ‖(w1 x : ℂ) / n x * E x‖ ≤ G / nlo * ‖E x‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hu x hx) (norm_nonneg _)
  calc ‖(w1 1 : ℂ) / n 1 * E 1 - (w1 x : ℂ) / n x * E x -
        ∫ t in x..1, ((w2 t : ℂ) * n t - w1 t * n1 t) / (n t) ^ 2 * E t‖ * (2 * ‖k‖)
      ≤ (G / nlo * ‖E x‖ + G / nlo * ‖E x‖ + (G * nhi + G * G) / nlo ^ 2 * ‖E x‖) * (2 * ‖k‖) := by
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h0)) hint)
    _ = _ := by ring

/-- the second-order constant -/
noncomputable def C2 (nlo nhi G : ℝ) : ℝ :=
  (G * C1 nhi G ^ 2 + (2 * G / nlo + (G * nhi + G * G) / nlo ^ 2) / 2 +
    (G * C1 nhi G ^ 2 + 4 * G * nhi * C1 nhi G ^ 2 + 4 * nhi * G ^ 2 * C1 nhi G)) / 2

set_option maxHeartbeats 1000000 in
/-- **`|r - w/(2ik)| ≤ C₂/|k|²`** for `Im k ≥ 0`, `|k| ≥ 1` -/
theorem rC2 (hk1 : 1 ≤ ‖k‖) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖r x - w x / (2 * I * k)‖ ≤ C2 nlo nhi G / ‖k‖ ^ 2 := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk1; linarith
  have hkp : 0 < ‖k‖ := norm_pos_iff.2 hk0
  have hG := D.G_nonneg
  have hnh := D.nhi_pos.le
  have hC1 : 0 ≤ C1 nhi G := by unfold C1; positivity
  have hsub : Icc x 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hx.1 le_rfl
  have hk2 : (2 * I * k) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hk0
  set E := Ee k n
  have hEc : ContinuousOn (fun t => E t / E x) (Icc 0 1) :=
    (continuous_Ee D.nc).continuousOn.div continuousOn_const fun _ _ => Ee_ne _ _ _
  have hw1c : ContinuousOn (fun x => (w1 x : ℂ)) (Icc 0 1) := continuous_ofReal.comp_continuousOn D.w1c
  have hwc : ContinuousOn (fun x => (w x : ℂ)) (Icc 0 1) := continuous_ofReal.comp_continuousOn D.wc
  have hnc : ContinuousOn (fun x => (n x : ℂ)) (Icc 0 1) := (continuous_ofReal.comp D.nc).continuousOn
  have htc : ContinuousOn (fun t => (w1 t : ℂ) * r t ^ 2 + 2 * w t * r t *
      (-(2 * I * k * n t * r t) + n t * w t * (1 - r t ^ 2))) (Icc 0 1) :=
    (hw1c.mul (D.rc.pow 2)).add (((continuousOn_const.mul hwc).mul D.rc).mul D.rpc)
  have hsplit : ∫ t in x..1, E t / E x * ((w1 t : ℂ) * (1 - r t ^ 2) - 2 * w t * r t *
      (-(2 * I * k * n t * r t) + n t * w t * (1 - r t ^ 2))) =
      (∫ t in x..1, E t / E x * w1 t) - ∫ t in x..1, E t / E x * ((w1 t : ℂ) * r t ^ 2 + 2 * w t * r t *
      (-(2 * I * k * n t * r t) + n t * w t * (1 - r t ^ 2))) := by
    rw [← intervalIntegral.integral_sub (f := fun t => E t / E x * w1 t)
      (g := fun t => E t / E x * ((w1 t : ℂ) * r t ^ 2 + 2 * w t * r t *
        (-(2 * I * k * n t * r t) + n t * w t * (1 - r t ^ 2))))
      ((hEc.mul hw1c).mono hsub |>.intervalIntegrable_of_Icc hx.2)
      ((hEc.mul htc).mono hsub |>.intervalIntegrable_of_Icc hx.2)]
    congr 1; funext t; ring
  have hrep := D.rep hk0 hx
  rw [hsplit] at hrep
  set J1 := ∫ t in x..1, E t / E x * w1 t
  set J2 := ∫ t in x..1, E t / E x * ((w1 t : ℂ) * r t ^ 2 + 2 * w t * r t *
      (-(2 * I * k * n t * r t) + n t * w t * (1 - r t ^ 2)))
  have he : r x - w x / (2 * I * k) = (-(w x * r x ^ 2) + J1 - J2) / (2 * I * k) := by
    rw [eq_div_iff hk2] at hrep
    rw [eq_div_iff hk2, sub_mul, div_mul_cancel₀ _ hk2]
    linear_combination hrep
  rw [he, norm_div]
  have hden : ‖2 * I * k‖ = 2 * ‖k‖ := by simp [norm_mul]
  rw [hden]
  -- the three bounds
  have hr : ‖r x‖ ≤ C1 nhi G / ‖k‖ := D.rC1 hk0 hx
  have hk1' : 1 / ‖k‖ ^ 2 ≤ 1 / ‖k‖ := by
    apply one_div_le_one_div_of_le hkp; nlinarith
  have b1 : ‖(w x : ℂ) * r x ^ 2‖ ≤ G * C1 nhi G ^ 2 / ‖k‖ ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    calc |w x| * ‖r x‖ ^ 2 ≤ G * (C1 nhi G / ‖k‖) ^ 2 :=
          mul_le_mul (D.wb x hx) (pow_le_pow_left₀ (norm_nonneg _) hr 2) (sq_nonneg _) hG
      _ = _ := by ring
  have b2 : ‖J1‖ ≤ (2 * G / nlo + (G * nhi + G * G) / nlo ^ 2) / (2 * ‖k‖) := D.J1_le hk0 hx
  set K2 := G * C1 nhi G ^ 2 + 4 * G * nhi * C1 nhi G ^ 2 + 4 * nhi * G ^ 2 * C1 nhi G
  have hK2 : 0 ≤ K2 := by positivity
  have b3 : ‖J2‖ ≤ K2 / ‖k‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hx.2).trans ?_
    refine (intervalIntegral.integral_mono_on (g := fun _ => K2 / ‖k‖) hx.2 ?_
      intervalIntegrable_const fun t ht => ?_).trans ?_
    · exact ((hEc.mul htc).norm.mono hsub).intervalIntegrable_of_Icc hx.2
    · rw [norm_mul]
      have h1 := norm_Ee_ratio (k := k) D.hk D.nc (fun u => (D.hnlo.le.trans (D.nlo_le u))) ht.1
      have h2 := D.tail_le (hsub ht)
      have hrt : ‖r t‖ ≤ C1 nhi G / ‖k‖ := D.rC1 hk0 (hsub ht)
      have hrt0 := norm_nonneg (r t)
      have q1 : G * ‖r t‖ ^ 2 ≤ G * C1 nhi G ^ 2 / ‖k‖ := by
        calc G * ‖r t‖ ^ 2 ≤ G * (C1 nhi G / ‖k‖) ^ 2 := by gcongr
          _ = G * C1 nhi G ^ 2 * (1 / ‖k‖ ^ 2) := by ring
          _ ≤ G * C1 nhi G ^ 2 * (1 / ‖k‖) := by gcongr
          _ = _ := by ring
      have q2 : 4 * G * nhi * ‖k‖ * ‖r t‖ ^ 2 ≤ 4 * G * nhi * C1 nhi G ^ 2 / ‖k‖ := by
        calc 4 * G * nhi * ‖k‖ * ‖r t‖ ^ 2 ≤ 4 * G * nhi * ‖k‖ * (C1 nhi G / ‖k‖) ^ 2 := by gcongr
          _ = _ := by field_simp
      have q3 : 4 * nhi * G ^ 2 * ‖r t‖ ≤ 4 * nhi * G ^ 2 * C1 nhi G / ‖k‖ := by
        calc 4 * nhi * G ^ 2 * ‖r t‖ ≤ 4 * nhi * G ^ 2 * (C1 nhi G / ‖k‖) := by gcongr
          _ = _ := by ring
      calc _ ≤ 1 * (G * ‖r t‖ ^ 2 + 4 * G * nhi * ‖k‖ * ‖r t‖ ^ 2 + 4 * nhi * G ^ 2 * ‖r t‖) :=
            mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ ≤ K2 / ‖k‖ := by simp only [K2]; rw [one_mul, add_div, add_div]; linarith
    · rw [intervalIntegral.integral_const, smul_eq_mul]
      have : 0 ≤ K2 / ‖k‖ := by positivity
      nlinarith [hx.1]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hnum : ‖-(↑(w x) * r x ^ 2) + J1 - J2‖ ≤ G * C1 nhi G ^ 2 / ‖k‖ ^ 2 +
      (2 * G / nlo + (G * nhi + G * G) / nlo ^ 2) / (2 * ‖k‖) + K2 / ‖k‖ := by
    refine (norm_sub_le _ _).trans ?_
    refine add_le_add ((norm_add_le _ _).trans (add_le_add ?_ b2)) b3
    rw [norm_neg]; exact b1
  calc ‖-(↑(w x) * r x ^ 2) + J1 - J2‖ * ‖k‖ ^ 2
      ≤ (G * C1 nhi G ^ 2 / ‖k‖ ^ 2 + (2 * G / nlo + (G * nhi + G * G) / nlo ^ 2) / (2 * ‖k‖) +
          K2 / ‖k‖) * ‖k‖ ^ 2 := by gcongr
    _ = G * C1 nhi G ^ 2 + (2 * G / nlo + (G * nhi + G * G) / nlo ^ 2) / 2 * ‖k‖ + K2 * ‖k‖ := by
        field_simp
    _ ≤ (G * C1 nhi G ^ 2 + (2 * G / nlo + (G * nhi + G * G) / nlo ^ 2) / 2 + K2) * ‖k‖ := by
        have : 0 ≤ G * C1 nhi G ^ 2 := by positivity
        nlinarith
    _ = C2 nlo nhi G * (2 * ‖k‖) := by simp only [C2, K2]; ring

end RData

end PaperVerify.Chen
