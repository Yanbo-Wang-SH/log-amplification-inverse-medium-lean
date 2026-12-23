import PaperVerify.BaoDecomp

/-!
# Bao paper, Theorem 3.8: the lower bound for the linearized reconstruction

`ε⋆(k) = iδ sgn(k) P(0,k)/|P(0,k)|` gives `‖𝓛_{k₀} ε⋆‖_{L²} ≥ c δ log k₀ - C δ`.
(In Lean `sgn k` is replaced by the continuous `max (-1) (min 1 k)`, equal to `sgn k` for `|k| ≥ 1`;
this changes neither `|ε⋆| ≤ δ` nor `ℓ(ε⋆)`, so the conclusion `sup_{|ε|≤δ} ‖𝓛ε‖ ≳ δ log k₀` is the same.)
-/

open MeasureTheory Set Filter Topology Complex intervalIntegral
open scoped Real

namespace PaperVerify.Bao

variable {k0 : ℝ}

lemma hy2' {e : ℝ → ℂ} (he : Continuous e) (hk0 : 1 ≤ k0) (α β : ℝ) :
    ∫ y in α..β, ‖ghat (k0 := k0) e y‖ ^ (2:ℝ) ≤
      2 * π * (HiR (k0 := k0) fun k => ‖e k * gk k‖ ^ ((2:ℝ) / (2 - 1))) ^ ((2:ℝ) - 1) := by
  rcases le_total α β with h | h
  · exact hy2 he hk0 α β h
  · rw [intervalIntegral.integral_symm]
    have h1 : 0 ≤ ∫ y in β..α, ‖ghat (k0 := k0) e y‖ ^ (2:ℝ) :=
      intervalIntegral.integral_nonneg h fun _ _ => by positivity
    have h2 := hy2 he hk0 β α h
    have h3 : 0 ≤ ∫ y in β..α, ‖ghat (k0 := k0) e y‖ ^ (2:ℝ) := h1
    linarith

/-- `L²` lower bound from a pointwise one: `c ≤ |f| + g` on `[0,x₀]` gives
`‖f‖₂ ≥ c √x₀ / 2 - ‖g‖₂` -/
lemma L2_lower {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {c x0 : ℝ} (hx0 : 0 < x0)
    (hx1 : x0 ≤ 1) (hg0 : ∀ x, 0 ≤ g x) (h : ∀ x ∈ Icc 0 x0, c ≤ |f x| + g x) :
    c * Real.sqrt x0 / 2 - Real.sqrt (∫ x in (0:ℝ)..1, g x ^ 2) ≤ Real.sqrt (∫ x in (0:ℝ)..1, f x ^ 2) := by
  set F := Real.sqrt (∫ x in (0:ℝ)..1, f x ^ 2)
  set G := Real.sqrt (∫ x in (0:ℝ)..1, g x ^ 2)
  have hF0 : 0 ≤ F := Real.sqrt_nonneg _
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  rcases le_or_gt c 0 with hc | hc
  · have : c * Real.sqrt x0 / 2 ≤ 0 := by
      have := Real.sqrt_nonneg x0; nlinarith
    linarith
  have hfi : ∀ a b : ℝ, IntervalIntegrable (fun x => f x ^ 2) volume a b := fun a b =>
    (hf.pow 2).intervalIntegrable _ _
  have hgi : ∀ a b : ℝ, IntervalIntegrable (fun x => g x ^ 2) volume a b := fun a b =>
    (hg.pow 2).intervalIntegrable _ _
  have h1 : c ^ 2 * x0 ≤ ∫ x in (0:ℝ)..x0, (2 * f x ^ 2 + 2 * g x ^ 2) := by
    have := intervalIntegral.integral_mono_on hx0.le (intervalIntegrable_const (c := c ^ 2))
      (((hfi 0 x0).const_mul 2).add ((hgi 0 x0).const_mul 2)) fun x hx => by
        have h5 := pow_le_pow_left₀ hc.le (h x hx) 2
        nlinarith [sq_abs (f x), sq_nonneg (|f x| - g x)]
    simpa [mul_comm] using this
  have h2 : ∫ x in (0:ℝ)..x0, (2 * f x ^ 2 + 2 * g x ^ 2) ≤ 2 * F ^ 2 + 2 * G ^ 2 := by
    rw [intervalIntegral.integral_add ((hfi 0 x0).const_mul 2) ((hgi 0 x0).const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hmf : ∫ x in (0:ℝ)..x0, f x ^ 2 ≤ ∫ x in (0:ℝ)..1, f x ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl hx0.le hx1 (ae_of_all _ fun x => sq_nonneg (f x)) (hfi 0 1)
    have hmg : ∫ x in (0:ℝ)..x0, g x ^ 2 ≤ ∫ x in (0:ℝ)..1, g x ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl hx0.le hx1 (ae_of_all _ fun x => sq_nonneg (g x)) (hgi 0 1)
    have hF2 : F ^ 2 = ∫ x in (0:ℝ)..1, f x ^ 2 :=
      Real.sq_sqrt (intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg (f x))
    have hG2 : G ^ 2 = ∫ x in (0:ℝ)..1, g x ^ 2 :=
      Real.sq_sqrt (intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg (g x))
    rw [hF2, hG2]; linarith
  have h3 : (c * Real.sqrt x0) ^ 2 ≤ (2 * (F + G)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hx0.le]; nlinarith
  have h4 : c * Real.sqrt x0 ≤ 2 * (F + G) := by
    by_contra hh; push Not at hh; nlinarith [h3, hF0, hG0]
  linarith

/-- continuous replacement of `sgn k` (equal to it for `|k| ≥ 1`) -/
def clampS (k : ℝ) : ℝ := max (-1) (min 1 k)

lemma clampS_neg (k : ℝ) : clampS (-k) = -clampS k := by
  unfold clampS
  rcases le_total k (-1) with h | h
  · rw [min_eq_right (by linarith : k ≤ 1), max_eq_left h, min_eq_left (by linarith : (1:ℝ) ≤ -k),
      max_eq_right (by norm_num : (-1:ℝ) ≤ 1)]; norm_num
  · rcases le_total k 1 with h' | h'
    · rw [min_eq_right h', max_eq_right h, min_eq_right (by linarith : -k ≤ 1),
        max_eq_right (by linarith : -1 ≤ -k)]
    · rw [min_eq_left h', max_eq_right (by norm_num : (-1:ℝ) ≤ 1), min_eq_right (by linarith : -k ≤ 1),
        max_eq_left (by linarith : -k ≤ -1)]

lemma abs_clampS_le (k : ℝ) : |clampS k| ≤ 1 := by
  unfold clampS; rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

lemma cont_clampS : Continuous clampS := continuous_const.max (continuous_const.min continuous_id)

/-- `ε⋆(k) = iδ sgn(k) P(0,k)/|P(0,k)|` (with `P = 2p₊ = 2d₊`) -/
noncomputable def estar (M : TS k0) (b δ : ℝ) (k : ℝ) : ℂ :=
  I * δ * (clampS k : ℂ) * (PP M M 0 k * ((max ‖PP M M 0 k‖ (2 * b) : ℝ) : ℂ)⁻¹)

variable (M : TS k0) {b δ : ℝ}

lemma cont_PP0 : Continuous fun k => PP M M 0 k :=
  (M.cp.comp (continuous_const.prodMk continuous_id)).add (M.cp.comp (continuous_const.prodMk continuous_id))

lemma cont_estar (hb : 0 < b) : Continuous (estar M b δ) := by
  unfold estar
  refine (continuous_const.mul (continuous_ofReal.comp cont_clampS)).mul ((cont_PP0 M).mul ?_)
  refine (continuous_ofReal.comp ((cont_PP0 M).norm.max continuous_const)).inv₀ fun k => ?_
  exact ofReal_ne_zero.2 (lt_of_lt_of_le (by linarith) (le_max_right _ _)).ne'

lemma norm_estar_le (hb : 0 < b) (hδ : 0 ≤ δ) (k : ℝ) : ‖estar M b δ k‖ ≤ δ := by
  unfold estar
  have hm : 0 < max ‖PP M M 0 k‖ (2 * b) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_I, Complex.norm_real,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hδ, abs_of_pos hm]
  have h1 := abs_clampS_le k
  have h2 : ‖PP M M 0 k‖ * (max ‖PP M M 0 k‖ (2 * b))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hm]; exact le_max_left _ _
  have h3 : 0 ≤ ‖PP M M 0 k‖ * (max ‖PP M M 0 k‖ (2 * b))⁻¹ := by positivity
  calc 1 * δ * |clampS k| * (‖PP M M 0 k‖ * (max ‖PP M M 0 k‖ (2 * b))⁻¹) ≤ 1 * δ * 1 * 1 := by gcongr
    _ = δ := by ring

lemma estar_symm (hS : Symm M) (k : ℝ) : estar M b δ (-k) = (starRingEnd ℂ) (estar M b δ k) := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hP : PP M M 0 (-k) = (starRingEnd ℂ) (PP M M 0 k) := by
    simp only [PP, hS.p 0 h0, map_add]
  unfold estar
  rw [hP, clampS_neg, Complex.norm_conj]
  simp only [map_mul, map_inv₀, Complex.conj_I, Complex.conj_ofReal, ofReal_neg]
  ring

/-- the integrand of `ℓ(ε⋆)`: `ε⋆(k)/(ik P(0,k)) = δ/(|k| |P(0,k)|)` -/
lemma ell_estar_pt {B c1 c2 : ℝ} (hM : ChenBd M b B c1 c2) (hb : 0 < b) {k : ℝ} (hk1 : 1 ≤ |k|)
    (hk2 : |k| ≤ k0) :
    estar M b δ k * (I * k)⁻¹ * (PP M M 0 k)⁻¹ = ((δ / (|k| * ‖PP M M 0 k‖) : ℝ) : ℂ) := by
  have hP := PP_lower hM hM (s := 0) ⟨le_rfl, zero_le_one⟩ (kin hk1 hk2)
  have hPn : PP M M 0 k ≠ 0 := fun h => by rw [h, norm_zero] at hP; linarith
  have hk : k ≠ 0 := by intro h; rw [h, abs_zero] at hk1; linarith
  have hmx : max ‖PP M M 0 k‖ (2 * b) = ‖PP M M 0 k‖ := max_eq_left hP
  have hcl : (clampS k : ℂ) / k = ((|k|)⁻¹ : ℝ) := by
    unfold clampS
    rcases le_or_gt 0 k with h | h
    · rw [abs_of_nonneg h] at hk1 ⊢
      rw [min_eq_left hk1, max_eq_right (by norm_num)]; push_cast; field_simp
    · rw [abs_of_neg h] at hk1 ⊢
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]; push_cast; field_simp
  unfold estar
  rw [hmx]
  have hn : ((‖PP M M 0 k‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hPn)
  calc I * δ * (clampS k : ℂ) * (PP M M 0 k * ((‖PP M M 0 k‖ : ℝ) : ℂ)⁻¹) * (I * k)⁻¹ * (PP M M 0 k)⁻¹
      = δ * ((clampS k : ℂ) / k) * ((‖PP M M 0 k‖ : ℝ) : ℂ)⁻¹ := by
        field_simp
    _ = _ := by rw [hcl]; push_cast; field_simp

lemma B_pos {B c1 c2 : ℝ} (hM : ChenBd M b B c1 c2) (hb : 0 < b) (hk0 : 0 ≤ k0) : b ≤ B := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hk : (0:ℝ) ∈ Icc (-k0) k0 := ⟨by linarith, hk0⟩
  have := hM.re_p 0 h0 0 hk
  have := Complex.re_le_norm (M.p 0 0)
  have := hM.nm_p 0 h0 0 hk
  linarith

/-- `ℓ(ε⋆)` is real and `≥ (δ/B) log k₀` -/
lemma ell_estar_ge {B c1 c2 : ℝ} (hM : ChenBd M b B c1 c2) (hb : 0 < b) (hδ : 0 ≤ δ) (hk0 : 1 ≤ k0) :
    ∃ r : ℝ, ell M M (estar M b δ) = r ∧ δ / B * Real.log k0 ≤ r := by
  have hB : 0 < B := lt_of_lt_of_le hb (B_pos M hM hb (by linarith))
  set φ : ℝ → ℝ := fun k => δ / (|k| * ‖PP M M 0 k‖)
  refine ⟨HiR (k0 := k0) φ, ?_, ?_⟩
  · unfold ell
    rw [hi_congr hk0 (ψ := fun k => ((φ k : ℝ) : ℂ)) fun k hk1 hk2 => ell_estar_pt M hM hb hk1 hk2]
    unfold Hi HiR
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]; push_cast; rfl
  · have hPup : ∀ k ∈ Icc (-k0) k0, ‖PP M M 0 k‖ ≤ 2 * B := fun k hk => by
      have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have := norm_add_le (M.p 0 k) (M.p 0 k)
      have := hM.nm_p 0 h0 k hk
      show ‖M.p 0 k + M.p 0 k‖ ≤ 2 * B; linarith
    have hPlo : ∀ k ∈ Icc (-k0) k0, 2 * b ≤ ‖PP M M 0 k‖ := fun k hk =>
      PP_lower hM hM (s := 0) ⟨le_rfl, zero_le_one⟩ hk
    have hφc : ∀ k, 1 ≤ |k| → |k| ≤ k0 → ContinuousAt φ k := fun k hk1 hk2 => by
      have h1 : 0 < |k| := by linarith
      have h2 := hPlo k (kin hk1 hk2)
      exact continuousAt_const.div (continuous_abs.continuousAt.mul (cont_PP0 M).norm.continuousAt)
        (mul_pos h1 (lt_of_lt_of_le (by linarith : (0:ℝ) < 2 * b) h2)).ne'
    have hpt : ∀ k, 1 ≤ |k| → |k| ≤ k0 → δ / (2 * B) * (1 / |k|) ≤ φ k := fun k hk1 hk2 => by
      have h1 : 0 < |k| := by linarith
      have h2 := hPlo k (kin hk1 hk2)
      have h3 := hPup k (kin hk1 hk2)
      simp only [φ]
      rw [div_mul_div_comm, mul_one, mul_comm (2 * B)]
      exact div_le_div_of_nonneg_left hδ (mul_pos h1 (by linarith)) (mul_le_mul_of_nonneg_left h3 h1.le)
    have hlog : ∫ k in (1:ℝ)..k0, δ / (2 * B) * (1 / |k|) = δ / (2 * B) * Real.log k0 := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      rw [intervalIntegral.integral_congr (g := fun k : ℝ => 1 / k) fun k hk => by
        rw [uIcc_of_le hk0] at hk; simp only [abs_of_pos (show (0:ℝ) < k by linarith [hk.1])]]
      rw [integral_one_div_of_pos one_pos (by linarith), div_one]
    have hcs : ContinuousOn (fun k : ℝ => δ / (2 * B) * (1 / |k|)) (uIcc 1 k0) := by
      refine continuousOn_const.mul (continuousOn_const.div continuous_abs.continuousOn fun k hk => ?_)
      rw [uIcc_of_le hk0] at hk; exact abs_ne_zero.2 (ne_of_gt (by linarith [hk.1]))
    have hφ1 : ContinuousOn φ (uIcc 1 k0) := fun k hk => by
      rw [uIcc_of_le hk0] at hk
      exact (hφc k (by rw [abs_of_pos (by linarith [hk.1])]; exact hk.1)
        (by rw [abs_of_pos (by linarith [hk.1])]; exact hk.2)).continuousWithinAt
    have hφ2 : ContinuousOn (fun k => φ (-k)) (uIcc 1 k0) := fun k hk => by
      rw [uIcc_of_le hk0] at hk
      exact ((hφc (-k) (by rw [abs_neg, abs_of_pos (by linarith [hk.1])]; exact hk.1)
        (by rw [abs_neg, abs_of_pos (by linarith [hk.1])]; exact hk.2)).comp
          continuous_neg.continuousAt).continuousWithinAt
    have i1 : δ / (2 * B) * Real.log k0 ≤ ∫ k in (1:ℝ)..k0, φ k := by
      rw [← hlog]
      exact intervalIntegral.integral_mono_on hk0 hcs.intervalIntegrable hφ1.intervalIntegrable
        fun k hk => hpt k (by rw [abs_of_pos (by linarith [hk.1])]; exact hk.1)
          (by rw [abs_of_pos (by linarith [hk.1])]; exact hk.2)
    have i2 : δ / (2 * B) * Real.log k0 ≤ ∫ k in -k0..(-1), φ k := by
      rw [← intervalIntegral.integral_comp_neg (a := 1) (b := k0) φ, ← hlog]
      exact intervalIntegral.integral_mono_on hk0 hcs.intervalIntegrable hφ2.intervalIntegrable
        fun k hk => by
          have := hpt (-k) (by rw [abs_neg, abs_of_pos (by linarith [hk.1])]; exact hk.1)
            (by rw [abs_neg, abs_of_pos (by linarith [hk.1])]; exact hk.2)
          rwa [abs_neg] at this
    unfold HiR
    have : δ / B * Real.log k0 = δ / (2 * B) * Real.log k0 + δ / (2 * B) * Real.log k0 := by
      field_simp; ring
    linarith

/-- `x₀` with `C_K Λ x₀ ≤ 1/(2B)` -/
noncomputable def x0L (B c1 c5 Λ : ℝ) : ℝ := 1 / (1 + 2 * B * CK c1 c5 * Λ)
/-- the constants of Theorem 3.8 -/
noncomputable def cL (b B c1 c2 c5 n2 n1 : ℝ) : ℝ :=
  n1 * (2 / π) * Real.sqrt (x0L B c1 c5 (Lam b c1 c2 c5 n2)) / (4 * B)
noncomputable def CLc (b B c1 c2 c3 c5 n2 n1 Cr σ0 : ℝ) : ℝ :=
  cL b B c1 c2 c5 n2 n1 + 2 * (n1 * (2 / π)) * Cdec b c1 c2 c3 Cr σ0

set_option maxHeartbeats 1000000 in
/-- **Theorem 3.8**: `‖𝓛_{k₀} ε⋆‖_{L²(0,1)} ≥ c δ log k₀ - C δ`, `|ε⋆| ≤ δ`. -/
theorem thm_lower {B c1 c2 c3 c5 n2 n1 Cr σ0 : ℝ} {m : ℕ} (hM : ChenBd M b B c1 c2) (hS : Symm M)
    (hC : Close M m c5) (hm : 4 ≤ m) (hk0 : 1 ≤ k0) (hc5 : 0 ≤ c5) (hb : 0 < b) (hc2 : 0 ≤ c2)
    (hn : ∀ x ∈ Icc (0:ℝ) 1, 1 + M.q x ≤ n2) (hn1 : 0 < n1) (hn1' : ∀ x ∈ Icc (0:ℝ) 1, n1 ≤ 1 + M.q x)
    (H : DecHyp M M c3 Cr) (ha : ∀ x ∈ Icc (0:ℝ) 1, |H.a x| ≤ 1 / 2)
    {σd : ℝ → ℝ} (hσ : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt H.σ (σd x) x) (hσd : ContinuousOn σd (uIcc 0 1))
    (hσ0 : 0 < σ0) (hlow : ∀ x ∈ Icc (0:ℝ) 1, σ0 ≤ σd x) (hδ : 0 ≤ δ)
    (L : LinSol M (estar M b δ)) :
    cL b B c1 c2 c5 n2 n1 * δ * Real.log k0 - CLc b B c1 c2 c3 c5 n2 n1 Cr σ0 * δ ≤
      Real.sqrt (∫ x in (0:ℝ)..1, L.qd x ^ 2) := by
  have he : Continuous (estar M b δ) := cont_estar M hb
  have hes : ∀ k, (estar M b δ) (-k) = (starRingEnd ℂ) ((estar M b δ) k) := estar_symm M hS
  have heδ : ∀ k, ‖(estar M b δ) k‖ ≤ δ := norm_estar_le M hb hδ
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hB : 0 < B := lt_of_lt_of_le hb (B_pos M hM hb (by linarith))
  have hn2 : 0 ≤ n2 := ((M.pos 0 h01).le).trans (hn 0 h01)
  have hc1 : 0 ≤ c1 := c1_nonneg' hM hM (by linarith)
  have hCo : 0 ≤ Cosc b c1 c2 := by unfold Cosc; positivity
  have hCK : 0 ≤ CK c1 c5 := by unfold CK; positivity
  set Λ := Lam b c1 c2 c5 n2
  have hΛ : 0 ≤ Λ := by simp only [Λ, Lam]; positivity
  set x0 := x0L B c1 c5 Λ
  have hx0 : 0 < x0 := by simp only [x0, x0L]; positivity
  have hx1 : x0 ≤ 1 := by
    simp only [x0, x0L]; rw [div_le_one (by positivity)]; nlinarith [mul_nonneg (mul_nonneg hB.le hCK) hΛ]
  have hx0B : CK c1 c5 * Λ * x0 ≤ 1 / (2 * B) := by
    simp only [x0, x0L]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hCK hΛ]
  have hlog0 : 0 ≤ Real.log k0 := Real.log_nonneg hk0
  have hN : Nk (estar M b δ) k0 ≤ δ * (1 + Real.log k0) := Nk_le he hk0 fun k _ => heδ k
  have hstab := stab_lin L hM hS hC hm hk0 hc5 hb hc2 hn he hes
  obtain ⟨r, hr, hrlow⟩ := ell_estar_ge M hM hb hδ hk0
  set κ := n1 * (2 / π)
  have hκ : 0 < κ := by positivity
  set c' := δ / (2 * B) * (Real.log k0 - 1)
  -- pointwise bound on `[0,x₀]`
  have hpt : ∀ x ∈ Icc 0 x0, κ * c' ≤ |L.qd x| + κ * ‖EdE M M (estar M b δ) x - ell M M (estar M b δ)‖ := by
    intro x hx
    have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.1, hx.2.trans hx1⟩
    have hrep := rep_lin L he hx'
    have hK := kterm_boundF hM hM hS hS hC hC hm hk0 hc5 L.cqd hx'
    have hI : ∫ t in (0:ℝ)..x, |L.qd t| ≤ x * (Λ * Nk (estar M b δ) k0) := by
      have := intervalIntegral.integral_mono_on hx.1 (L.cqd.abs.intervalIntegrable (μ := volume) _ _)
        (intervalIntegrable_const (c := Λ * Nk (estar M b δ) k0)) fun t ht =>
          hstab t ⟨ht.1, ht.2.trans hx'.2⟩
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this; exact this
    have hNn : 0 ≤ Nk (estar M b δ) k0 := intervalIntegral.integral_nonneg (by linarith) fun k _ => by positivity
    have hKb : CK c1 c5 * ∫ t in (0:ℝ)..x, |L.qd t| ≤ δ * (1 + Real.log k0) / (2 * B) := by
      calc CK c1 c5 * ∫ t in (0:ℝ)..x, |L.qd t| ≤ CK c1 c5 * (x * (Λ * Nk (estar M b δ) k0)) :=
            mul_le_mul_of_nonneg_left hI hCK
        _ ≤ CK c1 c5 * (x0 * (Λ * (δ * (1 + Real.log k0)))) := by
            gcongr; exact hx.2
        _ = (CK c1 c5 * Λ * x0) * (δ * (1 + Real.log k0)) := by ring
        _ ≤ 1 / (2 * B) * (δ * (1 + Real.log k0)) := by gcongr
        _ = δ * (1 + Real.log k0) / (2 * B) := by ring
    -- `|q̇/(1+q)| ≥ (2/π)(r - ‖E - ℓ‖) - (2/π) C_K ∫|q̇|`
    have e1 : ‖(2:ℂ) / (π:ℂ)‖ = 2 / π := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]; simp
    have e2 : ‖(2:ℂ) * I / (π:ℂ)‖ = 2 / π := by
      rw [norm_div, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]; simp
    set E := EdE M M (estar M b δ) x
    set K2 := ∫ s in (0:ℝ)..x, ∫ t in (0:ℝ)..s, (L.qd t : ℂ) * Kker M M s t
    have hq1 : 2 / π * ‖E‖ - 2 / π * ‖K2‖ ≤ |L.qd x / (1 + M.q x)| := by
      have h := congrArg norm hrep
      rw [Complex.norm_real, Real.norm_eq_abs] at h
      rw [h]
      have := norm_sub_norm_le ((2:ℂ) / π * E) (-(2 * I / π * K2))
      rw [sub_neg_eq_add, norm_neg, norm_mul, norm_mul, e1, e2] at this
      linarith
    have hE : r - ‖E - ell M M (estar M b δ)‖ ≤ ‖E‖ := by
      have h7 := norm_sub_le E (E - ell M M (estar M b δ))
      rw [sub_sub_cancel, hr, Complex.norm_real, Real.norm_eq_abs] at h7
      rw [hr]
      linarith [le_abs_self r]
    have hp := M.pos x hx'
    have hq2 : n1 * |L.qd x / (1 + M.q x)| ≤ |L.qd x| := by
      rw [abs_div, abs_of_pos hp, mul_div_assoc', div_le_iff₀ hp]
      have := mul_le_mul_of_nonneg_left (hn1' x hx') (abs_nonneg (L.qd x))
      linarith
    have hpi : 0 < 2 / π := by positivity
    have h3 : 2 / π * (r - ‖E - ell M M (estar M b δ)‖) - 2 / π * (δ * (1 + Real.log k0) / (2 * B)) ≤
        |L.qd x / (1 + M.q x)| := by
      have := mul_le_mul_of_nonneg_left hE hpi.le
      have := mul_le_mul_of_nonneg_left (hK.trans hKb) hpi.le
      linarith
    have h4 : c' ≤ r - δ * (1 + Real.log k0) / (2 * B) := by
      simp only [c']
      have : δ / B * Real.log k0 = 2 * (δ / (2 * B)) * Real.log k0 := by field_simp
      have h5 : δ * (1 + Real.log k0) / (2 * B) = δ / (2 * B) * (1 + Real.log k0) := by ring
      rw [h5]; nlinarith
    have h6 := mul_le_mul_of_nonneg_left h3 hn1.le
    simp only [κ]
    nlinarith [mul_le_mul_of_nonneg_left h4 (mul_nonneg hn1.le hpi.le)]
  -- `L²`
  have hgc : Continuous fun x => κ * ‖EdE M M (estar M b δ) x - ell M M (estar M b δ)‖ :=
    continuous_const.mul ((cont_EdE M M he).sub continuous_const).norm
  have hL := L2_lower L.cqd hgc hx0 hx1 (fun x => by positivity) hpt
  have hdec := decomp_Lp hM hM H hb he hk0 hc2 (p := 2) le_rfl (fun k _ => heδ k) ha hσ hσd hσ0 hlow
    (by simpa using hy2' he hk0 (H.σ 0) (H.σ 1))
  have hsq : Real.sqrt (∫ x in (0:ℝ)..1, (κ * ‖EdE M M (estar M b δ) x - ell M M (estar M b δ)‖) ^ 2) ≤
      κ * (Cdec b c1 c2 c3 Cr σ0 * 2 * δ) := by
    have e3 : ∫ x in (0:ℝ)..1, (κ * ‖EdE M M (estar M b δ) x - ell M M (estar M b δ)‖) ^ 2 =
        κ ^ 2 * ∫ x in (0:ℝ)..1, ‖EdE M M (estar M b δ) x - ell M M (estar M b δ)‖ ^ (2:ℝ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [Real.rpow_two]; ring
    rw [e3, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hκ.le, Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_left hdec hκ.le
  have hfin : κ * c' * Real.sqrt x0 / 2 - κ * (Cdec b c1 c2 c3 Cr σ0 * 2 * δ) ≤
      Real.sqrt (∫ x in (0:ℝ)..1, L.qd x ^ 2) := by linarith
  have heq : cL b B c1 c2 c5 n2 n1 * δ * Real.log k0 - CLc b B c1 c2 c3 c5 n2 n1 Cr σ0 * δ =
      κ * c' * Real.sqrt x0 / 2 - κ * (Cdec b c1 c2 c3 Cr σ0 * 2 * δ) := by
    simp only [cL, CLc, c', κ, x0, Λ]
    field_simp
    ring
  rw [heq]; exact hfin

end PaperVerify.Bao
