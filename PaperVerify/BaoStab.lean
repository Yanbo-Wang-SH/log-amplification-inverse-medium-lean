import PaperVerify.BaoRep
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Bao paper 1, §3.1: Lemma 3.5 (oscillatory integral), Lemma 3.6 (kernel), Theorem 3.1

The uniform bounds of Proposition 2.1 (Chen–Rokhlin, [Chen92]) for the truncated impedances
enter as the hypothesis `ChenBd`. -/

open Complex Real MeasureTheory Set Filter Topology intervalIntegral

namespace PaperVerify.Bao

variable {k0 : ℝ}

/-- Proposition 2.1 (a)(b) for the truncated impedances of one medium (hypothesis, [Chen92]) -/
structure ChenBd (M : TS k0) (b B c1 c2 : ℝ) : Prop where
  re_p : ∀ x ∈ Icc (0:ℝ) 1, ∀ k ∈ Icc (-k0) k0, b ≤ (M.p x k).re
  re_pm : ∀ x ∈ Icc (0:ℝ) 1, ∀ k ∈ Icc (-k0) k0, b ≤ (M.pm x k).re
  nm_p : ∀ x ∈ Icc (0:ℝ) 1, ∀ k ∈ Icc (-k0) k0, ‖M.p x k‖ ≤ B
  nm_pm : ∀ x ∈ Icc (0:ℝ) 1, ∀ k ∈ Icc (-k0) k0, ‖M.pm x k‖ ≤ B
  osc_p : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1, ∀ k ∈ Icc (-k0) k0,
    ‖cexp (2 * I * k * ∫ τ in t..x, M.p τ k)‖ ≤ c1
  osc_pm : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1, ∀ k ∈ Icc (-k0) k0,
    ‖cexp (2 * I * k * ∫ τ in t..x, M.pm τ k)‖ ≤ c1
  der_p : ∀ x ∈ Icc (0:ℝ) 1, ∀ k ∈ Icc (-k0) k0,
    ‖I * k * (1 + M.q x) - I * k * M.p x k ^ 2‖ ≤ c2

lemma exp_pair {u v : ℂ} {c : ℝ} (hu : ‖cexp (2 * u)‖ ≤ c) (hv : ‖cexp (2 * v)‖ ≤ c) :
    ‖cexp (u + v)‖ ≤ c := by
  rw [Complex.norm_exp] at *
  simp only [Complex.add_re, Complex.mul_re] at *
  norm_num at hu hv
  have hX : Real.exp (2 * u.re) = Real.exp u.re ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  have hY : Real.exp (2 * v.re) = Real.exp v.re ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  rw [Real.exp_add]
  rw [hX] at hu; rw [hY] at hv
  nlinarith [sq_nonneg (Real.exp u.re - Real.exp v.re)]

variable (M Mt : TS k0)

lemma norm_exp_negAp {b B c1 c2 : ℝ} (hM : ChenBd M b B c1 c2) (hMt : ChenBd Mt b B c1 c2)
    {t s k : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) (hk : k ∈ Icc (-k0) k0) :
    ‖cexp (-Ap M Mt t s k)‖ ≤ c1 := by
  have hi : ∀ (N : TS k0), IntervalIntegrable (fun τ => N.p τ k) volume t s := fun N =>
    (N.cp.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have e : -Ap M Mt t s k = (I * k * ∫ τ in s..t, M.p τ k) + (I * k * ∫ τ in s..t, Mt.p τ k) := by
    unfold Ap
    rw [intervalIntegral.integral_add (hi M) (hi Mt), intervalIntegral.integral_symm s t,
      intervalIntegral.integral_symm s t]
    ring
  rw [e]
  refine exp_pair ?_ ?_
  · have := hM.osc_p s hs t ht k hk; rwa [show 2 * (I * k * ∫ τ in s..t, M.p τ k) =
      2 * I * k * ∫ τ in s..t, M.p τ k by ring]
  · have := hMt.osc_p s hs t ht k hk; rwa [show 2 * (I * k * ∫ τ in s..t, Mt.p τ k) =
      2 * I * k * ∫ τ in s..t, Mt.p τ k by ring]

lemma norm_exp_Am {b B c1 c2 : ℝ} (hM : ChenBd M b B c1 c2) (hMt : ChenBd Mt b B c1 c2)
    {t s k : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) (hk : k ∈ Icc (-k0) k0) :
    ‖cexp (Am M Mt t s k)‖ ≤ c1 := by
  have hi : ∀ (N : TS k0), IntervalIntegrable (fun τ => N.pm τ k) volume t s := fun N =>
    (N.cpm.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have e : Am M Mt t s k = (I * k * ∫ τ in t..s, M.pm τ k) + (I * k * ∫ τ in t..s, Mt.pm τ k) := by
    unfold Am
    rw [intervalIntegral.integral_add (hi M) (hi Mt)]
    ring
  rw [e]
  refine exp_pair ?_ ?_
  · have := hM.osc_pm t ht s hs k hk; rwa [show 2 * (I * k * ∫ τ in t..s, M.pm τ k) =
      2 * I * k * ∫ τ in t..s, M.pm τ k by ring]
  · have := hMt.osc_pm t ht s hs k hk; rwa [show 2 * (I * k * ∫ τ in t..s, Mt.pm τ k) =
      2 * I * k * ∫ τ in t..s, Mt.pm τ k by ring]

/-! ### Lemma 3.5: the oscillatory integral -/

/-- the constant of Lemma 3.5 -/
noncomputable def Cosc (b c1 c2 : ℝ) : ℝ := c1 + c1 / b + c1 * c2 / (2 * b ^ 2)

/-- `P'` for `P = p₊ + p̃₊` -/
noncomputable def Dp (s k : ℝ) : ℂ :=
  (I * k * (1 + M.q s) - I * k * M.p s k ^ 2) + (I * k * (1 + Mt.q s) - I * k * Mt.p s k ^ 2)

/-- **Lemma 3.5**: `|∫₀ˣ e^{-A₊(0,s;k)} ds| ≤ C min(1, 1/|k|)` -/
theorem osc_bound {b B c1 c2 : ℝ} (hM : ChenBd M b B c1 c2) (hMt : ChenBd Mt b B c1 c2)
    (hb : 0 < b) (hc2 : 0 ≤ c2) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) {k : ℝ} (hk : k ∈ Icc (-k0) k0) :
    ‖∫ s in (0:ℝ)..x, cexp (-Ap M Mt 0 s k)‖ ≤ Cosc b c1 c2 * (1 / max 1 |k|) := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hsx : ∀ s ∈ uIcc (0:ℝ) x, s ∈ Icc (0:ℝ) 1 := fun s hs => by
    rw [uIcc_of_le hx.1] at hs; exact ⟨hs.1, hs.2.trans hx.2⟩
  have hE : ∀ s ∈ uIcc (0:ℝ) x, ‖cexp (-Ap M Mt 0 s k)‖ ≤ c1 := fun s hs =>
    norm_exp_negAp M Mt hM hMt h0 (hsx s hs) hk
  have hc1 : 0 ≤ c1 := le_trans (norm_nonneg _) (hE 0 (by simp))
  have hCo : c1 ≤ Cosc b c1 c2 := by
    unfold Cosc
    have h1 := div_nonneg hc1 hb.le
    have h2 : 0 ≤ c1 * c2 / (2 * b ^ 2) := by positivity
    linarith
  -- crude bound
  have hcrude : ‖∫ s in (0:ℝ)..x, cexp (-Ap M Mt 0 s k)‖ ≤ c1 := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (C := c1)
      (fun s hs => hE s (uIoc_subset_uIcc hs)) (f := fun s => cexp (-Ap M Mt 0 s k)) (a := 0) (b := x)
    rw [sub_zero, abs_of_nonneg hx.1] at this
    nlinarith [hx.2]
  rcases le_or_gt |k| 1 with hk1 | hk1
  · have : 1 / max 1 |k| = 1 := by rw [max_eq_left hk1, div_one]
    rw [this, mul_one]; exact hcrude.trans hCo
  -- `|k| > 1`: integration by parts
  have hk0 : (k : ℂ) ≠ 0 := by
    have : k ≠ 0 := fun h => by rw [h, abs_zero] at hk1; linarith
    exact_mod_cast this
  have hmin : 1 / max 1 |k| = 1 / |k| := by rw [max_eq_right hk1.le]
  rw [hmin]
  set P : ℝ → ℂ := fun s => M.p s k + Mt.p s k
  set A : ℝ → ℂ := fun s => Ap M Mt 0 s k
  have hPre : ∀ s ∈ Icc (0:ℝ) 1, 2 * b ≤ (P s).re := fun s hs => by
    simp only [P, Complex.add_re]; linarith [hM.re_p s hs k hk, hMt.re_p s hs k hk]
  have hPn : ∀ s ∈ Icc (0:ℝ) 1, 2 * b ≤ ‖P s‖ := fun s hs => (hPre s hs).trans (Complex.re_le_norm _)
  have hP0 : ∀ s ∈ Icc (0:ℝ) 1, P s ≠ 0 := fun s hs h => by
    have := hPn s hs; rw [h, norm_zero] at this; linarith
  have hDn : ∀ s ∈ Icc (0:ℝ) 1, ‖Dp M Mt s k‖ ≤ 2 * c2 := fun s hs => by
    unfold Dp
    refine (norm_add_le _ _).trans ?_
    linarith [hM.der_p s hs k hk, hMt.der_p s hs k hk]
  have hPc : Continuous P := contP_k M Mt k
  have hAc : Continuous A := continuous_iff_continuousAt.2 fun s => (hasDerivAt_Ap0 M Mt k s).continuousAt
  have hDc : Continuous fun s => Dp M Mt s k := by
    unfold Dp
    have hp : Continuous fun s => M.p s k := M.cp.comp (continuous_id.prodMk continuous_const)
    have hpt : Continuous fun s => Mt.p s k := Mt.cp.comp (continuous_id.prodMk continuous_const)
    exact ((continuous_const.mul (continuous_const.add (continuous_ofReal.comp M.cq))).sub
      (continuous_const.mul (hp.pow 2))).add ((continuous_const.mul (continuous_const.add
        (continuous_ofReal.comp Mt.cq))).sub (continuous_const.mul (hpt.pow 2)))
  -- `F = -e^{-A}/(ikP)`, `F' = e^{-A} + e^{-A} P'/(ikP²)`
  set F : ℝ → ℂ := fun s => -(cexp (-A s) / (I * k * P s))
  set G : ℝ → ℂ := fun s => cexp (-A s) * Dp M Mt s k / (I * k * P s ^ 2)
  have hF' : ∀ s ∈ Ioo (0:ℝ) x, HasDerivAt F (cexp (-A s) + G s) s := by
    intro s hs
    have hs1 : s ∈ Ioo (0:ℝ) 1 := ⟨hs.1, lt_of_lt_of_le hs.2 hx.2⟩
    have hsI : s ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self hs1
    have hPd : HasDerivAt P (Dp M Mt s k) s := by
      have := HasDerivAt.add (M.ric k s hs1) (Mt.ric k s hs1)
      exact this
    have hAd := HasDerivAt.cexp (HasDerivAt.neg (hasDerivAt_Ap0 M Mt k s))
    have hden := HasDerivAt.const_mul (I * (k : ℂ)) hPd
    have hne : I * (k : ℂ) * P s ≠ 0 := mul_ne_zero (mul_ne_zero I_ne_zero hk0) (hP0 s hsI)
    have := HasDerivAt.neg (HasDerivAt.div hAd hden hne)
    refine this.congr_deriv ?_
    have hPs : M.p s k + Mt.p s k ≠ 0 := hP0 s hsI
    simp only [G, A, P, Pi.neg_apply]
    field_simp
    ring
  have hFc : ContinuousOn F (Icc 0 x) := by
    have h1 : Continuous fun s => cexp (-A s) := Complex.continuous_exp.comp hAc.neg
    have h2 : Continuous fun s => I * (k : ℂ) * P s := continuous_const.mul hPc
    have h3 : ContinuousOn (fun s => (I * (k : ℂ) * P s)⁻¹) (Icc 0 x) :=
      h2.continuousOn.inv₀ fun s hs =>
        mul_ne_zero (mul_ne_zero I_ne_zero hk0) (hP0 s ⟨hs.1, hs.2.trans hx.2⟩)
    have h4 := (h1.continuousOn.mul h3).neg
    refine h4.congr fun s _ => ?_
    simp only [F, div_eq_mul_inv, Pi.neg_apply, Pi.mul_apply]
  have hGc : ContinuousOn G (uIcc 0 x) := by
    have h1 : Continuous fun s => cexp (-A s) * Dp M Mt s k :=
      (Complex.continuous_exp.comp hAc.neg).mul hDc
    have h2 : Continuous fun s => I * (k : ℂ) * P s ^ 2 := continuous_const.mul (hPc.pow 2)
    have h3 : ContinuousOn (fun s => (I * (k : ℂ) * P s ^ 2)⁻¹) (uIcc 0 x) :=
      h2.continuousOn.inv₀ fun s hs =>
        mul_ne_zero (mul_ne_zero I_ne_zero hk0) (pow_ne_zero 2 (hP0 s (hsx s hs)))
    refine (h1.continuousOn.mul h3).congr fun s _ => ?_
    simp only [G, div_eq_mul_inv, Pi.mul_apply]
  have hint : IntervalIntegrable (fun s => cexp (-A s) + G s) volume 0 x :=
    ((Complex.continuous_exp.comp hAc.neg).continuousOn.add hGc).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hFc hF' hint
  rw [intervalIntegral.integral_add (f := fun s => cexp (-A s)) (g := G)
    ((Complex.continuous_exp.comp hAc.neg).intervalIntegrable _ _) hGc.intervalIntegrable] at hFTC
  have hEq : ∫ s in (0:ℝ)..x, cexp (-A s) = (F x - F 0) - ∫ s in (0:ℝ)..x, G s := by
    rw [← hFTC]; ring
  -- bounds
  have hkpos : 0 < |k| := by linarith
  have hFb : ∀ s ∈ Icc (0:ℝ) 1, ‖F s‖ ≤ c1 / (2 * b * |k|) := fun s hs => by
    simp only [F, norm_neg, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    have hPp : 0 < ‖P s‖ := lt_of_lt_of_le (by linarith) (hPn s hs)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := norm_exp_negAp M Mt hM hMt h0 hs hk
    have h2 := hPn s hs
    have : ‖cexp (-A s)‖ * (2 * b * |k|) ≤ c1 * (|k| * ‖P s‖) := by
      calc ‖cexp (-A s)‖ * (2 * b * |k|) ≤ c1 * (2 * b * |k|) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ c1 * (|k| * ‖P s‖) := by
            apply mul_le_mul_of_nonneg_left _ hc1; nlinarith
    exact this
  have hGb : ∀ s ∈ uIcc (0:ℝ) x, ‖G s‖ ≤ c1 * c2 / (2 * b ^ 2 * |k|) := fun s hs => by
    have hsI := hsx s hs
    simp only [G, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_pow]
    have h1 := norm_exp_negAp M Mt hM hMt h0 hsI hk
    have h2 := hPn s hsI
    have h3 := hDn s hsI
    have hPp : 0 < ‖P s‖ := lt_of_lt_of_le (by linarith) (hPn s hsI)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hP2 : 4 * b ^ 2 ≤ ‖P s‖ ^ 2 := by nlinarith
    calc ‖cexp (-A s)‖ * ‖Dp M Mt s k‖ * (2 * b ^ 2 * |k|) ≤ c1 * (2 * c2) * (2 * b ^ 2 * |k|) := by
          gcongr
      _ = c1 * c2 * (|k| * (4 * b ^ 2)) := by ring
      _ ≤ c1 * c2 * (|k| * ‖P s‖ ^ 2) := by gcongr
  have hGint : ‖∫ s in (0:ℝ)..x, G s‖ ≤ c1 * c2 / (2 * b ^ 2 * |k|) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (C := c1 * c2 / (2 * b ^ 2 * |k|))
      (fun s hs => hGb s (uIoc_subset_uIcc hs)) (f := G) (a := 0) (b := x)
    rw [sub_zero, abs_of_nonneg hx.1] at this
    have : 0 ≤ c1 * c2 / (2 * b ^ 2 * |k|) := by positivity
    nlinarith [hx.2]
  calc ‖∫ s in (0:ℝ)..x, cexp (-Ap M Mt 0 s k)‖ = ‖(F x - F 0) - ∫ s in (0:ℝ)..x, G s‖ := by
        rw [← hEq]
    _ ≤ ‖F x‖ + ‖F 0‖ + ‖∫ s in (0:ℝ)..x, G s‖ := by
        refine (norm_sub_le _ _).trans ?_; gcongr; exact norm_sub_le _ _
    _ ≤ c1 / (2 * b * |k|) + c1 / (2 * b * |k|) + c1 * c2 / (2 * b ^ 2 * |k|) := by
        gcongr
        · exact hFb x hx
        · exact hFb 0 h0
    _ ≤ Cosc b c1 c2 * (1 / |k|) := by
        unfold Cosc
        rw [show c1 / (2 * b * |k|) + c1 / (2 * b * |k|) + c1 * c2 / (2 * b ^ 2 * |k|) =
          (c1 / b + c1 * c2 / (2 * b ^ 2)) * (1 / |k|) by field_simp; ring]
        gcongr
        linarith

/-! ### Lemma 3.6: the kernel is bounded -/

lemma norm_exp_sub_one_le' (z : ℂ) : ‖cexp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => cexp (t * z)) (z * cexp (t * z)) t := fun t => by
    have := ((hasDerivAt_id (t : ℂ)).mul_const z).cexp.comp_ofReal (z := t)
    simpa [mul_comm] using this
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => hd t)
    ((continuous_const.mul (Complex.continuous_exp.comp (continuous_ofReal.mul continuous_const))).intervalIntegrable _ _)
  simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, Complex.exp_zero] at hft
  rw [← hft]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := ‖z‖ * Real.exp ‖z‖)
    (f := fun t : ℝ => z * cexp (t * z)) (fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht
      rw [norm_mul, Complex.norm_exp]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Real.exp_le_exp.2
      have h1 : (t * z).re = t * z.re := by simp
      rw [h1]
      have h2 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
      have h3 : t * z.re ≤ |t * z.re| := le_abs_self _
      rw [abs_mul, abs_of_pos ht.1] at h3
      nlinarith [ht.2, abs_nonneg z.re])
  simpa using this

/-- the symmetry of the truncated system under `k ↦ -k` (hypothesis) -/
structure Symm (M : TS k0) : Prop where
  p : ∀ x ∈ Icc (0:ℝ) 1, ∀ k, M.p x (-k) = (starRingEnd ℂ) (M.p x k)
  pm : ∀ x ∈ Icc (0:ℝ) 1, ∀ k, M.pm x (-k) = (starRingEnd ℂ) (M.pm x k)

/-- Proposition 2.1 (d) combined with Proposition 2.4, for the truncated impedances:
`|p₋ - conj p₊| ≤ c₅ (k^{-m} + k₀^{1-m})` for `1 ≤ k ≤ k₀` (hypothesis) -/
def Close (M : TS k0) (m : ℕ) (c5 : ℝ) : Prop :=
  ∀ x ∈ Icc (0:ℝ) 1, ∀ k : ℝ, 1 ≤ k → k ≤ k0 →
    ‖M.pm x k - (starRingEnd ℂ) (M.p x k)‖ ≤ c5 * (1 / k ^ m + 1 / k0 ^ (m - 1))

lemma iconj (f : ℝ → ℂ) (a b : ℝ) :
    ∫ x in a..b, (starRingEnd ℂ) (f x) = (starRingEnd ℂ) (∫ x in a..b, f x) := by
  simp only [intervalIntegral, integral_conj, map_sub]

lemma Ap_neg (hS : Symm M) (hSt : Symm Mt) {t s : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (k : ℝ) : Ap M Mt t s (-k) = (starRingEnd ℂ) (Ap M Mt t s k) := by
  unfold Ap
  have hin : ∀ τ ∈ uIcc t s, τ ∈ Icc (0:ℝ) 1 := fun τ hτ =>
    ⟨le_trans (le_min ht.1 hs.1) hτ.1, le_trans hτ.2 (max_le ht.2 hs.2)⟩
  rw [intervalIntegral.integral_congr (g := fun τ => (starRingEnd ℂ) (M.p τ k + Mt.p τ k))
    (fun τ hτ => by simp only [hS.p τ (hin τ hτ), hSt.p τ (hin τ hτ), map_add]),
    iconj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ofReal_neg]
  ring

lemma Am_neg (hS : Symm M) (hSt : Symm Mt) {t s : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (k : ℝ) : Am M Mt t s (-k) = (starRingEnd ℂ) (Am M Mt t s k) := by
  unfold Am
  have hin : ∀ τ ∈ uIcc t s, τ ∈ Icc (0:ℝ) 1 := fun τ hτ =>
    ⟨le_trans (le_min ht.1 hs.1) hτ.1, le_trans hτ.2 (max_le ht.2 hs.2)⟩
  rw [intervalIntegral.integral_congr (g := fun τ => (starRingEnd ℂ) (M.pm τ k + Mt.pm τ k))
    (fun τ hτ => by simp only [hS.pm τ (hin τ hτ), hSt.pm τ (hin τ hτ), map_add]),
    iconj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ofReal_neg]
  ring

lemma pow_bounds {k k0 : ℝ} {m : ℕ} (hm : 4 ≤ m) (hk : 1 ≤ k) (hkk : k ≤ k0) :
    k ^ 2 * (1 / k ^ m) ≤ 1 / k ^ 2 ∧ k ^ 2 * (1 / k0 ^ (m - 1)) ≤ k ^ 2 / k0 ^ 3 ∧
      k * (1 / k ^ m) ≤ 1 ∧ k * (1 / k0 ^ (m - 1)) ≤ 1 := by
  have hk0 : 1 ≤ k0 := hk.trans hkk
  have h1 : k ^ 4 ≤ k ^ m := pow_le_pow_right₀ hk hm
  have h2 : k0 ^ 3 ≤ k0 ^ (m - 1) := pow_le_pow_right₀ hk0 (by omega)
  have h3 : k ^ 1 ≤ k ^ m := pow_le_pow_right₀ hk (by omega)
  have h4 : k0 ^ 1 ≤ k0 ^ (m - 1) := pow_le_pow_right₀ hk0 (by omega)
  have hkp : 0 < k := by linarith
  have hk0p : 0 < k0 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [pow_pos hkp 2]
  · rw [mul_one_div]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) h2
  · rw [mul_one_div, div_le_one (by positivity)]; simpa using h3
  · rw [mul_one_div, div_le_one (by positivity)]; simp at h4; linarith

lemma cont_aux {k0 : ℝ} (hk0 : 1 ≤ k0) :
    ContinuousOn (fun k : ℝ => 1 / k ^ 2 + k ^ 2 / k0 ^ 3) (uIcc 1 k0) := by
  have h1 : ContinuousOn (fun k : ℝ => 1 / k ^ 2) (uIcc 1 k0) := fun k hk => by
    rw [uIcc_of_le hk0] at hk
    have : k ^ 2 ≠ 0 := by have : 0 < k := by linarith [hk.1]
                           positivity
    exact (continuousAt_const.div (continuous_pow 2).continuousAt this).continuousWithinAt
  have h2 : Continuous (fun k : ℝ => k ^ 2 / k0 ^ 3) := (continuous_pow 2).div_const _
  exact h1.add h2.continuousOn

lemma int_bound_aux {k0 : ℝ} (hk0 : 1 ≤ k0) :
    ∫ k in (1:ℝ)..k0, (1 / k ^ 2 + k ^ 2 / k0 ^ 3) ≤ 4 / 3 := by
  have hk0p : 0 < k0 := by linarith
  have hd : ∀ k ∈ uIcc (1:ℝ) k0, HasDerivAt (fun k => -(1 / k) + k ^ 3 / (3 * k0 ^ 3))
      (1 / k ^ 2 + k ^ 2 / k0 ^ 3) k := fun k hk => by
    rw [uIcc_of_le hk0] at hk
    have hk' : k ≠ 0 := by linarith [hk.1]
    have h1 : HasDerivAt (fun k : ℝ => (k ^ 1)⁻¹) (-(↑1 * k ^ (1 - 1)) / (k ^ 1) ^ 2) k :=
      (hasDerivAt_pow 1 k).inv (by simpa using hk')
    have h2 : HasDerivAt (fun k : ℝ => k ^ 3 / (3 * k0 ^ 3)) (↑3 * k ^ (3 - 1) / (3 * k0 ^ 3)) k :=
      (hasDerivAt_pow 3 k).div_const _
    have := h1.neg.add h2
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => by simp [one_div])
    field_simp; ring
  have hc : ContinuousOn (fun k : ℝ => 1 / k ^ 2 + k ^ 2 / k0 ^ 3) (uIcc 1 k0) := cont_aux hk0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  have : 0 < 1 / k0 := by positivity
  have : 0 < 1 / (3 * k0 ^ 3) := by positivity
  have e1 : k0 ^ 3 / (3 * k0 ^ 3) = 1 / 3 := by field_simp
  simp only [one_pow, div_one]
  rw [e1]
  linarith

/-- the constant of Lemma 3.6 -/
noncomputable def CK (c1 c5 : ℝ) : ℝ := 4 * c1 + 4 * c1 * c5 * Real.exp (4 * c5) * (4 / 3)

/-- **Lemma 3.6**: `|K(s,t)| ≤ C` -/
theorem kernel_bound {b B c1 c2 c5 : ℝ} {m : ℕ} (hM : ChenBd M b B c1 c2) (hMt : ChenBd Mt b B c1 c2)
    (hS : Symm M) (hSt : Symm Mt) (hC : Close M m c5) (hCt : Close Mt m c5) (hm : 4 ≤ m)
    (hk0 : 1 ≤ k0) (hc5 : 0 ≤ c5) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖Kker M Mt s t‖ ≤ CK c1 c5 := by
  set f : ℝ → ℂ := fun k => cexp (-Ap M Mt t s k) + cexp (Am M Mt t s k)
  have hfc : Continuous f :=
    (Complex.continuous_exp.comp (cont_Ap_comp M Mt continuous_const continuous_const continuous_id).neg).add
      (Complex.continuous_exp.comp (cont_Am_comp M Mt continuous_const continuous_const continuous_id))
  have hgc : Continuous fun k : ℝ => (k : ℂ) * f k := (continuous_ofReal).mul hfc
  have hkin : ∀ k ∈ Icc (0:ℝ) k0, k ∈ Icc (-k0) k0 := fun k hk => ⟨by linarith [hk.1], hk.2⟩
  have hkin' : ∀ k ∈ Icc (0:ℝ) k0, -k ∈ Icc (-k0) k0 := fun k hk => ⟨by linarith [hk.2], by linarith [hk.1]⟩
  have hc1 : 0 ≤ c1 := le_trans (norm_nonneg _) (norm_exp_negAp M Mt hM hMt ht hs (k := 0) ⟨by linarith, by linarith⟩)
  have hfn : ∀ k ∈ Icc (-k0) k0, ‖f k‖ ≤ 2 * c1 := fun k hk => by
    refine (norm_add_le _ _).trans ?_
    linarith [norm_exp_negAp M Mt hM hMt ht hs hk, norm_exp_Am M Mt hM hMt ht hs hk]
  -- symmetry: `f(-k) = conj f(k)`
  have hfneg : ∀ k, f (-k) = (starRingEnd ℂ) (f k) := fun k => by
    simp only [f, Ap_neg M Mt hS hSt ht hs, Am_neg M Mt hS hSt ht hs, map_add, ← Complex.exp_conj,
      map_neg]
  -- fold to `(0,k₀)`
  have hfold : Kker M Mt s t = ∫ k in (0:ℝ)..k0, (k : ℂ) * (f k - (starRingEnd ℂ) (f k)) := by
    unfold Kker
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hgc.intervalIntegrable (μ := volume) (-k0) 0)
      (hgc.intervalIntegrable (μ := volume) 0 k0)
    have h2 := intervalIntegral.integral_comp_neg (a := 0) (b := k0) (fun k : ℝ => (k : ℂ) * f k)
    simp only [neg_zero] at h2
    change ∫ k in -k0..k0, (k : ℂ) * f k = _
    rw [← h1, ← h2, ← intervalIntegral.integral_add (f := fun x : ℝ => ((-x : ℝ) : ℂ) * f (-x)) (g := fun x : ℝ => (x : ℂ) * f x) ((hgc.comp continuous_neg).intervalIntegrable (μ := volume) _ _)
      (hgc.intervalIntegrable (μ := volume) _ _)]
    refine intervalIntegral.integral_congr fun k _ => ?_
    simp only [Function.comp, hfneg, ofReal_neg]
    ring
  rw [hfold]
  set h : ℝ → ℂ := fun k => (k : ℂ) * (f k - (starRingEnd ℂ) (f k))
  have hhc : Continuous h := continuous_ofReal.mul (hfc.sub (continuous_conj.comp hfc))
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1) (hhc.intervalIntegrable (μ := volume) _ _)
    (hhc.intervalIntegrable (μ := volume) _ _)]
  -- `[0,1]`
  have hA : ‖∫ k in (0:ℝ)..1, h k‖ ≤ 4 * c1 := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := 4 * c1)
      (f := h) (fun k hk => by
        rw [uIoc_of_le zero_le_one] at hk
        have hkI : k ∈ Icc (-k0) k0 := ⟨by linarith [hk.1], by linarith [hk.2]⟩
        simp only [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk.1]
        have e1 : ‖f k - (starRingEnd ℂ) (f k)‖ ≤ 4 * c1 := by
          refine (norm_sub_le _ _).trans ?_
          rw [Complex.norm_conj]; linarith [hfn k hkI]
        nlinarith [hk.2, norm_nonneg (f k - (starRingEnd ℂ) (f k))])
    simpa using this
  -- `[1,k₀]`
  set C := 4 * c1 * c5 * Real.exp (4 * c5)
  have hpt : ∀ k ∈ Icc (1:ℝ) k0, ‖h k‖ ≤ C * (1 / k ^ 2 + k ^ 2 / k0 ^ 3) := by
    intro k hk
    have hk1 : 1 ≤ k := hk.1
    have hkI : k ∈ Icc (-k0) k0 := ⟨by linarith, hk.2⟩
    have hkp : 0 < k := by linarith
    set w := cexp (-Ap M Mt t s k)
    have hw : ‖w‖ ≤ c1 := norm_exp_negAp M Mt hM hMt ht hs hkI
    set z : ℂ := I * k * ∫ τ in t..s, ((M.pm τ k - (starRingEnd ℂ) (M.p τ k)) +
      (Mt.pm τ k - (starRingEnd ℂ) (Mt.p τ k)))
    have hin : ∀ τ ∈ uIcc t s, τ ∈ Icc (0:ℝ) 1 := fun τ hτ =>
      ⟨le_trans (le_min ht.1 hs.1) hτ.1, le_trans hτ.2 (max_le ht.2 hs.2)⟩
    have hci : ∀ (N : TS k0), IntervalIntegrable (fun τ => N.p τ k) volume t s := fun N =>
      (N.cp.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    have hcim : ∀ (N : TS k0), IntervalIntegrable (fun τ => N.pm τ k) volume t s := fun N =>
      (N.cpm.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    have hcic : ∀ (N : TS k0), IntervalIntegrable (fun τ => (starRingEnd ℂ) (N.p τ k)) volume t s :=
      fun N => (continuous_conj.comp (N.cp.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
    have hAm : cexp (Am M Mt t s k) = (starRingEnd ℂ) w * cexp z := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [Ap, Am, z, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [← iconj, intervalIntegral.integral_add ((hcim M).sub (hcic M)) ((hcim Mt).sub (hcic Mt)),
        intervalIntegral.integral_sub (hcim M) (hcic M), intervalIntegral.integral_sub (hcim Mt) (hcic Mt),
        intervalIntegral.integral_add (hcim M) (hcim Mt)]
      simp only [map_add]
      rw [iconj, iconj, intervalIntegral.integral_add (hcic M) (hcic Mt), iconj, iconj]
      ring
    have hz : ‖z‖ ≤ k * (2 * c5 * (1 / k ^ m + 1 / k0 ^ (m - 1))) := by
      simp only [z, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hkp]
      apply mul_le_mul_of_nonneg_left _ hkp.le
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := s)
        (C := 2 * c5 * (1 / k ^ m + 1 / k0 ^ (m - 1)))
        (f := fun τ => (M.pm τ k - (starRingEnd ℂ) (M.p τ k)) + (Mt.pm τ k - (starRingEnd ℂ) (Mt.p τ k)))
        (fun τ hτ => by
          have hτI := hin τ (uIoc_subset_uIcc hτ)
          refine (norm_add_le _ _).trans ?_
          linarith [hC τ hτI k hk1 hk.2, hCt τ hτI k hk1 hk.2])
      refine this.trans ?_
      have hst : |s - t| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
      have : 0 ≤ 2 * c5 * (1 / k ^ m + 1 / k0 ^ (m - 1)) := by positivity
      nlinarith
    obtain ⟨pb1, pb2, pb3, pb4⟩ := pow_bounds hm hk1 hk.2
    have hz4 : ‖z‖ ≤ 4 * c5 := by nlinarith
    have hkz : k * ‖z‖ ≤ 2 * c5 * (1 / k ^ 2 + k ^ 2 / k0 ^ 3) := by
      have := mul_le_mul_of_nonneg_left hz hkp.le
      nlinarith
    have hez := norm_exp_sub_one_le' z
    have hexp : Real.exp ‖z‖ ≤ Real.exp (4 * c5) := Real.exp_le_exp.2 hz4
    have hdiff : f k - (starRingEnd ℂ) (f k) =
        (starRingEnd ℂ) w * (cexp z - 1) - w * ((starRingEnd ℂ) (cexp z) - 1) := by
      simp only [f]; rw [hAm]; simp only [map_add, map_mul, Complex.conj_conj]; ring
    have hn : ‖f k - (starRingEnd ℂ) (f k)‖ ≤ 2 * c1 * (‖z‖ * Real.exp (4 * c5)) := by
      rw [hdiff]
      have e2 : ‖(starRingEnd ℂ) (cexp z) - 1‖ = ‖cexp z - 1‖ := by
        rw [← Complex.norm_conj, map_sub, Complex.conj_conj, map_one]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_conj, e2]
      have : ‖cexp z - 1‖ ≤ ‖z‖ * Real.exp (4 * c5) :=
        hez.trans (mul_le_mul_of_nonneg_left hexp (norm_nonneg _))
      nlinarith [norm_nonneg w, norm_nonneg (cexp z - 1)]
    simp only [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hkp]
    have hE0 : 0 < Real.exp (4 * c5) := Real.exp_pos _
    calc k * ‖f k - (starRingEnd ℂ) (f k)‖ ≤ k * (2 * c1 * (‖z‖ * Real.exp (4 * c5))) :=
          mul_le_mul_of_nonneg_left hn hkp.le
      _ = 2 * c1 * Real.exp (4 * c5) * (k * ‖z‖) := by ring
      _ ≤ 2 * c1 * Real.exp (4 * c5) * (2 * c5 * (1 / k ^ 2 + k ^ 2 / k0 ^ 3)) := by gcongr
      _ = C * (1 / k ^ 2 + k ^ 2 / k0 ^ 3) := by simp only [C]; ring
  have hB : ‖∫ k in (1:ℝ)..k0, h k‖ ≤ C * (4 / 3) := by
    have hk0p : 0 < k0 := by linarith
    have hgi : IntervalIntegrable (fun k : ℝ => C * (1 / k ^ 2 + k ^ 2 / k0 ^ 3)) volume 1 k0 := by
      exact (continuousOn_const.mul (cont_aux hk0)).intervalIntegrable
    refine (intervalIntegral.norm_integral_le_of_norm_le hk0 (Eventually.of_forall fun k hk =>
      hpt k ⟨hk.1.le, hk.2⟩) hgi).trans ?_
    rw [intervalIntegral.integral_const_mul]
    have hC0 : 0 ≤ C := by simp only [C]; positivity
    exact mul_le_mul_of_nonneg_left (int_bound_aux hk0) hC0
  calc ‖(∫ k in (0:ℝ)..1, h k) + ∫ k in (1:ℝ)..k0, h k‖
      ≤ ‖∫ k in (0:ℝ)..1, h k‖ + ‖∫ k in (1:ℝ)..k0, h k‖ := norm_add_le _ _
    _ ≤ 4 * c1 + C * (4 / 3) := add_le_add hA hB
    _ = CK c1 c5 := by simp only [CK, C]

/-- integral Gronwall inequality on `[0,1]` -/
theorem gronwall01 {φ : ℝ → ℝ} (hφ : Continuous φ) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h : ∀ x ∈ Icc (0:ℝ) 1, φ x ≤ α + β * ∫ t in (0:ℝ)..x, φ t) :
    ∀ x ∈ Icc (0:ℝ) 1, φ x ≤ α * Real.exp (β * x) := by
  set Φ : ℝ → ℝ := fun x => ∫ t in (0:ℝ)..x, φ t
  have hΦ : ∀ x, HasDerivAt Φ (φ x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable _ _)
      hφ.aestronglyMeasurable.stronglyMeasurableAtFilter hφ.continuousAt
  set G : ℝ → ℝ := fun x => (α + β * Φ x) * Real.exp (-(β * x))
  have hG : ∀ x, HasDerivAt G (β * φ x * Real.exp (-(β * x)) +
      (α + β * Φ x) * (Real.exp (-(β * x)) * (-(β * 1)))) x := fun x => by
    have h1 := ((hΦ x).const_mul β).const_add α
    have h2 := (((hasDerivAt_id x).const_mul β).neg).exp
    convert h1.mul h2 using 1 <;> first | rfl | simp [id]
  have hanti : AntitoneOn G (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun x _ => (hG x).continuousAt.continuousWithinAt)
      (fun x _ => (hG x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hG x).deriv]
    have hx' := h x (Ioo_subset_Icc_self hx)
    have he := Real.exp_pos (-(β * x))
    have : β * φ x ≤ β * (α + β * Φ x) := mul_le_mul_of_nonneg_left hx' hβ
    nlinarith
  intro x hx
  have hGx : G x ≤ G 0 := hanti ⟨le_rfl, zero_le_one⟩ hx hx.1
  simp only [G, Φ, intervalIntegral.integral_same, mul_zero, add_zero, neg_zero, Real.exp_zero,
    mul_one] at hGx
  have he := Real.exp_pos (β * x)
  have : α + β * Φ x ≤ α * Real.exp (β * x) := by
    have e : Real.exp (-(β * x)) * Real.exp (β * x) = 1 := by rw [← Real.exp_add]; simp
    calc α + β * Φ x = (α + β * Φ x) * Real.exp (-(β * x)) * Real.exp (β * x) := by
          rw [mul_assoc, e, mul_one]
      _ ≤ α * Real.exp (β * x) := mul_le_mul_of_nonneg_right hGx he.le
  exact (h x hx).trans this

/-- `|a - b| ≤ n |log a - log b|` for `0 < a, b ≤ n` -/
lemma abs_sub_le_log {a b n : ℝ} (ha : 0 < a) (hb : 0 < b) (han : a ≤ n) (hbn : b ≤ n) :
    |a - b| ≤ n * |Real.log a - Real.log b| := by
  rcases le_total b a with h | h
  · have := Real.one_sub_inv_le_log_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne', inv_div] at this
    have h1 : a - b ≤ a * (Real.log a - Real.log b) := by
      have : a * (1 - b / a) = a - b := by field_simp
      nlinarith
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [Real.log_le_log hb h])]
    nlinarith [Real.log_le_log hb h]
  · have := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne', inv_div] at this
    have h1 : b - a ≤ b * (Real.log b - Real.log a) := by
      have : b * (1 - a / b) = b - a := by field_simp
      nlinarith
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith [Real.log_le_log ha h])]
    nlinarith [Real.log_le_log ha h]

/-- folding an even integrand -/
lemma int_even {g : ℝ → ℝ} (hg : Continuous g) (he : ∀ k, g (-k) = g k) (a : ℝ) :
    ∫ k in -a..a, g k = 2 * ∫ k in (0:ℝ)..a, g k := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hg.intervalIntegrable (μ := volume) _ _)
    (hg.intervalIntegrable (μ := volume) _ _)]
  have h2 := intervalIntegral.integral_comp_neg (a := 0) (b := a) g
  simp only [neg_zero, he] at h2
  rw [← h2]; ring

/-- `N_{k₀}(ε) = ∫₀^{k₀} |ε(k)| min(1, 1/k) dk` -/
noncomputable def Nk (e : ℝ → ℂ) (k0 : ℝ) : ℝ := ∫ k in (0:ℝ)..k0, ‖e k‖ * (1 / max 1 |k|)

lemma cont_w : Continuous fun k : ℝ => 1 / max 1 |k| :=
  continuous_const.div ((continuous_const (y := (1:ℝ))).max continuous_abs) fun k =>
    (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'

lemma eps_symm (hS : Symm M) (hSt : Symm Mt) (k : ℝ) :
    eps M Mt (-k) = (starRingEnd ℂ) (eps M Mt k) := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  simp only [eps, ← M.init, ← Mt.init, hS.p 0 h0, hSt.p 0 h0, map_sub]

/-- the data term: `|E(x)| ≤ 2 C N_{k₀}(ε)` -/
theorem data_bound {b B c1 c2 : ℝ} (hM : ChenBd M b B c1 c2) (hMt : ChenBd Mt b B c1 c2)
    (hS : Symm M) (hSt : Symm Mt) (hb : 0 < b) (hc2 : 0 ≤ c2) (hk0 : 0 ≤ k0)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖Edata M Mt x‖ ≤ 2 * (Cosc b c1 c2 * Nk (eps M Mt) k0) := by
  set g : ℝ → ℝ := fun k => Cosc b c1 c2 * (‖eps M Mt k‖ * (1 / max 1 |k|))
  have hgc : Continuous g := continuous_const.mul ((cont_eps M Mt).norm.mul cont_w)
  have hge : ∀ k, g (-k) = g k := fun k => by
    simp only [g, eps_symm M Mt hS hSt, Complex.norm_conj, abs_neg]
  have h1 : ‖Edata M Mt x‖ ≤ ∫ k in -k0..k0, g k := by
    unfold Edata
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Eventually.of_forall fun k hk => ?_) (hgc.intervalIntegrable _ _)
    have hkI : k ∈ Icc (-k0) k0 := ⟨hk.1.le, hk.2⟩
    rw [norm_mul]
    have := osc_bound M Mt hM hMt hb hc2 hx hkI
    simp only [g]
    nlinarith [norm_nonneg (eps M Mt k)]
  rw [int_even hgc hge, intervalIntegral.integral_const_mul] at h1
  exact h1

/-- the kernel term of the representation formula -/
theorem kterm_bound {b B c1 c2 c5 : ℝ} {m : ℕ} (hM : ChenBd M b B c1 c2) (hMt : ChenBd Mt b B c1 c2)
    (hS : Symm M) (hSt : Symm Mt) (hC : Close M m c5) (hCt : Close Mt m c5) (hm : 4 ≤ m)
    (hk0 : 1 ≤ k0) (hc5 : 0 ≤ c5) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖∫ s in (0:ℝ)..x, ∫ t in (0:ℝ)..s, (qh M Mt t : ℂ) * Kker M Mt s t‖ ≤
      CK c1 c5 * ∫ t in (0:ℝ)..x, |qh M Mt t| := by
  have hqc : Continuous fun t => |qh M Mt t| := (cont_qh M Mt).abs
  have hCK : 0 ≤ CK c1 c5 := le_trans (norm_nonneg _)
    (kernel_bound M Mt hM hMt hS hSt hC hCt hm hk0 hc5 (s := 0) (t := 0) ⟨le_rfl, zero_le_one⟩
      ⟨le_rfl, zero_le_one⟩)
  have hI0 : 0 ≤ ∫ t in (0:ℝ)..x, |qh M Mt t| :=
    intervalIntegral.integral_nonneg hx.1 fun t _ => abs_nonneg _
  have hin : ∀ s ∈ uIoc (0:ℝ) x, ‖∫ t in (0:ℝ)..s, (qh M Mt t : ℂ) * Kker M Mt s t‖ ≤
      CK c1 c5 * ∫ t in (0:ℝ)..x, |qh M Mt t| := by
    intro s hs
    rw [uIoc_of_le hx.1] at hs
    have hs1 : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le, hs.2.trans hx.2⟩
    have hgi : IntervalIntegrable (fun t => |qh M Mt t| * CK c1 c5) volume 0 s :=
      (hqc.mul continuous_const).intervalIntegrable _ _
    have hpt : ∀ᵐ t ∂volume, t ∈ Ioc (0:ℝ) s →
        ‖(qh M Mt t : ℂ) * Kker M Mt s t‖ ≤ |qh M Mt t| * CK c1 c5 := by
      refine ae_of_all _ fun t ht => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (kernel_bound M Mt hM hMt hS hSt hC hCt hm hk0 hc5 hs1
        ⟨ht.1.le, ht.2.trans hs1.2⟩) (abs_nonneg _)
    refine (intervalIntegral.norm_integral_le_of_norm_le hs.1.le hpt hgi).trans ?_
    · rw [intervalIntegral.integral_mul_const, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ hCK
      exact intervalIntegral.integral_mono_interval (f := fun t => |qh M Mt t|) le_rfl hs.1.le hs.2
        (ae_of_all _ fun t => abs_nonneg (qh M Mt t)) (hqc.intervalIntegrable _ _)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hin).trans ?_
  have : |x - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg hx.1]; exact hx.2
  have h0 : 0 ≤ CK c1 c5 * ∫ t in (0:ℝ)..x, |qh M Mt t| := mul_nonneg hCK hI0
  nlinarith

/-- the stability constant `Λ` -/
noncomputable def Lam (b c1 c2 c5 n2 : ℝ) : ℝ :=
  n2 * (2 / π) * (2 * Cosc b c1 c2) * Real.exp (n2 * (2 / π) * CK c1 c5)

/-- **Theorem 3.1**: `‖q_{k₀} - q̃_{k₀}‖_∞ ≤ Λ N_{k₀}(ε)` -/
theorem thm_stab {b B c1 c2 c5 n2 : ℝ} {m : ℕ} (hM : ChenBd M b B c1 c2) (hMt : ChenBd Mt b B c1 c2)
    (hS : Symm M) (hSt : Symm Mt) (hC : Close M m c5) (hCt : Close Mt m c5) (hm : 4 ≤ m)
    (hk0 : 1 ≤ k0) (hc5 : 0 ≤ c5) (hb : 0 < b) (hc2 : 0 ≤ c2)
    (hn : ∀ x ∈ Icc (0:ℝ) 1, 1 + M.q x ≤ n2) (hnt : ∀ x ∈ Icc (0:ℝ) 1, 1 + Mt.q x ≤ n2) :
    ∀ x ∈ Icc (0:ℝ) 1, |M.q x - Mt.q x| ≤ Lam b c1 c2 c5 n2 * Nk (eps M Mt) k0 := by
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hn2 : 0 ≤ n2 := ((M.pos 0 h01).le).trans (hn 0 h01)
  have hc1 : 0 ≤ c1 := le_trans (norm_nonneg _)
    (norm_exp_negAp M Mt hM hMt h01 h01 (k := 0) ⟨by linarith, by linarith⟩)
  have hCo : 0 ≤ Cosc b c1 c2 := by unfold Cosc; positivity
  have hCK : 0 ≤ CK c1 c5 := by unfold CK; positivity
  have hN : 0 ≤ Nk (eps M Mt) k0 :=
    intervalIntegral.integral_nonneg (by linarith) fun k _ => by positivity
  have hpi : (0:ℝ) < 2 / π := by positivity
  set α := n2 * (2 / π) * (2 * (Cosc b c1 c2 * Nk (eps M Mt) k0))
  set β := n2 * (2 / π) * CK c1 c5
  have key : ∀ x ∈ Icc (0:ℝ) 1, |qh M Mt x| ≤ α + β * ∫ t in (0:ℝ)..x, |qh M Mt t| := by
    intro x hx
    have hr := congrArg norm (rep M Mt hx)
    rw [Complex.norm_real, Real.norm_eq_abs] at hr
    have e1 : ‖(2:ℂ) / (π:ℂ)‖ = 2 / π := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]; simp
    have e2 : ‖(2:ℂ) * I / (π:ℂ)‖ = 2 / π := by
      rw [norm_div, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]; simp
    have hlog : |Real.log (1 + M.q x) - Real.log (1 + Mt.q x)| ≤
        2 / π * (2 * (Cosc b c1 c2 * Nk (eps M Mt) k0)) +
          2 / π * (CK c1 c5 * ∫ t in (0:ℝ)..x, |qh M Mt t|) := by
      rw [hr]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, e1, e2]
      exact add_le_add (mul_le_mul_of_nonneg_left (data_bound M Mt hM hMt hS hSt hb hc2 (by linarith) hx) hpi.le)
        (mul_le_mul_of_nonneg_left (kterm_bound M Mt hM hMt hS hSt hC hCt hm hk0 hc5 hx) hpi.le)
    have hq := abs_sub_le_log (M.pos x hx) (Mt.pos x hx) (hn x hx) (hnt x hx)
    have e3 : (1 + M.q x) - (1 + Mt.q x) = qh M Mt x := by simp [qh]
    rw [e3] at hq
    calc |qh M Mt x| ≤ n2 * |Real.log (1 + M.q x) - Real.log (1 + Mt.q x)| := hq
      _ ≤ n2 * (2 / π * (2 * (Cosc b c1 c2 * Nk (eps M Mt) k0)) +
          2 / π * (CK c1 c5 * ∫ t in (0:ℝ)..x, |qh M Mt t|)) := mul_le_mul_of_nonneg_left hlog hn2
      _ = α + β * ∫ t in (0:ℝ)..x, |qh M Mt t| := by simp only [α, β]; ring
  have hα : 0 ≤ α := by positivity
  have hβ : 0 ≤ β := by positivity
  intro x hx
  have := gronwall01 (cont_qh M Mt).abs hα hβ key x hx
  have hexp : Real.exp (β * x) ≤ Real.exp β := Real.exp_le_exp.2 (by nlinarith [hx.2, hx.1])
  calc |M.q x - Mt.q x| = |qh M Mt x| := rfl
    _ ≤ α * Real.exp (β * x) := this
    _ ≤ α * Real.exp β := mul_le_mul_of_nonneg_left hexp hα
    _ = Lam b c1 c2 c5 n2 * Nk (eps M Mt) k0 := by simp only [α, β, Lam]; ring

/-- **Corollary 3.2** (with Proposition 2.4 as hypothesis on the true media `qT, qTt`) -/
theorem cor_bias {b B c1 c2 c5 n2 c4 : ℝ} {m : ℕ} (hM : ChenBd M b B c1 c2) (hMt : ChenBd Mt b B c1 c2)
    (hS : Symm M) (hSt : Symm Mt) (hC : Close M m c5) (hCt : Close Mt m c5) (hm : 4 ≤ m)
    (hk0 : 1 ≤ k0) (hc5 : 0 ≤ c5) (hb : 0 < b) (hc2 : 0 ≤ c2)
    (hn : ∀ x ∈ Icc (0:ℝ) 1, 1 + M.q x ≤ n2) (hnt : ∀ x ∈ Icc (0:ℝ) 1, 1 + Mt.q x ≤ n2)
    {qT qTt : ℝ → ℝ} (hT : ∀ x ∈ Icc (0:ℝ) 1, |qT x - M.q x| ≤ c4 * k0 ^ ((1:ℝ) - m))
    (hTt : ∀ x ∈ Icc (0:ℝ) 1, |qTt x - Mt.q x| ≤ c4 * k0 ^ ((1:ℝ) - m)) :
    ∀ x ∈ Icc (0:ℝ) 1, |qT x - qTt x| ≤
      Lam b c1 c2 c5 n2 * Nk (eps M Mt) k0 + 2 * c4 * k0 ^ ((1:ℝ) - m) := by
  intro x hx
  have h := thm_stab M Mt hM hMt hS hSt hC hCt hm hk0 hc5 hb hc2 hn hnt x hx
  have e : qT x - qTt x = (qT x - M.q x) + (M.q x - Mt.q x) - (qTt x - Mt.q x) := by ring
  rw [e]
  have := abs_sub (qT x - M.q x + (M.q x - Mt.q x)) (qTt x - Mt.q x)
  have := abs_add_le (qT x - M.q x) (M.q x - Mt.q x)
  linarith [hT x hx, hTt x hx]

/-- `N_{k₀}(ε) ≤ ‖ε‖_∞ (1 + log k₀)` -/
lemma Nk_le {e : ℝ → ℂ} (he : Continuous e) {ε0 k0 : ℝ} (hk0 : 1 ≤ k0)
    (hb : ∀ k ∈ Icc (0:ℝ) k0, ‖e k‖ ≤ ε0) : Nk e k0 ≤ ε0 * (1 + Real.log k0) := by
  have hcw := cont_w
  have hI : IntervalIntegrable (fun k : ℝ => ε0 * (1 / max 1 |k|)) volume 0 k0 :=
    (continuous_const.mul hcw).intervalIntegrable _ _
  have h1 : Nk e k0 ≤ ∫ k in (0:ℝ)..k0, ε0 * (1 / max 1 |k|) := by
    refine intervalIntegral.integral_mono_on (by linarith) ((he.norm.mul hcw).intervalIntegrable _ _) hI
      fun k hk => mul_le_mul_of_nonneg_right (hb k hk) (by positivity)
  refine h1.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add_adjacent_intervals (b := 1) (hcw.intervalIntegrable _ _)
      (hcw.intervalIntegrable _ _)]
  have e1 : ∫ k in (0:ℝ)..1, 1 / max 1 |k| = 1 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) fun k hk => ?_]
    · simp
    · rw [uIcc_of_le zero_le_one] at hk
      simp [abs_of_nonneg hk.1, hk.2]
  have e2 : ∫ k in (1:ℝ)..k0, 1 / max 1 |k| = Real.log k0 := by
    rw [intervalIntegral.integral_congr (g := fun k => 1 / k) fun k hk => ?_]
    · rw [integral_one_div_of_pos one_pos (by linarith), div_one]
    · rw [uIcc_of_le hk0] at hk
      simp only [abs_of_nonneg (show (0:ℝ) ≤ k by linarith [hk.1]), max_eq_right hk.1]
  rw [e1, e2]

/-- **Corollary 3.3** (arithmetic part): from `‖q - q̃‖ ≤ Λ N_{k₀} + 2c₄k₀^{1-m}` for all
`k₀ ≥ k_Q` and `N_{k₀} ≤ ε₀(1 + log k₀)`, choosing `k₀ = ε₀^{-1/(m-1)}`. -/
theorem cor_global {D Λ c4 kQ ε0 : ℝ} {N : ℝ → ℝ} {m : ℕ} (hm : 2 ≤ m) (hkQ : 1 ≤ kQ)
    (hΛ : 0 ≤ Λ) (hc4 : 0 ≤ c4)
    (hD : ∀ k0, kQ ≤ k0 → D ≤ Λ * N k0 + 2 * c4 * k0 ^ ((1:ℝ) - m))
    (hN : ∀ k0, 1 ≤ k0 → N k0 ≤ ε0 * (1 + Real.log k0))
    (hε : 0 < ε0) (hε' : ε0 ≤ kQ ^ (-((m:ℝ) - 1))) :
    D ≤ (Λ + 2 * c4) * (ε0 * (1 + Real.log (1 / ε0))) := by
  have hm1 : (0:ℝ) < (m:ℝ) - 1 := by
    have : (2:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  set k0 := ε0 ^ (-(1 / ((m:ℝ) - 1)))
  have hkQp : 0 < kQ := by linarith
  have hk0Q : kQ ≤ k0 := by
    have h1 := Real.rpow_le_rpow_of_nonpos hε hε' (z := -(1 / ((m:ℝ) - 1)))
      (by have := one_div_pos.2 hm1; linarith)
    rwa [← Real.rpow_mul hkQp.le, show -((m:ℝ) - 1) * -(1 / ((m:ℝ) - 1)) = 1 by field_simp,
      Real.rpow_one] at h1
  have hk0 : 1 ≤ k0 := hkQ.trans hk0Q
  have hpow : k0 ^ ((1:ℝ) - m) = ε0 := by
    rw [← Real.rpow_mul hε.le, show -(1 / ((m:ℝ) - 1)) * (1 - m) = 1 by field_simp; ring,
      Real.rpow_one]
  have hlog : Real.log k0 = Real.log (1 / ε0) / ((m:ℝ) - 1) := by
    rw [Real.log_rpow hε, Real.log_div one_ne_zero hε.ne', Real.log_one]; ring
  have hε1 : ε0 ≤ 1 := hε'.trans (Real.rpow_le_one_of_one_le_of_nonpos hkQ (by linarith))
  have hL : 0 ≤ Real.log (1 / ε0) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hL' : Real.log k0 ≤ Real.log (1 / ε0) := by
    rw [hlog]
    have : (1:ℝ) ≤ (m:ℝ) - 1 := by
      have : (2:ℝ) ≤ m := by exact_mod_cast hm
      linarith
    exact div_le_self hL this
  have h1 := hD k0 hk0Q
  rw [hpow] at h1
  have h2 := mul_le_mul_of_nonneg_left (hN k0 hk0) hΛ
  have h3 : ε0 * (1 + Real.log k0) ≤ ε0 * (1 + Real.log (1 / ε0)) := by gcongr
  have h4 : ε0 ≤ ε0 * (1 + Real.log (1 / ε0)) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 hΛ, mul_le_mul_of_nonneg_left h4 hc4]

end PaperVerify.Bao
