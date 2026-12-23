import PaperVerify.BaoDatah
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Bao paper: the inputs of Proposition 3.7 from Chen's expansion (Proposition 2.1 (c))

From `p₊(x,k) = n(x) + i q'(x)/(4(1+q(x))k) + e₊`, `|e₊| ≤ c₃k⁻²` (for the truncated impedances,
which follows from Proposition 2.1 (c) and Proposition 2.4) we derive the leading-order form
`e^{-A₊(0,x;k)}/P(x,k) = a(x)e^{-ikσ(x)} + O(1/|k|)` with `a = (nñ)^{1/2}/(n+ñ) ≤ 1/2`,
`σ = T + T̃`, `σ' = n + ñ`.
-/

open MeasureTheory Set Filter Topology Complex intervalIntegral
open scoped Real

namespace PaperVerify.Bao

variable {k0 : ℝ}

/-- Chen's expansion (Proposition 2.1 (c)) for the truncated impedance `p₊` of `M`, relative to a
`C¹` medium `q` -/
structure ExpHyp (M : TS k0) (q q1 : ℝ → ℝ) (c3 Kq n1 : ℝ) : Prop where
  dq : ∀ x, HasDerivAt q (q1 x) x
  cq1 : Continuous q1
  q0 : q 0 = 0
  low : ∀ x ∈ Icc (0:ℝ) 1, n1 ≤ 1 + q x
  bq1 : ∀ x ∈ Icc (0:ℝ) 1, |q1 x| ≤ Kq
  exp : ∀ x ∈ Icc (0:ℝ) 1, ∀ k, 1 ≤ |k| → |k| ≤ k0 →
    ‖M.p x k - ((Real.sqrt (1 + q x) : ℂ) + I * q1 x / (4 * (1 + q x) * k))‖ ≤ c3 / k ^ 2

/-- Proposition 2.1 (c) for the exact impedance and Proposition 2.4 give `ExpHyp` (`m ≥ 3`) -/
lemma ExpHyp.of_exact {M : TS k0} {q q1 : ℝ → ℝ} {c3 c4 Kq n1 : ℝ} {m : ℕ} {pe : ℝ → ℝ → ℂ}
    (hm : 3 ≤ m) (hk0 : 1 ≤ k0) (hc4 : 0 ≤ c4) (dq : ∀ x, HasDerivAt q (q1 x) x) (cq1 : Continuous q1)
    (q0 : q 0 = 0) (low : ∀ x ∈ Icc (0:ℝ) 1, n1 ≤ 1 + q x) (bq1 : ∀ x ∈ Icc (0:ℝ) 1, |q1 x| ≤ Kq)
    (hexp : ∀ x ∈ Icc (0:ℝ) 1, ∀ k, 1 ≤ |k| →
      ‖pe x k - ((Real.sqrt (1 + q x) : ℂ) + I * q1 x / (4 * (1 + q x) * k))‖ ≤ c3 / k ^ 2)
    (hobs : ∀ x ∈ Icc (0:ℝ) 1, ∀ k, |k| ≤ k0 → ‖M.p x k - pe x k‖ ≤ c4 / k0 ^ (m - 1)) :
    ExpHyp M q q1 (c3 + c4) Kq n1 := by
  refine ⟨dq, cq1, q0, low, bq1, fun x hx k hk1 hk2 => ?_⟩
  have hk : 0 < k ^ 2 := by have : 0 < |k| := by linarith
                            rw [← sq_abs]; positivity
  have h1 : c4 / k0 ^ (m - 1) ≤ c4 / k ^ 2 := by
    apply div_le_div_of_nonneg_left hc4 hk
    calc k ^ 2 = |k| ^ 2 := (sq_abs k).symm
      _ ≤ k0 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hk2 2
      _ ≤ k0 ^ (m - 1) := pow_le_pow_right₀ hk0 (by omega)
  have := norm_sub_le_norm_sub_add_norm_sub (M.p x k) (pe x k)
    ((Real.sqrt (1 + q x) : ℂ) + I * q1 x / (4 * (1 + q x) * k))
  rw [add_div]
  have h2 := hexp x hx k hk1
  have h3 := hobs x hx k hk2
  linarith

/-- `n = √(1+q)` -/
noncomputable def nn (q : ℝ → ℝ) (x : ℝ) : ℝ := Real.sqrt (1 + q x)
/-- `σ = T + T̃ = ∫₀ˣ (n + ñ)` -/
noncomputable def sig (q qt : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, (nn q t + nn qt t)
/-- `((1+q)(1+q̃))^{1/4}` -/
noncomputable def gA (q qt : ℝ → ℝ) (x : ℝ) : ℝ := Real.exp ((Real.log (1 + q x) + Real.log (1 + qt x)) / 4)
/-- `a = (nñ)^{1/2}/(n+ñ)` -/
noncomputable def aA (q qt : ℝ → ℝ) (x : ℝ) : ℝ := gA q qt x / (nn q x + nn qt x)

lemma cont_nn {q : ℝ → ℝ} (hq : Continuous q) : Continuous (nn q) :=
  (continuous_const.add hq).sqrt

lemma hasDerivAt_sig {q qt : ℝ → ℝ} (hq : Continuous q) (hqt : Continuous qt) (x : ℝ) :
    HasDerivAt (sig q qt) (nn q x + nn qt x) x :=
  ((cont_nn hq).add (cont_nn hqt)).integral_hasStrictDerivAt 0 x |>.hasDerivAt

/-- `gA² = nñ` and `gA ≤ (n+ñ)/2` -/
lemma gA_le {q qt : ℝ → ℝ} {x : ℝ} (h1 : 0 < 1 + q x) (h2 : 0 < 1 + qt x) :
    gA q qt x ≤ (nn q x + nn qt x) / 2 := by
  have hg : gA q qt x ^ 2 = nn q x * nn qt x := by
    unfold gA nn
    rw [← Real.exp_nat_mul, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.rpow_def_of_pos h1,
      Real.rpow_def_of_pos h2, ← Real.exp_add]
    congr 1; push_cast; ring
  have hn1 := Real.sqrt_nonneg (1 + q x)
  have hn2 := Real.sqrt_nonneg (1 + qt x)
  have hg0 : 0 ≤ gA q qt x := (Real.exp_pos _).le
  unfold nn at hg ⊢
  nlinarith [sq_nonneg (Real.sqrt (1 + q x) - Real.sqrt (1 + qt x)), sq_nonneg (gA q qt x -
    (Real.sqrt (1 + q x) + Real.sqrt (1 + qt x)) / 2)]

lemma aA_le {q qt : ℝ → ℝ} {x : ℝ} (h1 : 0 < 1 + q x) (h2 : 0 < 1 + qt x) : |aA q qt x| ≤ 1 / 2 := by
  have hs : 0 < nn q x + nn qt x := add_pos (Real.sqrt_pos.2 h1) (Real.sqrt_pos.2 h2)
  unfold aA
  rw [abs_div, abs_of_pos (show 0 < gA q qt x from Real.exp_pos _), abs_of_pos hs, div_le_iff₀ hs]
  have := gA_le h1 h2; linarith

/-- `∫₀ˣ q'/(1+q) = log(1+q(x))` -/
lemma log_int {q q1 : ℝ → ℝ} (dq : ∀ x, HasDerivAt q (q1 x) x) (cq1 : Continuous q1) (q0 : q 0 = 0)
    {n1 : ℝ} (hn1 : 0 < n1) (low : ∀ x ∈ Icc (0:ℝ) 1, n1 ≤ 1 + q x) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∫ t in (0:ℝ)..x, q1 t / (1 + q t) = Real.log (1 + q x) := by
  have hsub : ∀ t ∈ uIcc 0 x, t ∈ Icc (0:ℝ) 1 := fun t ht => by
    rw [uIcc_of_le hx.1] at ht; exact ⟨ht.1, ht.2.trans hx.2⟩
  have hpos : ∀ t ∈ uIcc 0 x, 0 < 1 + q t := fun t ht => lt_of_lt_of_le hn1 (low t (hsub t ht))
  have hqc : Continuous q := continuous_iff_continuousAt.2 fun t => (dq t).continuousAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => Real.log (1 + q t))
    (f' := fun t => q1 t / (1 + q t))
    (fun t ht => by
      have := ((dq t).const_add 1).log (hpos t ht).ne'
      simpa using this)
    ((cq1.continuousOn.div (continuous_const.add hqc).continuousOn fun t ht => (hpos t ht).ne').intervalIntegrable)]
  simp [q0]

/-- the remainder `e₊ = p₊ - n - iq'/(4(1+q)k)` -/
noncomputable def eF (M : TS k0) (q q1 : ℝ → ℝ) (t k : ℝ) : ℂ :=
  M.p t k - ((nn q t : ℂ) + I * q1 t / (4 * (1 + q t) * k))

section asym
variable {M Mt : TS k0} {q q1 qt qt1 : ℝ → ℝ} {c3 Kq n1 : ℝ}

/-- the correction term integrates to a logarithm -/
lemma corr_int (E : ExpHyp M q q1 c3 Kq n1) (hn1 : 0 < n1) {k x : ℝ} (hk : k ≠ 0)
    (hx : x ∈ Icc (0:ℝ) 1) :
    I * k * ∫ t in (0:ℝ)..x, I * q1 t / (4 * (1 + q t) * k) = -((Real.log (1 + q x) / 4 : ℝ) : ℂ) := by
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk
  have hsub : ∀ t ∈ uIcc 0 x, t ∈ Icc (0:ℝ) 1 := fun t ht => by
    rw [uIcc_of_le hx.1] at ht; exact ⟨ht.1, ht.2.trans hx.2⟩
  have hpos : ∀ t ∈ uIcc 0 x, 0 < 1 + q t := fun t ht => lt_of_lt_of_le hn1 (E.low t (hsub t ht))
  have e1 : ∫ t in (0:ℝ)..x, I * q1 t / (4 * (1 + q t) * k) =
      I / (4 * k) * ((∫ t in (0:ℝ)..x, q1 t / (1 + q t) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    have := (hpos t ht).ne'
    have : (1 + (q t : ℂ)) ≠ 0 := by exact_mod_cast this
    push_cast; field_simp
  rw [e1, log_int E.dq E.cq1 E.q0 hn1 E.low hx]
  push_cast
  field_simp
  rw [I_sq]; ring

lemma contOn_corr (E : ExpHyp M q q1 c3 Kq n1) (hn1 : 0 < n1) {k : ℝ} (hk : k ≠ 0) :
    ContinuousOn (fun t => I * q1 t / (4 * (1 + q t) * k)) (Icc 0 1) := by
  have hqc : Continuous q := continuous_iff_continuousAt.2 fun t => (E.dq t).continuousAt
  refine (continuous_const.mul (continuous_ofReal.comp E.cq1)).continuousOn.div
    ((continuous_const.mul (continuous_const.add (continuous_ofReal.comp hqc))).mul continuous_const).continuousOn
    fun t ht => by
      have h1 : (1 + (q t : ℂ)) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le hn1 (E.low t ht)).ne'
      exact mul_ne_zero (mul_ne_zero (by norm_num) h1) (ofReal_ne_zero.2 hk)

end asym

section asym2
variable {M Mt : TS k0} {q q1 qt qt1 : ℝ → ℝ} {c3 Kq n1 : ℝ}

/-- `A₊(0,x;k) = ikσ(x) - ¼log((1+q)(1+q̃)) + ik∫₀ˣ(e₊ + ẽ₊)` -/
lemma Ap_decomp (E : ExpHyp M q q1 c3 Kq n1) (Et : ExpHyp Mt qt qt1 c3 Kq n1) (hn1 : 0 < n1)
    {k x : ℝ} (hk : k ≠ 0) (hx : x ∈ Icc (0:ℝ) 1) :
    Ap M Mt 0 x k = I * k * (sig q qt x : ℂ) - (((Real.log (1 + q x) + Real.log (1 + qt x)) / 4 : ℝ) : ℂ) +
      I * k * ∫ t in (0:ℝ)..x, (eF M q q1 t k + eF Mt qt qt1 t k) := by
  have hsub : uIcc 0 x ⊆ Icc (0:ℝ) 1 := fun t ht => by
    rw [uIcc_of_le hx.1] at ht; exact ⟨ht.1, ht.2.trans hx.2⟩
  have hqc : Continuous q := continuous_iff_continuousAt.2 fun t => (E.dq t).continuousAt
  have hqtc : Continuous qt := continuous_iff_continuousAt.2 fun t => (Et.dq t).continuousAt
  have hn : Continuous fun t => ((nn q t + nn qt t : ℝ) : ℂ) :=
    continuous_ofReal.comp ((cont_nn hqc).add (cont_nn hqtc))
  have hc1 := (contOn_corr E hn1 hk).mono hsub
  have hc2 := (contOn_corr Et hn1 hk).mono hsub
  have hp : ∀ N : TS k0, Continuous fun t => N.p t k := fun N => N.cp.comp (continuous_id.prodMk continuous_const)
  have hnq : ∀ r : ℝ → ℝ, Continuous r → Continuous fun t => ((nn r t : ℝ) : ℂ) := fun r hr =>
    continuous_ofReal.comp (cont_nn hr)
  have he1 : ContinuousOn (fun t => eF M q q1 t k) (uIcc 0 x) :=
    ((hp M).continuousOn.sub ((hnq q hqc).continuousOn.add hc1))
  have he2 : ContinuousOn (fun t => eF Mt qt qt1 t k) (uIcc 0 x) :=
    ((hp Mt).continuousOn.sub ((hnq qt hqtc).continuousOn.add hc2))
  have hpt : ∀ t, M.p t k + Mt.p t k = ((nn q t + nn qt t : ℝ) : ℂ) +
      (I * q1 t / (4 * (1 + q t) * k) + I * qt1 t / (4 * (1 + qt t) * k)) +
      (eF M q q1 t k + eF Mt qt qt1 t k) := fun t => by simp only [eF]; push_cast; ring
  unfold Ap sig
  rw [intervalIntegral.integral_congr (fun t _ => hpt t),
    intervalIntegral.integral_add (f := fun t => ((nn q t + nn qt t : ℝ) : ℂ) +
      (I * q1 t / (4 * (1 + q t) * k) + I * qt1 t / (4 * (1 + qt t) * k)))
      (g := fun t => eF M q q1 t k + eF Mt qt qt1 t k)
      ((hn.intervalIntegrable _ _).add (hc1.add hc2).intervalIntegrable) (he1.add he2).intervalIntegrable,
    intervalIntegral.integral_add (f := fun t => ((nn q t + nn qt t : ℝ) : ℂ))
      (g := fun t => I * q1 t / (4 * (1 + q t) * k) + I * qt1 t / (4 * (1 + qt t) * k))
      (hn.intervalIntegrable _ _) (hc1.add hc2).intervalIntegrable,
    intervalIntegral.integral_add (f := fun t => I * q1 t / (4 * (1 + q t) * k))
      (g := fun t => I * qt1 t / (4 * (1 + qt t) * k)) hc1.intervalIntegrable hc2.intervalIntegrable,
    intervalIntegral.integral_ofReal]
  have h1 := corr_int E hn1 hk hx
  have h2 := corr_int Et hn1 hk hx
  push_cast at h1 h2 ⊢
  linear_combination h1 + h2

end asym2

/-- the constant `C_r` of the leading-order form -/
noncomputable def Crc (b c3 Kq n1 n2 : ℝ) : ℝ :=
  Real.sqrt n2 * (2 * c3 * Real.exp (2 * c3) / (2 * b) + (Kq / (2 * n1) + 2 * c3) / (2 * b * (2 * Real.sqrt n1)))

section asym3
variable {M Mt : TS k0} {q q1 qt qt1 : ℝ → ℝ} {c3 Kq n1 b B c1 c2 n2 : ℝ}

/-- **the leading-order form** `e^{-A₊(0,x;k)}/P(x,k) = a(x)e^{-ikσ(x)} + O(1/|k|)` (used in
Proposition 3.7), from Chen's expansion -/
theorem asym_of_exp (hM : ChenBd M b B c1 c2) (hMt : ChenBd Mt b B c1 c2) (hb : 0 < b)
    (E : ExpHyp M q q1 c3 Kq n1) (Et : ExpHyp Mt qt qt1 c3 Kq n1) (hn1 : 0 < n1) (hc3 : 0 ≤ c3)
    (hKq : 0 ≤ Kq) (hn2 : ∀ x ∈ Icc (0:ℝ) 1, 1 + q x ≤ n2) (hnt2 : ∀ x ∈ Icc (0:ℝ) 1, 1 + qt x ≤ n2)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) {k : ℝ} (hk1 : 1 ≤ |k|) (hk2 : |k| ≤ k0) :
    ‖cexp (-Ap M Mt 0 x k) * (PP M Mt x k)⁻¹ - (aA q qt x : ℂ) * cexp (-(I * k * sig q qt x))‖ ≤
      Crc b c3 Kq n1 n2 / |k| := by
  have hkp : 0 < |k| := by linarith
  have hk : k ≠ 0 := fun h => by rw [h, abs_zero] at hkp; exact lt_irrefl _ hkp
  have hk2' : k ^ 2 = |k| ^ 2 := (sq_abs k).symm
  have hkI := kin hk1 hk2
  have hq1 : n1 ≤ 1 + q x := E.low x hx
  have hqt1 : n1 ≤ 1 + qt x := Et.low x hx
  have hp1 : 0 < 1 + q x := lt_of_lt_of_le hn1 hq1
  have hpt1 : 0 < 1 + qt x := lt_of_lt_of_le hn1 hqt1
  set S := nn q x + nn qt x
  have hS : 2 * Real.sqrt n1 ≤ S := by
    have := Real.sqrt_le_sqrt hq1; have := Real.sqrt_le_sqrt hqt1; simp only [S, nn]; linarith
  have hSp : 0 < S := lt_of_lt_of_le (by have := Real.sqrt_pos.2 hn1; linarith) hS
  have hSn2 : S / 2 ≤ Real.sqrt n2 := by
    have := Real.sqrt_le_sqrt (hn2 x hx); have := Real.sqrt_le_sqrt (hnt2 x hx); simp only [S, nn]; linarith
  -- the remainder in the exponent
  set z := I * k * ∫ t in (0:ℝ)..x, (eF M q q1 t k + eF Mt qt qt1 t k)
  have hz : ‖z‖ ≤ 2 * c3 / |k| := by
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x) (C := 2 * c3 / k ^ 2)
      (f := fun t => eF M q q1 t k + eF Mt qt qt1 t k) fun t ht => by
        rw [uIoc_of_le hx.1] at ht
        have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.trans hx.2⟩
        have := E.exp t ht' k hk1 hk2; have := Et.exp t ht' k hk1 hk2
        refine (norm_add_le _ _).trans ?_
        have e2 : 2 * c3 / k ^ 2 = c3 / k ^ 2 + c3 / k ^ 2 := by ring
        simp only [eF, nn]; linarith
    simp only [z]
    rw [norm_mul, show ‖I * (k : ℂ)‖ = |k| by simp]
    have hx1 : |x - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg hx.1]; exact hx.2
    calc |k| * ‖∫ t in (0:ℝ)..x, (eF M q q1 t k + eF Mt qt qt1 t k)‖ ≤ |k| * (2 * c3 / k ^ 2 * 1) := by
          gcongr; exact hI.trans (mul_le_mul_of_nonneg_left hx1 (by positivity))
      _ = 2 * c3 / |k| := by rw [hk2']; field_simp
  have hz1 : ‖z‖ ≤ 2 * c3 := hz.trans (div_le_self (by positivity) hk1)
  -- `e^{-A} = e^{-ikσ} g e^{-z}`
  have hdec := Ap_decomp E Et hn1 hk hx
  have hexp : cexp (-Ap M Mt 0 x k) = cexp (-(I * k * sig q qt x)) * (gA q qt x : ℂ) * cexp (-z) := by
    rw [hdec, gA, ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  set P := PP M Mt x k
  have hP := PP_lower hM hMt hx hkI
  have hPn : P ≠ 0 := fun h => by rw [show ‖P‖ = 0 by rw [h, norm_zero]] at hP; linarith
  have hgS : (aA q qt x : ℂ) = (gA q qt x : ℂ) * ((S : ℝ) : ℂ)⁻¹ := by
    simp only [aA, S]; push_cast; rw [div_eq_mul_inv]
  have key : cexp (-Ap M Mt 0 x k) * P⁻¹ - (aA q qt x : ℂ) * cexp (-(I * k * sig q qt x)) =
      cexp (-(I * k * sig q qt x)) * (gA q qt x : ℂ) * ((cexp (-z) - 1) * P⁻¹ + (P⁻¹ - ((S : ℝ) : ℂ)⁻¹)) := by
    rw [hexp, hgS]; ring
  rw [key]
  have hu : ‖cexp (-(I * k * sig q qt x))‖ = 1 := by
    rw [show -(I * k * (sig q qt x : ℂ)) = ((-(k * sig q qt x) : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hg : ‖(gA q qt x : ℂ)‖ ≤ Real.sqrt n2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show 0 < gA q qt x from Real.exp_pos _)]
    exact (gA_le hp1 hpt1).trans hSn2
  -- the two terms in the bracket
  have hPi : ‖P⁻¹‖ ≤ 1 / (2 * b) := by
    rw [norm_inv]; exact (inv_le_inv₀ (by linarith) (by linarith)).2 hP |>.trans_eq (one_div _).symm
  have hT1 : ‖(cexp (-z) - 1) * P⁻¹‖ ≤ 2 * c3 * Real.exp (2 * c3) / (2 * b) / |k| := by
    rw [norm_mul]
    have h1 := norm_exp_sub_one_le' (-z)
    rw [norm_neg] at h1
    have h2 : ‖cexp (-z) - 1‖ ≤ 2 * c3 / |k| * Real.exp (2 * c3) :=
      h1.trans (mul_le_mul hz (Real.exp_le_exp.2 hz1) (Real.exp_pos _).le (by positivity))
    calc ‖cexp (-z) - 1‖ * ‖P⁻¹‖ ≤ 2 * c3 / |k| * Real.exp (2 * c3) * (1 / (2 * b)) :=
          mul_le_mul h2 hPi (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hSP : ‖((S : ℝ) : ℂ) - P‖ ≤ (Kq / (2 * n1) + 2 * c3) / |k| := by
    have e1 : ((S : ℝ) : ℂ) - P = -((I * q1 x / (4 * (1 + q x) * k) + eF M q q1 x k) +
        (I * qt1 x / (4 * (1 + qt x) * k) + eF Mt qt qt1 x k)) := by
      simp only [S, P, PP, eF]; push_cast; ring
    have hc : ∀ (r r1 : ℝ → ℝ), n1 ≤ 1 + r x → |r1 x| ≤ Kq →
        ‖I * r1 x / (4 * (1 + r x) * k)‖ ≤ Kq / (4 * n1) / |k| := fun r r1 hr hr1 => by
      have hrp : 0 < 1 + r x := lt_of_lt_of_le hn1 hr
      have : (4 * (1 + (r x : ℂ)) * k) = ((4 * (1 + r x) * k : ℝ) : ℂ) := by push_cast; ring
      rw [this, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4),
        abs_of_pos hrp, div_div]
      exact div_le_div₀ hKq hr1 (by positivity) (by nlinarith)
    have he : ∀ (N : TS k0) (r r1 : ℝ → ℝ), ExpHyp N r r1 c3 Kq n1 → ‖eF N r r1 x k‖ ≤ c3 / |k| :=
      fun N r r1 EN => by
        have := EN.exp x hx k hk1 hk2
        simp only [eF, nn]
        refine this.trans ?_
        rw [hk2']; exact div_le_div_of_nonneg_left hc3 hkp (by nlinarith)
    rw [e1, norm_neg]
    have := hc q q1 hq1 (E.bq1 x hx); have := hc qt qt1 hqt1 (Et.bq1 x hx)
    have := he M q q1 E; have := he Mt qt qt1 Et
    have h4 := norm_add_le (I * q1 x / (4 * (1 + q x) * k)) (eF M q q1 x k)
    have h5 := norm_add_le (I * qt1 x / (4 * (1 + qt x) * k)) (eF Mt qt qt1 x k)
    refine (norm_add_le _ _).trans ?_
    have e2 : (Kq / (2 * n1) + 2 * c3) / |k| = 2 * (Kq / (4 * n1) / |k|) + 2 * (c3 / |k|) := by
      field_simp; ring
    rw [e2]; linarith
  have hT2 : ‖P⁻¹ - ((S : ℝ) : ℂ)⁻¹‖ ≤ (Kq / (2 * n1) + 2 * c3) / (2 * b * (2 * Real.sqrt n1)) / |k| := by
    have hS0 : ((S : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hSp.ne'
    have e1 : P⁻¹ - ((S : ℝ) : ℂ)⁻¹ = (((S : ℝ) : ℂ) - P) / (P * (S : ℂ)) := by field_simp
    rw [e1, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hSp]
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 2 * b * (2 * Real.sqrt n1) ≤ ‖P‖ * S :=
      mul_le_mul hP hS (by have := Real.sqrt_nonneg n1; linarith) (by linarith)
    rw [le_div_iff₀ hkp] at hSP
    have h0 : 0 ≤ Kq / (2 * n1) + 2 * c3 := by positivity
    have hD : 0 ≤ 2 * b * (2 * Real.sqrt n1) := by have := Real.sqrt_nonneg n1; positivity
    nlinarith [mul_le_mul_of_nonneg_right hSP hD, mul_le_mul_of_nonneg_left h1 h0]
  rw [norm_mul, norm_mul, hu, one_mul]
  calc ‖(gA q qt x : ℂ)‖ * ‖(cexp (-z) - 1) * P⁻¹ + (P⁻¹ - ((S : ℝ) : ℂ)⁻¹)‖
      ≤ Real.sqrt n2 * (2 * c3 * Real.exp (2 * c3) / (2 * b) / |k| +
        (Kq / (2 * n1) + 2 * c3) / (2 * b * (2 * Real.sqrt n1)) / |k|) :=
        mul_le_mul hg ((norm_add_le _ _).trans (add_le_add hT1 hT2)) (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = Crc b c3 Kq n1 n2 / |k| := by unfold Crc; field_simp

end asym3

/-! ### `q_{k₀}` is differentiable (from the trace formula) and `∂ₛ²P` is bounded -/

/-- `q_{k₀}' = (1+q_{k₀}) (2/π) Re ∫(p₊ - p₋) dk` -/
noncomputable def qdF (M : TS k0) (x : ℝ) : ℝ :=
  (1 + M.q x) * ((2 / π : ℂ) * ∫ k in -k0..k0, (M.p x k - M.pm x k)).re

lemma cont_trint (M : TS k0) : Continuous fun x => ∫ k in -k0..k0, (M.p x k - M.pm x k) :=
  continuous_parametric_intervalIntegral_of_continuous' (μ := volume) M.cdiff _ _

lemma cont_qdF (M : TS k0) : Continuous (qdF M) :=
  (continuous_const.add M.cq).mul (Complex.continuous_re.comp (continuous_const.mul (cont_trint M)))

lemma hasDerivAt_qk (M : TS k0) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt M.q (qdF M x) x := by
  set G := fun x => ∫ k in -k0..k0, (M.p x k - M.pm x k)
  set F : ℝ → ℂ := fun x => 2 / π * ∫ s in (0:ℝ)..x, G s
  have hF : HasDerivAt F (2 / π * G x) x :=
    ((cont_trint M).integral_hasStrictDerivAt 0 x).hasDerivAt.const_mul _
  have hR : HasDerivAt (fun y => (F y).re) ((2 / π * G x).re) x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hF
  have hE := hR.exp
  have hev : (fun y => Real.exp (F y).re) =ᶠ[𝓝 x] fun y => 1 + M.q y := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    have hy' : y ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self hy
    have htr := M.trace y hy'
    have : (F y).re = Real.log (1 + M.q y) := by
      simp only [F]; rw [← htr]; simp
    rw [this, Real.exp_log (M.pos y hy')]
  have h1 := (hE.congr_of_eventuallyEq hev.symm)
  have h2 : HasDerivAt M.q (Real.exp (F x).re * (2 / π * G x).re) x := by
    exact (h1.sub_const 1).congr_of_eventuallyEq (Eventually.of_forall fun y => by ring)
  have hx' : x ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self hx
  have : Real.exp (F x).re = 1 + M.q x := by
    have htr := M.trace x hx'
    have : (F x).re = Real.log (1 + M.q x) := by simp only [F]; rw [← htr]; simp
    rw [this, Real.exp_log (M.pos x hx')]
  rw [this] at h2
  exact h2

/-- `∂ₛ P'`, with `q_{k₀}'` from the trace formula -/
noncomputable def P2F (M Mt : TS k0) (s k : ℝ) : ℂ :=
  I * k * ((qdF M s : ℂ) + qdF Mt s) -
    I * k * (2 * M.p s k * (I * k * (1 + M.q s) - I * k * M.p s k ^ 2) +
      2 * Mt.p s k * (I * k * (1 + Mt.q s) - I * k * Mt.p s k ^ 2))

lemma cont_P2F (M Mt : TS k0) (k : ℝ) : Continuous fun s => P2F M Mt s k := by
  have hp : ∀ N : TS k0, Continuous fun s => N.p s k := fun N => N.cp.comp (continuous_id.prodMk continuous_const)
  have hq : ∀ N : TS k0, Continuous fun s => ((N.q s : ℝ) : ℂ) := fun N => continuous_ofReal.comp N.cq
  have hd : ∀ N : TS k0, Continuous fun s => ((qdF N s : ℝ) : ℂ) := fun N => continuous_ofReal.comp (cont_qdF N)
  unfold P2F
  refine (continuous_const.mul ((hd M).add (hd Mt))).sub (continuous_const.mul ?_)
  exact ((continuous_const.mul (hp M)).mul ((continuous_const.mul (continuous_const.add (hq M))).sub
    (continuous_const.mul ((hp M).pow 2)))).add ((continuous_const.mul (hp Mt)).mul
    ((continuous_const.mul (continuous_const.add (hq Mt))).sub (continuous_const.mul ((hp Mt).pow 2))))

lemma hasDerivAt_P1 (M Mt : TS k0) (k : ℝ) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun s => P1 M Mt s k) (P2F M Mt s k) s := by
  have hqM := (hasDerivAt_qk M hs).ofReal_comp
  have hqMt := (hasDerivAt_qk Mt hs).ofReal_comp
  have h1 := (((hqM.const_add 1).const_mul (I * k)).sub (((M.ric k s hs).pow 2).const_mul (I * k))).add
    (((hqMt.const_add 1).const_mul (I * k)).sub (((Mt.ric k s hs).pow 2).const_mul (I * k)))
  unfold P1 P2F
  refine h1.congr_deriv ?_
  push_cast; ring

/-- the algebraic identity behind `|∂ₛ²p| ≤ C`: the leading terms `±ikq'` cancel -/
lemma p2_identity {k n q qk q1 qd : ℝ} {p e : ℂ} (hk : k ≠ 0) (hq : 1 + q ≠ 0) (hn : n ^ 2 = 1 + q)
    (he : e = p - ((n : ℂ) + I * q1 / (4 * (1 + q) * k))) :
    I * k * qd - I * k * (2 * p * (I * k * (1 + qk) - I * k * p ^ 2)) =
      I * k * (qd - q1) - 4 * k ^ 2 * n ^ 2 * e -
        6 * k ^ 2 * n * (p - n) ^ 2 - 2 * k ^ 2 * (p - n) ^ 3 + 2 * k ^ 2 * p * (qk - q) := by
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk
  have hq' : (1 + (q : ℂ)) ≠ 0 := by exact_mod_cast hq
  have hn' : (n : ℂ) ^ 2 = 1 + q := by exact_mod_cast hn
  subst he
  have h1 : (4:ℂ) * k ^ 2 * n ^ 2 * (I * q1 / (4 * (1 + q) * k)) = I * k * q1 := by
    rw [hn']; field_simp
  first
    | linear_combination h1 + 2 * (k:ℂ) ^ 2 * p * hn' + 2 * (k:ℂ) ^ 2 * p * (1 + qk - p ^ 2) * I_sq
    | linear_combination h1 + 2 * (k:ℂ) ^ 2 * p * hn' - 2 * (k:ℂ) ^ 2 * p * (1 + qk - p ^ 2) * I_sq
    | linear_combination h1 - 2 * (k:ℂ) ^ 2 * p * hn' + 2 * (k:ℂ) ^ 2 * p * (1 + qk - p ^ 2) * I_sq
    | linear_combination h1 - 2 * (k:ℂ) ^ 2 * p * hn' - 2 * (k:ℂ) ^ 2 * p * (1 + qk - p ^ 2) * I_sq
    | linear_combination -h1 + 2 * (k:ℂ) ^ 2 * p * hn' + 2 * (k:ℂ) ^ 2 * p * (1 + qk - p ^ 2) * I_sq
    | linear_combination -h1 + 2 * (k:ℂ) ^ 2 * p * hn' - 2 * (k:ℂ) ^ 2 * p * (1 + qk - p ^ 2) * I_sq
    | linear_combination -h1 - 2 * (k:ℂ) ^ 2 * p * hn' + 2 * (k:ℂ) ^ 2 * p * (1 + qk - p ^ 2) * I_sq
    | linear_combination -h1 - 2 * (k:ℂ) ^ 2 * p * hn' - 2 * (k:ℂ) ^ 2 * p * (1 + qk - p ^ 2) * I_sq

section p2
variable {N : TS k0} {q q1 : ℝ → ℝ} {c3 Kq n1 n2 B dq0 dq1 : ℝ}

/-- `|∂ₛ²p₊| ≤ C` for one truncated impedance (Chen's expansion, `|q_{k₀} - q| ≤ dq₀`,
`|q_{k₀}' - q'| ≤ dq₁`) -/
lemma p2_single (EN : ExpHyp N q q1 c3 Kq n1) (hn1 : 0 < n1) (hc3 : 0 ≤ c3) (hKq : 0 ≤ Kq)
    (hB : ∀ x ∈ Icc (0:ℝ) 1, ∀ k ∈ Icc (-k0) k0, ‖N.p x k‖ ≤ B)
    (hn2 : ∀ x ∈ Icc (0:ℝ) 1, 1 + q x ≤ n2) (hΔ : ∀ x ∈ Icc (0:ℝ) 1, |N.q x - q x| ≤ dq0)
    (hΔ1 : ∀ x ∈ Icc (0:ℝ) 1, |qdF N x - q1 x| ≤ dq1)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) {k : ℝ} (hk1 : 1 ≤ |k|) (hk2 : |k| ≤ k0) :
    ‖I * k * qdF N x - I * k * (2 * N.p x k * (I * k * (1 + N.q x) - I * k * N.p x k ^ 2))‖ ≤
      |k| * dq1 + 4 * n2 * c3 + 6 * Real.sqrt n2 * (Kq / (4 * n1) + c3) ^ 2 +
        2 * (Kq / (4 * n1) + c3) ^ 3 + 2 * k ^ 2 * B * dq0 := by
  have hkp : 0 < |k| := by linarith
  have hk : k ≠ 0 := fun h => by rw [h, abs_zero] at hkp; exact lt_irrefl _ hkp
  have hk2' : k ^ 2 = |k| ^ 2 := (sq_abs k).symm
  have hq1 := EN.low x hx
  have hqp : 0 < 1 + q x := lt_of_lt_of_le hn1 hq1
  set n := Real.sqrt (1 + q x)
  have hn : n ^ 2 = 1 + q x := Real.sq_sqrt hqp.le
  have hn0 : 0 ≤ n := Real.sqrt_nonneg _
  have hnn2 : n ≤ Real.sqrt n2 := Real.sqrt_le_sqrt (hn2 x hx)
  set e := eF N q q1 x k
  have hid := p2_identity (k := k) (n := n) (q := q x) (qk := N.q x) (q1 := q1 x) (qd := qdF N x)
    (p := N.p x k) (e := e) hk hqp.ne' hn (by simp only [e, eF, nn, n])
  rw [hid]
  set Kd := Kq / (4 * n1) + c3
  have hKd : 0 ≤ Kd := by positivity
  have he : ‖e‖ ≤ c3 / k ^ 2 := by simpa [e, eF, nn] using EN.exp x hx k hk1 hk2
  have hcorr : ‖I * (q1 x : ℂ) / (4 * (1 + q x) * k)‖ ≤ Kq / (4 * n1) / |k| := by
    have : (4 * (1 + (q x : ℂ)) * k) = ((4 * (1 + q x) * k : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4),
      abs_of_pos hqp, div_div]
    exact div_le_div₀ hKq (EN.bq1 x hx) (by positivity) (by nlinarith)
  have hδ : ‖N.p x k - n‖ ≤ Kd / |k| := by
    have e1 : N.p x k - n = I * (q1 x : ℂ) / (4 * (1 + q x) * k) + e := by simp only [e, eF, nn, n]; ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    have : c3 / k ^ 2 ≤ c3 / |k| := by
      rw [hk2']; exact div_le_div_of_nonneg_left hc3 hkp (by nlinarith)
    simp only [Kd]; rw [add_div]; linarith
  have hδ1 : ‖N.p x k - n‖ ≤ Kd := hδ.trans (div_le_self hKd hk1)
  have hpB := hB x hx k (kin hk1 hk2)
  -- the five terms
  have t1 : ‖I * (k : ℂ) * ((qdF N x : ℂ) - q1 x)‖ = |k| * |qdF N x - q1 x| := by
    rw [norm_mul, show ‖I * (k : ℂ)‖ = |k| by simp, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have t2 : ‖4 * (k : ℂ) ^ 2 * (n : ℂ) ^ 2 * e‖ ≤ 4 * n2 * c3 := by
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn0,
      show ‖(4:ℂ)‖ = 4 by simp, ← hk2']
    rw [hn]
    have : k ^ 2 * ‖e‖ ≤ c3 := by
      have hk0 : 0 < k ^ 2 := by positivity
      calc k ^ 2 * ‖e‖ ≤ k ^ 2 * (c3 / k ^ 2) := mul_le_mul_of_nonneg_left he hk0.le
        _ = c3 := by field_simp
    nlinarith [hn2 x hx, norm_nonneg e]
  have t3 : ‖6 * (k : ℂ) ^ 2 * (n : ℂ) * (N.p x k - n) ^ 2‖ ≤ 6 * Real.sqrt n2 * Kd ^ 2 := by
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn0,
      show ‖(6:ℂ)‖ = 6 by simp, ← hk2']
    have : k ^ 2 * ‖N.p x k - n‖ ^ 2 ≤ Kd ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) hδ 2
      rw [div_pow, ← hk2'] at h
      have hk0 : 0 < k ^ 2 := by positivity
      calc k ^ 2 * ‖N.p x k - n‖ ^ 2 ≤ k ^ 2 * (Kd ^ 2 / k ^ 2) := mul_le_mul_of_nonneg_left h hk0.le
        _ = Kd ^ 2 := by field_simp
    nlinarith [Real.sqrt_nonneg n2, sq_nonneg (‖N.p x k - n‖), mul_le_mul_of_nonneg_left this
      (by positivity : (0:ℝ) ≤ 6 * n), mul_le_mul_of_nonneg_right hnn2 (by positivity : (0:ℝ) ≤ 6 * Kd ^ 2)]
  have t4 : ‖2 * (k : ℂ) ^ 2 * (N.p x k - n) ^ 3‖ ≤ 2 * Kd ^ 3 := by
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, show ‖(2:ℂ)‖ = 2 by simp, ← hk2']
    have h2 : k ^ 2 * ‖N.p x k - n‖ ^ 2 ≤ Kd ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) hδ 2
      rw [div_pow, ← hk2'] at h
      have hk0 : 0 < k ^ 2 := by positivity
      calc k ^ 2 * ‖N.p x k - n‖ ^ 2 ≤ k ^ 2 * (Kd ^ 2 / k ^ 2) := mul_le_mul_of_nonneg_left h hk0.le
        _ = Kd ^ 2 := by field_simp
    have : k ^ 2 * ‖N.p x k - n‖ ^ 3 ≤ Kd ^ 3 := by
      calc k ^ 2 * ‖N.p x k - n‖ ^ 3 = (k ^ 2 * ‖N.p x k - n‖ ^ 2) * ‖N.p x k - n‖ := by ring
        _ ≤ Kd ^ 2 * Kd := mul_le_mul h2 hδ1 (norm_nonneg _) (by positivity)
        _ = Kd ^ 3 := by ring
    linarith
  have t5 : ‖2 * (k : ℂ) ^ 2 * N.p x k * ((N.q x : ℂ) - q x)‖ ≤ 2 * k ^ 2 * B * dq0 := by
    rw [← ofReal_sub]
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, show ‖(2:ℂ)‖ = 2 by simp, ← hk2']
    have hk0 : 0 ≤ k ^ 2 := by positivity
    have := hΔ x hx
    have hB0 : 0 ≤ B := (norm_nonneg _).trans hpB
    have h1 : ‖N.p x k‖ * |N.q x - q x| ≤ B * dq0 := mul_le_mul hpB this (abs_nonneg _) hB0
    nlinarith
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl t2)) t3)) t4)) t5).trans ?_
  rw [t1]
  have := hΔ1 x hx
  nlinarith [mul_le_mul_of_nonneg_left this hkp.le]

end p2

/-- the constant bounding `∂ₛ²P` -/
noncomputable def C3c (B c3 Kq n1 n2 D0 D1 : ℝ) : ℝ :=
  2 * (D1 + 4 * n2 * c3 + 6 * Real.sqrt n2 * (Kq / (4 * n1) + c3) ^ 2 + 2 * (Kq / (4 * n1) + c3) ^ 3 +
    2 * B * D0)

section dec
variable {M Mt : TS k0} {q q1 qt qt1 : ℝ → ℝ} {c3 Kq n1 n2 b B c1 c2 dq0 dq1 D0 D1 : ℝ}

/-- **the hypotheses of Proposition 3.7 from Chen's results**: Chen's expansion (Proposition 2.1 (c))
for the truncated impedances, `|q_{k₀} - q| ≤ dq₀`, `|q_{k₀}' - q'| ≤ dq₁` with `k₀²dq₀ ≤ D₀`,
`k₀dq₁ ≤ D₁` (Proposition 2.4 and the difference of the trace formulas) give `DecHyp`. -/
noncomputable def decHyp_of (hM : ChenBd M b B c1 c2) (hMt : ChenBd Mt b B c1 c2) (hb : 0 < b)
    (E : ExpHyp M q q1 c3 Kq n1) (Et : ExpHyp Mt qt qt1 c3 Kq n1) (hn1 : 0 < n1) (hc3 : 0 ≤ c3)
    (hKq : 0 ≤ Kq) (hn2 : ∀ x ∈ Icc (0:ℝ) 1, 1 + q x ≤ n2) (hnt2 : ∀ x ∈ Icc (0:ℝ) 1, 1 + qt x ≤ n2)
    (hΔ : ∀ x ∈ Icc (0:ℝ) 1, |M.q x - q x| ≤ dq0) (hΔt : ∀ x ∈ Icc (0:ℝ) 1, |Mt.q x - qt x| ≤ dq0)
    (hΔ1 : ∀ x ∈ Icc (0:ℝ) 1, |qdF M x - q1 x| ≤ dq1) (hΔt1 : ∀ x ∈ Icc (0:ℝ) 1, |qdF Mt x - qt1 x| ≤ dq1)
    (hD0 : k0 ^ 2 * dq0 ≤ D0) (hD1 : k0 * dq1 ≤ D1) :
    DecHyp M Mt (C3c B c3 Kq n1 n2 D0 D1) (Crc b c3 Kq n1 n2) where
  P2 := P2F M Mt
  cP2 := cont_P2F M Mt
  dP2 := fun k s hs => hasDerivAt_P1 M Mt k hs
  bP2 := fun s hs k hk1 hk2 => by
    have h1 := p2_single E hn1 hc3 hKq hM.nm_p hn2 hΔ hΔ1 hs hk1 hk2
    have h2 := p2_single Et hn1 hc3 hKq hMt.nm_p hnt2 hΔt hΔt1 hs hk1 hk2
    have hsplit : P2F M Mt s k =
        (I * k * qdF M s - I * k * (2 * M.p s k * (I * k * (1 + M.q s) - I * k * M.p s k ^ 2))) +
        (I * k * qdF Mt s - I * k * (2 * Mt.p s k * (I * k * (1 + Mt.q s) - I * k * Mt.p s k ^ 2))) := by
      unfold P2F; ring
    rw [hsplit]
    have hdq1 : 0 ≤ dq1 := (abs_nonneg _).trans (hΔ1 s hs)
    have hdq0 : 0 ≤ dq0 := (abs_nonneg _).trans (hΔ s hs)
    have hB : 0 ≤ B := (norm_nonneg _).trans (hM.nm_p s hs k (kin hk1 hk2))
    have hk0 : 0 ≤ k0 := (abs_nonneg k).trans hk2
    have e1 : |k| * dq1 ≤ D1 := (mul_le_mul_of_nonneg_right hk2 hdq1).trans hD1
    have e2 : k ^ 2 * dq0 ≤ D0 := by
      have : k ^ 2 ≤ k0 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hk2 2
      exact (mul_le_mul_of_nonneg_right this hdq0).trans hD0
    refine (norm_add_le _ _).trans ?_
    unfold C3c
    nlinarith [mul_le_mul_of_nonneg_left e2 hB]
  a := aA q qt
  σ := sig q qt
  asym := fun x hx k hk1 hk2 => asym_of_exp hM hMt hb E Et hn1 hc3 hKq hn2 hnt2 hx hk1 hk2

/-- the side conditions of `decomp_Lp` for `decHyp_of`: `|a| ≤ 1/2`, `σ' = n + ñ ≥ 2√n₁` -/
lemma side_of (E : ExpHyp M q q1 c3 Kq n1) (Et : ExpHyp Mt qt qt1 c3 Kq n1) (hn1 : 0 < n1) :
    (∀ x ∈ Icc (0:ℝ) 1, |aA q qt x| ≤ 1 / 2) ∧
    (∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt (sig q qt) (nn q x + nn qt x) x) ∧
    ContinuousOn (fun x => nn q x + nn qt x) (uIcc 0 1) ∧
    (∀ x ∈ Icc (0:ℝ) 1, 2 * Real.sqrt n1 ≤ nn q x + nn qt x) := by
  have hqc : Continuous q := continuous_iff_continuousAt.2 fun t => (E.dq t).continuousAt
  have hqtc : Continuous qt := continuous_iff_continuousAt.2 fun t => (Et.dq t).continuousAt
  refine ⟨fun x hx => aA_le (lt_of_lt_of_le hn1 (E.low x hx)) (lt_of_lt_of_le hn1 (Et.low x hx)),
    fun x _ => hasDerivAt_sig hqc hqtc x, ((cont_nn hqc).add (cont_nn hqtc)).continuousOn, fun x hx => ?_⟩
  have := Real.sqrt_le_sqrt (E.low x hx); have := Real.sqrt_le_sqrt (Et.low x hx)
  simp only [nn]; linarith

end dec

/-! ### `|q_{k₀}' - q'| ≤ C k₀^{2-m}` from the two trace formulas -/

lemma Ioi_rpow_int {k0 : ℝ} {m : ℕ} (hm : 2 ≤ m) (hk0 : 0 < k0) :
    ∫ t in Ioi k0, t ^ (-(m:ℝ)) = 1 / (((m:ℝ) - 1) * k0 ^ (m - 1)) := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  rw [integral_Ioi_rpow_of_lt (by linarith) hk0]
  have e : -(m:ℝ) + 1 = -(((m - 1 : ℕ) : ℝ)) := by push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; ring
  rw [e, Real.rpow_neg hk0.le, Real.rpow_natCast]
  push_cast [Nat.cast_sub (by omega : 1 ≤ m)]
  have : (0:ℝ) < k0 ^ (m - 1) := pow_pos hk0 _
  field_simp

/-- the tail of the full trace formula: `|Re ∫_{k>k₀} f| ≤ c₃/((m-1)k₀^{m-1})` -/
lemma tail_Ioi {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi k0)) {c3 : ℝ} {m : ℕ} (hm : 2 ≤ m) (hk0 : 0 < k0)
    (hb : ∀ k, k0 < k → |(f k).re| ≤ c3 / k ^ m) :
    |(∫ k in Ioi k0, f k).re| ≤ c3 * (1 / (((m:ℝ) - 1) * k0 ^ (m - 1))) := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hre : (∫ k in Ioi k0, f k).re = ∫ k in Ioi k0, (f k).re := by
    have := integral_re (μ := volume.restrict (Ioi k0)) hf
    simpa using this.symm
  rw [hre, ← Ioi_rpow_int hm hk0, ← MeasureTheory.integral_const_mul]
  refine (MeasureTheory.abs_integral_le_integral_abs).trans ?_
  refine setIntegral_mono_on hf.re.abs ((integrableOn_Ioi_rpow_of_lt (by linarith) hk0).const_mul c3)
    measurableSet_Ioi fun k hk => ?_
  have hkp : 0 < k := lt_trans hk0 hk
  refine (hb k hk).trans (le_of_eq ?_)
  rw [Real.rpow_neg hkp.le, Real.rpow_natCast, div_eq_mul_inv]

/-- **`|q_{k₀}' - q'| ≤ C k₀^{2-m}`** (the paper's estimate via the difference of the trace formulas):
from the full trace formula `q'/(1+q) = (2/π) Re ∫_ℝ (p₊ᵉ - p₋ᵉ)` (Chen–Rokhlin), Proposition 2.1 (d)
for the exact impedances, Proposition 2.4. -/
theorem dq1_bound {M : TS k0} {q q1 : ℝ → ℝ} {pe pme : ℝ → ℝ → ℂ} {c3 c4 Kq n1 n2 : ℝ} {m : ℕ}
    (hm : 2 ≤ m) (hk0 : 1 ≤ k0) (hc4 : 0 ≤ c4) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (htr : q1 x / (1 + q x) = ((2 / π : ℂ) * ∫ k, (pe x k - pme x k)).re)
    (hint : Integrable fun k => pe x k - pme x k)
    (hd : ∀ k, k0 < |k| → ‖(starRingEnd ℂ) (pe x k) - pme x k‖ ≤ c3 / |k| ^ m)
    (hobs : ∀ k, |k| ≤ k0 → ‖M.p x k - pe x k‖ ≤ c4 / k0 ^ (m - 1) ∧ ‖M.pm x k - pme x k‖ ≤ c4 / k0 ^ (m - 1))
    (hq : |M.q x - q x| ≤ c4 / k0 ^ (m - 1)) (hlow : n1 ≤ 1 + q x) (hn1 : 0 < n1) (hq1 : |q1 x| ≤ Kq)
    (hn2 : 1 + M.q x ≤ n2) :
    |qdF M x - q1 x| ≤ n2 * (2 / π) * (4 * c4 / k0 ^ (m - 2) + 2 * (c3 * (1 / (((m:ℝ) - 1) * k0 ^ (m - 1))))) +
      c4 / k0 ^ (m - 1) * (Kq / n1) := by
  have hk0p : 0 < k0 := by linarith
  set f : ℝ → ℂ := fun k => pe x k - pme x k
  set J := ∫ k in -k0..k0, (M.p x k - M.pm x k)
  set I0 := ∫ k, f k
  -- split the full integral
  have hsplit : I0 = (∫ k in Iic (-k0), f k) + (∫ k in (-k0)..k0, f k) + ∫ k in Ioi k0, f k := by
    rw [add_assoc, intervalIntegral.integral_interval_add_Ioi hint.integrableOn hint.integrableOn,
      intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn]
  have hre : ∀ k, (f k).re = ((starRingEnd ℂ) (pe x k) - pme x k).re := fun k => by simp [f]
  have hfb : ∀ k, k0 < |k| → |(f k).re| ≤ c3 / |k| ^ m := fun k hk => by
    rw [hre]; exact (Complex.abs_re_le_norm _).trans (hd k hk)
  have hR : |(∫ k in Ioi k0, f k).re| ≤ c3 * (1 / (((m:ℝ) - 1) * k0 ^ (m - 1))) :=
    tail_Ioi hint.integrableOn hm hk0p fun k hk => by
      have hkp : (0:ℝ) < k := by linarith
      have := hfb k (by rw [abs_of_pos hkp]; exact hk)
      rwa [abs_of_pos hkp] at this
  have hL : |(∫ k in Iic (-k0), f k).re| ≤ c3 * (1 / (((m:ℝ) - 1) * k0 ^ (m - 1))) := by
    have e := integral_comp_neg_Iic (-k0) (fun k => f (-k))
    simp only [neg_neg] at e
    rw [e]
    exact tail_Ioi hint.comp_neg.integrableOn hm hk0p fun k hk => by
      have hkp : (0:ℝ) < k := by linarith
      have := hfb (-k) (by rw [abs_neg, abs_of_pos hkp]; exact hk)
      rwa [abs_neg, abs_of_pos hkp] at this
  -- the truncated part
  have hcM : Continuous fun k => M.p x k - M.pm x k := (M.cpk x).sub (M.cpmk x)
  have hJ : ‖J - ∫ k in (-k0)..k0, f k‖ ≤ 4 * c4 / k0 ^ (m - 2) := by
    have hfi : IntervalIntegrable f volume (-k0) k0 := hint.intervalIntegrable
    rw [← intervalIntegral.integral_sub (hcM.intervalIntegrable _ _) hfi]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -k0) (b := k0) (C := 2 * (c4 / k0 ^ (m - 1)))
      (f := fun k => (M.p x k - M.pm x k) - f k) fun k hk => by
        rw [uIoc_of_le (by linarith)] at hk
        have hk' : |k| ≤ k0 := abs_le.2 ⟨hk.1.le, hk.2⟩
        obtain ⟨h1, h2⟩ := hobs k hk'
        have e : (M.p x k - M.pm x k) - f k = (M.p x k - pe x k) - (M.pm x k - pme x k) := by simp only [f]; ring
        rw [e]; refine (norm_sub_le _ _).trans ?_; linarith
    refine this.trans (le_of_eq ?_)
    rw [show k0 - -k0 = 2 * k0 by ring, abs_of_pos (by positivity)]
    have e2 : k0 ^ (m - 1) = k0 ^ (m - 2) * k0 := by
      rw [← pow_succ]; congr 1; omega
    rw [e2]; field_simp; ring
  have hReJI : |J.re - I0.re| ≤ 4 * c4 / k0 ^ (m - 2) + 2 * (c3 * (1 / (((m:ℝ) - 1) * k0 ^ (m - 1)))) := by
    rw [hsplit]
    simp only [Complex.add_re]
    have h3 : |J.re - (∫ k in (-k0)..k0, f k).re| ≤ 4 * c4 / k0 ^ (m - 2) := by
      rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans hJ
    rw [abs_le] at h3 hR hL ⊢
    constructor <;> linarith [h3.1, h3.2, hR.1, hR.2, hL.1, hL.2]
  -- assemble
  have hpi : (2 / π : ℂ) = ((2 / π : ℝ) : ℂ) := by push_cast; rfl
  have hqd : qdF M x = (1 + M.q x) * (2 / π * J.re) := by
    simp only [qdF, J, hpi, Complex.re_ofReal_mul]
  have hX : q1 x / (1 + q x) = 2 / π * I0.re := by rw [htr, hpi, Complex.re_ofReal_mul]
  have hqp : 0 < 1 + q x := lt_of_lt_of_le hn1 hlow
  have hq1' : q1 x = (1 + q x) * (2 / π * I0.re) := by rw [← hX]; field_simp
  have hXb : |2 / π * I0.re| ≤ Kq / n1 := by
    rw [← hX, abs_div, abs_of_pos hqp]
    exact div_le_div₀ ((abs_nonneg _).trans hq1) hq1 hn1 hlow
  have hMq : 0 ≤ 1 + M.q x := (M.pos x hx).le
  rw [hqd, hq1']
  have e : (1 + M.q x) * (2 / π * J.re) - (1 + q x) * (2 / π * I0.re) =
      (1 + M.q x) * (2 / π * (J.re - I0.re)) + (M.q x - q x) * (2 / π * I0.re) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hMq, abs_of_pos (by positivity : (0:ℝ) < 2 / π)]
  have hpi0 : (0:ℝ) < 2 / π := by positivity
  have h1 : (1 + M.q x) * (2 / π * |J.re - I0.re|) ≤
      n2 * (2 / π * (4 * c4 / k0 ^ (m - 2) + 2 * (c3 * (1 / (((m:ℝ) - 1) * k0 ^ (m - 1)))))) :=
    mul_le_mul hn2 (mul_le_mul_of_nonneg_left hReJI hpi0.le) (by positivity) ((M.pos x hx).le.trans hn2)
  have h2 : |M.q x - q x| * |2 / π * I0.re| ≤ c4 / k0 ^ (m - 1) * (Kq / n1) :=
    mul_le_mul hq hXb (abs_nonneg _) (by positivity)
  calc _ ≤ _ := add_le_add h1 h2
    _ = _ := by ring

/-- **Theorem 3.12 from Chen's results only** (plus Hausdorff–Young): the hypotheses of
Proposition 3.7 are discharged by `decHyp_of` and `side_of`. -/
theorem thm_Lp_chen {M Mt : TS k0} {q q1 qt qt1 : ℝ → ℝ} {b B c1 c2 c3 c5 n2 cd δ p Kq n1 dq0 dq1 D0 D1 : ℝ}
    {m : ℕ} (hM : ChenBd M b B c1 c2) (hMt : ChenBd Mt b B c1 c2) (hS : Symm M) (hSt : Symm Mt)
    (hC : Close M m c5) (hCt : Close Mt m c5) (hm : 4 ≤ m) (hk0 : 1 ≤ k0) (hc5 : 0 ≤ c5) (hb : 0 < b)
    (hc2 : 0 ≤ c2) (hn : ∀ x ∈ Icc (0:ℝ) 1, 1 + M.q x ≤ n2) (hnt : ∀ x ∈ Icc (0:ℝ) 1, 1 + Mt.q x ≤ n2)
    (E : ExpHyp M q q1 c3 Kq n1) (Et : ExpHyp Mt qt qt1 c3 Kq n1) (hn1 : 0 < n1) (hc3 : 0 ≤ c3)
    (hKq : 0 ≤ Kq) (hn2 : ∀ x ∈ Icc (0:ℝ) 1, 1 + q x ≤ n2) (hnt2 : ∀ x ∈ Icc (0:ℝ) 1, 1 + qt x ≤ n2)
    (hΔ : ∀ x ∈ Icc (0:ℝ) 1, |M.q x - q x| ≤ dq0) (hΔt : ∀ x ∈ Icc (0:ℝ) 1, |Mt.q x - qt x| ≤ dq0)
    (hΔ1 : ∀ x ∈ Icc (0:ℝ) 1, |qdF M x - q1 x| ≤ dq1) (hΔt1 : ∀ x ∈ Icc (0:ℝ) 1, |qdF Mt x - qt1 x| ≤ dq1)
    (hD0 : k0 ^ 2 * dq0 ≤ D0) (hD1 : k0 * dq1 ≤ D1) (hp : 2 ≤ p)
    (hHY : ∫ y in sig q qt 0..sig q qt 1, ‖ghat (k0 := k0) (eps M Mt) y‖ ^ p ≤
      2 * π * (HiR (k0 := k0) fun k => ‖eps M Mt k * gk k‖ ^ (p / (p - 1))) ^ (p - 1))
    (hδ : ∀ k ∈ Icc (-k0) k0, ‖eps M Mt k‖ ≤ δ)
    {d dt : ℂ → ℂ} {Bq bq : ℝ} (hbq : 0 < bq) (hlink : ∀ k : ℝ, M.d k = d k) (hlinkt : ∀ k : ℝ, Mt.d k = dt k)
    (hdd : DifferentiableOn ℂ d {z | 0 < z.im}) (hddt : DifferentiableOn ℂ dt {z | 0 < z.im})
    (hcd : ContinuousOn d {z | 0 ≤ z.im}) (hcdt : ContinuousOn dt {z | 0 ≤ z.im})
    (hBd : ∀ z : ℂ, 0 ≤ z.im → ‖d z‖ ≤ Bq) (hBdt : ∀ z : ℂ, 0 ≤ z.im → ‖dt z‖ ≤ Bq)
    (hbd : ∀ z : ℂ, 0 ≤ z.im → bq ≤ (d z).re) (hbdt : ∀ z : ℂ, 0 ≤ z.im → bq ≤ (dt z).re)
    (hre : ∀ k : ℝ, b ≤ (d k).re) (hret : ∀ k : ℝ, b ≤ (dt k).re) (hcd0 : 0 ≤ cd)
    (hdec : ∀ k : ℝ, k0 < |k| → ‖d k - 1‖ ≤ cd / |k| ^ m)
    (hdect : ∀ k : ℝ, k0 < |k| → ‖dt k - 1‖ ≤ cd / |k| ^ m) :
    (∫ x in (0:ℝ)..1, |M.q x - Mt.q x| ^ p) ^ (1 / p) ≤
      CLp b c1 c2 (C3c B c3 Kq n1 n2 D0 D1) c5 n2 (Crc b c3 Kq n1 n2) (2 * Real.sqrt n1) cd *
        (p * δ + 1 / k0 ^ m) := by
  set H := decHyp_of hM hMt hb E Et hn1 hc3 hKq hn2 hnt2 hΔ hΔt hΔ1 hΔt1 hD0 hD1
  obtain ⟨ha, hσ, hσd, hlow⟩ := side_of E Et hn1
  exact thm_Lp' hM hMt hS hSt hC hCt hm hk0 hc5 hb hc2 hn hnt H ha hσ hσd
    (by have := Real.sqrt_pos.2 hn1; linarith) hlow hp hHY hδ hbq hlink hlinkt hdd hddt hcd hcdt hBd hBdt
    hbd hbdt hre hret hcd0 hdec hdect

end PaperVerify.Bao
