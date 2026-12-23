import PaperVerify.BaoLin
import PaperVerify.PlanchFull

/-!
# Bao paper, Proposition 3.7: the structure of the data term

Integration by parts in `s` splits `E(x) - ℓ(ε)` into a main part `-a(x) ĝ(σ(x))` and a remainder
bounded pointwise by `‖ε‖_{L¹(-1,1)} + ∫_{1≤|k|≤k₀} |g|/|k|`, `g = ε/(ik)`.

Inputs (from Chen's asymptotics, as hypotheses): a bound for `∂ₛ²P` and the leading-order form
`e^{-A₊(0,x;k)}/P(x,k) = a(x) e^{-ikσ(x)} + O(1/|k|)` (Proposition 2.1 (c)).
-/

open MeasureTheory Set Filter Topology Complex intervalIntegral
open scoped Real

namespace PaperVerify.Bao

/-- generic integration by parts against `e^{-A}`, `A' = κ P` -/
lemma ibp_gen {A Pf u u' : ℝ → ℂ} {κ : ℂ} (hκ : κ ≠ 0) {x : ℝ} (hx : 0 ≤ x)
    (hA : ∀ s, HasDerivAt A (κ * Pf s) s) (hcP : ContinuousOn Pf (Icc 0 x))
    (hu : ∀ s ∈ Ioo 0 x, HasDerivAt u (u' s) s) (hcu : ContinuousOn u (Icc 0 x))
    (hcu' : ContinuousOn u' (Icc 0 x)) :
    ∫ s in (0:ℝ)..x, cexp (-A s) * (Pf s * u s) =
      (cexp (-A 0) * u 0 - cexp (-A x) * u x) / κ + (1 / κ) * ∫ s in (0:ℝ)..x, cexp (-A s) * u' s := by
  have hAc : Continuous A := continuous_iff_continuousAt.2 fun s => (hA s).continuousAt
  have hEc : ContinuousOn (fun s => cexp (-A s)) (Icc 0 x) :=
    (Complex.continuous_exp.comp hAc.neg).continuousOn
  set G : ℝ → ℂ := fun s => -(cexp (-A s) * u s) / κ
  have hG : ∀ s ∈ Ioo 0 x, HasDerivAt G (cexp (-A s) * (Pf s * u s) - (1 / κ) * (cexp (-A s) * u' s)) s := by
    intro s hs
    have h1 := ((hA s).neg.cexp.mul (hu s hs)).neg.div_const κ
    refine h1.congr_deriv ?_
    simp only [Pi.neg_apply]; field_simp; ring
  have hGc : ContinuousOn G (Icc 0 x) := ((hEc.mul hcu).neg).div_const κ
  have hi1 : IntervalIntegrable (fun s => cexp (-A s) * (Pf s * u s)) volume 0 x :=
    (hEc.mul (hcP.mul hcu)).intervalIntegrable_of_Icc hx
  have hi2 : IntervalIntegrable (fun s => cexp (-A s) * u' s) volume 0 x :=
    (hEc.mul hcu').intervalIntegrable_of_Icc hx
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx hGc hG (hi1.sub (hi2.const_mul _))
  rw [intervalIntegral.integral_sub hi1 (hi2.const_mul _), intervalIntegral.integral_const_mul] at this
  simp only [G] at this
  linear_combination this

variable {k0 : ℝ} (M Mt : TS k0)

/-- `P = p₊ + p̃₊` -/
def PP (s k : ℝ) : ℂ := M.p s k + Mt.p s k
/-- `∂ₛP` (from the Riccati equations) -/
def P1 (s k : ℝ) : ℂ :=
  (I * k * (1 + M.q s) - I * k * M.p s k ^ 2) + (I * k * (1 + Mt.q s) - I * k * Mt.p s k ^ 2)

lemma cont_PP (k : ℝ) : Continuous fun s => PP M Mt s k :=
  (M.cp.comp (continuous_id.prodMk continuous_const)).add (Mt.cp.comp (continuous_id.prodMk continuous_const))

lemma cont_P1 (k : ℝ) : Continuous fun s => P1 M Mt s k := by
  have hp : ∀ N : TS k0, Continuous fun s => N.p s k := fun N => N.cp.comp (continuous_id.prodMk continuous_const)
  have hq : ∀ N : TS k0, Continuous fun s => ((N.q s : ℝ) : ℂ) := fun N => continuous_ofReal.comp N.cq
  unfold P1
  exact ((continuous_const.mul (continuous_const.add (hq M))).sub (continuous_const.mul ((hp M).pow 2))).add
    ((continuous_const.mul (continuous_const.add (hq Mt))).sub (continuous_const.mul ((hp Mt).pow 2)))

lemma hasDerivAt_PP (k : ℝ) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun s => PP M Mt s k) (P1 M Mt s k) s :=
  (M.ric k s hs).add (Mt.ric k s hs)

lemma hasDerivAt_A (k s : ℝ) :
    HasDerivAt (fun s => Ap M Mt 0 s k) (I * k * PP M Mt s k) s := hasDerivAt_Ap0 M Mt k s

/-- first integration by parts: `∫₀ˣ e^{-A₊} = [1/P(0) - e^{-A₊(x)}/P(x)]/(ik) - (1/(ik)) ∫₀ˣ e^{-A₊} P'/P²` -/
lemma ibp1 {k : ℝ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hP : ∀ s ∈ Icc (0:ℝ) 1, PP M Mt s k ≠ 0) :
    ∫ s in (0:ℝ)..x, cexp (-Ap M Mt 0 s k) =
      ((PP M Mt 0 k)⁻¹ - cexp (-Ap M Mt 0 x k) * (PP M Mt x k)⁻¹) / (I * k) +
        (1 / (I * k)) * ∫ s in (0:ℝ)..x, cexp (-Ap M Mt 0 s k) * (-(P1 M Mt s k) / PP M Mt s k ^ 2) := by
  have hκ : I * (k : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.2 hk)
  have hsub : Icc 0 x ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hx.2
  have hP' : ∀ s ∈ Icc 0 x, PP M Mt s k ≠ 0 := fun s hs => hP s (hsub hs)
  have h := ibp_gen (A := fun s => Ap M Mt 0 s k) (Pf := fun s => PP M Mt s k)
    (u := fun s => (PP M Mt s k)⁻¹) (u' := fun s => -(P1 M Mt s k) / PP M Mt s k ^ 2) hκ hx.1
    (fun s => hasDerivAt_A M Mt k s) (cont_PP M Mt k).continuousOn
    (fun s hs => (hasDerivAt_PP M Mt k ⟨hs.1, hs.2.trans_le hx.2⟩).inv (hP' s (Ioo_subset_Icc_self hs)))
    ((cont_PP M Mt k).continuousOn.inv₀ hP')
    ((cont_P1 M Mt k).neg.continuousOn.div ((cont_PP M Mt k).pow 2).continuousOn
      fun s hs => pow_ne_zero 2 (hP' s hs))
  simp only [Ap_zero, neg_zero, Complex.exp_zero, one_mul] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le hx.1] at hs
  simp only [mul_inv_cancel₀ (hP' s hs), mul_one]

/-- second integration by parts: `∫₀ˣ e^{-A₊} P'/P²` with `u = P'/P³` -/
lemma ibp2 {P2 : ℝ → ℂ} (hP2c : Continuous P2) {k : ℝ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hP : ∀ s ∈ Icc (0:ℝ) 1, PP M Mt s k ≠ 0)
    (hP2 : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt (fun s => P1 M Mt s k) (P2 s) s) :
    ∫ s in (0:ℝ)..x, cexp (-Ap M Mt 0 s k) * (P1 M Mt s k / PP M Mt s k ^ 2) =
      (P1 M Mt 0 k / PP M Mt 0 k ^ 3 - cexp (-Ap M Mt 0 x k) * (P1 M Mt x k / PP M Mt x k ^ 3)) / (I * k) +
        (1 / (I * k)) * ∫ s in (0:ℝ)..x, cexp (-Ap M Mt 0 s k) *
          (P2 s / PP M Mt s k ^ 3 - 3 * P1 M Mt s k * P1 M Mt s k / PP M Mt s k ^ 4) := by
  have hκ : I * (k : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.2 hk)
  have hsub : Icc 0 x ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hx.2
  have hP' : ∀ s ∈ Icc 0 x, PP M Mt s k ≠ 0 := fun s hs => hP s (hsub hs)
  have hc3 : ContinuousOn (fun s => PP M Mt s k ^ 3) (Icc 0 x) := ((cont_PP M Mt k).pow 3).continuousOn
  have hc4 : ContinuousOn (fun s => PP M Mt s k ^ 4) (Icc 0 x) := ((cont_PP M Mt k).pow 4).continuousOn
  have hi3 : ContinuousOn (fun s => (PP M Mt s k ^ 3)⁻¹) (Icc 0 x) :=
    hc3.inv₀ fun s hs => pow_ne_zero 3 (hP' s hs)
  have hi4 : ContinuousOn (fun s => (PP M Mt s k ^ 4)⁻¹) (Icc 0 x) :=
    hc4.inv₀ fun s hs => pow_ne_zero 4 (hP' s hs)
  have hu : ContinuousOn (fun s => P1 M Mt s k / PP M Mt s k ^ 3) (Icc 0 x) :=
    ((cont_P1 M Mt k).continuousOn.mul hi3).congr fun s _ => div_eq_mul_inv _ _
  have hu' : ContinuousOn (fun s => P2 s / PP M Mt s k ^ 3 - 3 * P1 M Mt s k * P1 M Mt s k / PP M Mt s k ^ 4)
      (Icc 0 x) := by
    have a1 : ContinuousOn (fun s => P2 s * (PP M Mt s k ^ 3)⁻¹) (Icc 0 x) := hP2c.continuousOn.mul hi3
    have a2 : ContinuousOn (fun s => 3 * P1 M Mt s k * P1 M Mt s k * (PP M Mt s k ^ 4)⁻¹) (Icc 0 x) :=
      ((continuous_const.mul (cont_P1 M Mt k)).mul (cont_P1 M Mt k)).continuousOn.mul hi4
    exact (a1.sub a2).congr fun s _ => by simp only [div_eq_mul_inv, Pi.sub_apply]
  have h := ibp_gen (A := fun s => Ap M Mt 0 s k) (Pf := fun s => PP M Mt s k)
    (u := fun s => P1 M Mt s k / PP M Mt s k ^ 3)
    (u' := fun s => P2 s / PP M Mt s k ^ 3 - 3 * P1 M Mt s k * P1 M Mt s k / PP M Mt s k ^ 4) hκ hx.1
    (fun s => hasDerivAt_A M Mt k s) (cont_PP M Mt k).continuousOn
    (fun s hs => by
      have hs1 : s ∈ Ioo (0:ℝ) 1 := ⟨hs.1, hs.2.trans_le hx.2⟩
      have hne := hP' s (Ioo_subset_Icc_self hs)
      have h1 := (hP2 s hs1).div ((hasDerivAt_PP M Mt k hs1).pow 3) (pow_ne_zero 3 hne)
      refine h1.congr_deriv ?_
      simp only [Pi.pow_apply]; field_simp; ring)
    hu hu'
  simp only [Ap_zero, neg_zero, Complex.exp_zero, one_mul] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le hx.1] at hs
  have hne := hP' s hs
  congr 1; field_simp

/-- hypotheses for Proposition 3.7 (consequences of Chen's asymptotics) -/
structure DecHyp (M Mt : TS k0) (c3 Cr : ℝ) where
  P2 : ℝ → ℝ → ℂ
  cP2 : ∀ k, Continuous fun s => P2 s k
  dP2 : ∀ k, ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt (fun s => P1 M Mt s k) (P2 s k) s
  bP2 : ∀ s ∈ Icc (0:ℝ) 1, ∀ k, 1 ≤ |k| → |k| ≤ k0 → ‖P2 s k‖ ≤ c3
  a : ℝ → ℝ
  σ : ℝ → ℝ
  asym : ∀ x ∈ Icc (0:ℝ) 1, ∀ k, 1 ≤ |k| → |k| ≤ k0 →
    ‖cexp (-Ap M Mt 0 x k) * (PP M Mt x k)⁻¹ - a x * cexp (-(I * k * σ x))‖ ≤ Cr / |k|

lemma norm_div_pow_le {z w : ℂ} {A β : ℝ} (n : ℕ) (hz : ‖z‖ ≤ A) (hβ : 0 < β) (hw : β ≤ ‖w‖) :
    ‖z / w ^ n‖ ≤ A / β ^ n := by
  rw [norm_div, norm_pow]
  exact div_le_div₀ ((norm_nonneg _).trans hz) hz (pow_pos hβ n) (pow_le_pow_left₀ hβ.le hw n)

lemma kin {k : ℝ} (hk1 : 1 ≤ |k|) (hk2 : |k| ≤ k0) : k ∈ Icc (-k0) k0 := by
  rw [mem_Icc, ← abs_le]; exact hk2

section bounds
variable {M Mt} {b B c1 c2 : ℝ} (hM : ChenBd M b B c1 c2) (hMt : ChenBd Mt b B c1 c2)
include hM hMt

lemma PP_lower {s k : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hk : k ∈ Icc (-k0) k0) : 2 * b ≤ ‖PP M Mt s k‖ := by
  have := Complex.re_le_norm (M.p s k + Mt.p s k)
  simp only [Complex.add_re] at this
  show 2 * b ≤ ‖M.p s k + Mt.p s k‖
  linarith [hM.re_p s hs k hk, hMt.re_p s hs k hk]

lemma P1_upper {s k : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hk : k ∈ Icc (-k0) k0) : ‖P1 M Mt s k‖ ≤ 2 * c2 := by
  unfold P1
  exact (norm_add_le _ _).trans (by linarith [hM.der_p s hs k hk, hMt.der_p s hs k hk])

/-- the constant in `|∫₀ˣ e^{-A₊} P'/P²| ≤ C₂/|k|` -/
noncomputable def C2c (b c1 c2 c3 : ℝ) : ℝ :=
  2 * c2 / (2 * b) ^ 3 + c1 * (2 * c2 / (2 * b) ^ 3) + c1 * (c3 / (2 * b) ^ 3 + 3 * (2 * c2) * (2 * c2) / (2 * b) ^ 4)

omit hM hMt in
lemma c1_nonneg' (hM : ChenBd M b B c1 c2) (hMt : ChenBd Mt b B c1 c2) (hk0 : 0 ≤ k0) : 0 ≤ c1 :=
  le_trans (norm_nonneg _) (norm_exp_negAp M Mt hM hMt (t := 0) (s := 0) (k := 0)
    ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ ⟨by linarith, hk0⟩)

lemma W_bound {c3 Cr : ℝ} (H : DecHyp M Mt c3 Cr) (hb : 0 < b) {k : ℝ} (hk1 : 1 ≤ |k|) (hk2 : |k| ≤ k0)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖∫ s in (0:ℝ)..x, cexp (-Ap M Mt 0 s k) * (P1 M Mt s k / PP M Mt s k ^ 2)‖ ≤ C2c b c1 c2 c3 / |k| := by
  have hkI := kin hk1 hk2
  have hk : k ≠ 0 := by intro h; rw [h, abs_zero] at hk1; linarith
  have hkp : 0 < |k| := by linarith
  have h2b : 0 < 2 * b := by linarith
  have hP : ∀ s ∈ Icc (0:ℝ) 1, PP M Mt s k ≠ 0 := fun s hs h => by
    have := PP_lower hM hMt hs hkI; rw [h, norm_zero] at this; linarith
  have hc1 : 0 ≤ c1 := c1_nonneg' hM hMt (by linarith [abs_nonneg k])
  rw [ibp2 M Mt (H.cP2 k) hk hx hP (H.dP2 k)]
  have hκ : ‖I * (k : ℂ)‖ = |k| := by simp
  set U0 := 2 * c2 / (2 * b) ^ 3
  set U1 := c3 / (2 * b) ^ 3 + 3 * (2 * c2) * (2 * c2) / (2 * b) ^ 4
  have hu : ∀ s ∈ Icc (0:ℝ) 1, ‖P1 M Mt s k / PP M Mt s k ^ 3‖ ≤ U0 := fun s hs =>
    norm_div_pow_le 3 (P1_upper hM hMt hs hkI) h2b (PP_lower hM hMt hs hkI)
  have hu' : ∀ s ∈ Icc (0:ℝ) 1, ‖H.P2 s k / PP M Mt s k ^ 3 - 3 * P1 M Mt s k * P1 M Mt s k / PP M Mt s k ^ 4‖ ≤ U1 :=
    fun s hs => by
      refine (norm_sub_le _ _).trans (add_le_add (norm_div_pow_le 3 (H.bP2 s hs k hk1 hk2) h2b
        (PP_lower hM hMt hs hkI)) (norm_div_pow_le 4 ?_ h2b (PP_lower hM hMt hs hkI)))
      have hP1 := P1_upper hM hMt hs hkI
      rw [norm_mul, norm_mul]
      have : ‖(3:ℂ)‖ = 3 := by simp
      rw [this]
      have h0 := norm_nonneg (P1 M Mt s k)
      have : 0 ≤ 2 * c2 := h0.trans hP1
      have h3 := mul_le_mul hP1 hP1 h0 this
      nlinarith
  have hn1 : ‖(P1 M Mt 0 k / PP M Mt 0 k ^ 3 - cexp (-Ap M Mt 0 x k) * (P1 M Mt x k / PP M Mt x k ^ 3))‖ ≤
      U0 + c1 * U0 := by
    refine (norm_sub_le _ _).trans (add_le_add (hu 0 ⟨le_rfl, zero_le_one⟩) ?_)
    rw [norm_mul]
    exact mul_le_mul (norm_exp_negAp M Mt hM hMt ⟨le_rfl, zero_le_one⟩ hx hkI) (hu x hx) (norm_nonneg _) hc1
  have hn2 : ‖∫ s in (0:ℝ)..x, cexp (-Ap M Mt 0 s k) *
      (H.P2 s k / PP M Mt s k ^ 3 - 3 * P1 M Mt s k * P1 M Mt s k / PP M Mt s k ^ 4)‖ ≤ c1 * U1 := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x) (C := c1 * U1)
      (f := fun s => cexp (-Ap M Mt 0 s k) *
        (H.P2 s k / PP M Mt s k ^ 3 - 3 * P1 M Mt s k * P1 M Mt s k / PP M Mt s k ^ 4)) (fun s hs => by
        rw [uIoc_of_le hx.1] at hs
        have hs1 : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le, hs.2.trans hx.2⟩
        rw [norm_mul]
        exact mul_le_mul (norm_exp_negAp M Mt hM hMt ⟨le_rfl, zero_le_one⟩ hs1 hkI) (hu' s hs1)
          (norm_nonneg _) hc1)
    refine this.trans ?_
    have hU1 : 0 ≤ c1 * U1 := mul_nonneg hc1 (le_trans (norm_nonneg _) (hu' 0 ⟨le_rfl, zero_le_one⟩))
    have : |x - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg hx.1]; exact hx.2
    nlinarith
  refine (norm_add_le _ _).trans ?_
  simp only [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, norm_one]
  have e : C2c b c1 c2 c3 / |k| = (U0 + c1 * U0) / |k| + 1 / |k| * (c1 * U1) := by
    simp only [C2c, U0, U1]; field_simp
  rw [e]
  gcongr

end bounds

section dec
variable {M Mt} {b B c1 c2 c3 Cr : ℝ} (hM : ChenBd M b B c1 c2) (hMt : ChenBd Mt b B c1 c2)
  (H : DecHyp M Mt c3 Cr) (hb : 0 < b)
include hM hMt H hb

/-- the pointwise remainder for one frequency `1 ≤ |k| ≤ k₀` -/
lemma rem_pt (ε : ℂ) {k : ℝ} (hk1 : 1 ≤ |k|) (hk2 : |k| ≤ k0) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖ε * (∫ s in (0:ℝ)..x, cexp (-Ap M Mt 0 s k)) - ε * (I * k)⁻¹ * (PP M Mt 0 k)⁻¹ +
        ε * (I * k)⁻¹ * (H.a x * cexp (-(I * k * H.σ x)))‖ ≤
      ‖ε‖ * ((Cr + C2c b c1 c2 c3) / |k| ^ 2) := by
  have hkI := kin hk1 hk2
  have hk : k ≠ 0 := by intro h; rw [h, abs_zero] at hk1; linarith
  have hkp : 0 < |k| := by linarith
  have hP : ∀ s ∈ Icc (0:ℝ) 1, PP M Mt s k ≠ 0 := fun s hs h => by
    have := PP_lower hM hMt hs hkI; rw [h, norm_zero] at this; linarith
  have hκ : I * (k : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.2 hk)
  rw [ibp1 M Mt hk hx hP]
  set W := ∫ s in (0:ℝ)..x, cexp (-Ap M Mt 0 s k) * (P1 M Mt s k / PP M Mt s k ^ 2)
  have hneg : ∫ s in (0:ℝ)..x, cexp (-Ap M Mt 0 s k) * (-(P1 M Mt s k) / PP M Mt s k ^ 2) = -W := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ => by ring
  rw [hneg]
  set D := cexp (-Ap M Mt 0 x k) * (PP M Mt x k)⁻¹ - H.a x * cexp (-(I * k * H.σ x))
  have e : ε * (((PP M Mt 0 k)⁻¹ - cexp (-Ap M Mt 0 x k) * (PP M Mt x k)⁻¹) / (I * k) + 1 / (I * k) * -W) -
      ε * (I * k)⁻¹ * (PP M Mt 0 k)⁻¹ + ε * (I * k)⁻¹ * (H.a x * cexp (-(I * k * H.σ x))) =
      -(ε * (I * k)⁻¹ * (D + W)) := by
    simp only [D]; field_simp; ring
  rw [e, norm_neg, norm_mul, norm_mul, norm_inv]
  have hκn : ‖I * (k : ℂ)‖ = |k| := by simp
  rw [hκn]
  have hD := H.asym x hx k hk1 hk2
  have hW := W_bound hM hMt H hb hk1 hk2 hx
  have : ‖D + W‖ ≤ (Cr + C2c b c1 c2 c3) / |k| := by
    refine (norm_add_le _ _).trans ?_; rw [add_div]; exact add_le_add hD hW
  calc ‖ε‖ * |k|⁻¹ * ‖D + W‖ ≤ ‖ε‖ * |k|⁻¹ * ((Cr + C2c b c1 c2 c3) / |k|) := by gcongr
    _ = ‖ε‖ * ((Cr + C2c b c1 c2 c3) / |k| ^ 2) := by field_simp

end dec

/-- the inner integral `J(x,k) = ∫₀ˣ e^{-A₊(0,s;k)} ds` -/
noncomputable def Jx (x k : ℝ) : ℂ := ∫ s in (0:ℝ)..x, cexp (-Ap M Mt 0 s k)

lemma cont_Jx (x : ℝ) : Continuous fun k => Jx M Mt x k :=
  continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    ((Complex.continuous_exp.comp ((cont_Ap_0 M Mt).comp continuous_swap).neg).congr fun _ => rfl) 0 x

/-- integral over `1 ≤ |k| ≤ k₀` -/
noncomputable def Hi (φ : ℝ → ℂ) : ℂ := (∫ k in -k0..(-1), φ k) + ∫ k in (1:ℝ)..k0, φ k
noncomputable def HiR (φ : ℝ → ℝ) : ℝ := (∫ k in -k0..(-1), φ k) + ∫ k in (1:ℝ)..k0, φ k

/-- `ℓ(ε)` without the factor `2/π`: `∫_{1≤|k|≤k₀} ε/(ik P(0,k))` -/
noncomputable def ell (e : ℝ → ℂ) : ℂ := Hi (k0 := k0) fun k => e k * (I * k)⁻¹ * (PP M Mt 0 k)⁻¹

section dec2
variable {M Mt} {b B c1 c2 c3 Cr : ℝ} (hM : ChenBd M b B c1 c2) (hMt : ChenBd Mt b B c1 c2)
  (H : DecHyp M Mt c3 Cr) (hb : 0 < b) {e : ℝ → ℂ} (he : Continuous e)
include hM hMt H hb he

lemma piece {α β : ℝ} (hαβ : α ≤ β) (hreg : ∀ k ∈ Icc α β, 1 ≤ |k| ∧ |k| ≤ k0)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖(∫ k in α..β, e k * Jx M Mt x k) - (∫ k in α..β, e k * (I * k)⁻¹ * (PP M Mt 0 k)⁻¹) +
        ∫ k in α..β, e k * (I * k)⁻¹ * (H.a x * cexp (-(I * k * H.σ x)))‖ ≤
      ∫ k in α..β, ‖e k‖ * ((Cr + C2c b c1 c2 c3) / |k| ^ 2) := by
  have hreg' : ∀ k ∈ uIcc α β, 1 ≤ |k| ∧ |k| ≤ k0 := fun k hk => hreg k (by rwa [uIcc_of_le hαβ] at hk)
  have hk0 : ∀ k ∈ uIcc α β, (k : ℂ) ≠ 0 := fun k hk => by
    have := (hreg' k hk).1; exact ofReal_ne_zero.2 fun h => by rw [h, abs_zero] at this; linarith
  have hkk : ∀ k ∈ uIcc α β, |k| ≠ 0 := fun k hk => by have := (hreg' k hk).1; positivity
  have hIk : ContinuousOn (fun k : ℝ => (I * k)⁻¹) (uIcc α β) :=
    (continuous_const.mul continuous_ofReal).continuousOn.inv₀ fun k hk => mul_ne_zero I_ne_zero (hk0 k hk)
  have hP0 : ContinuousOn (fun k => (PP M Mt 0 k)⁻¹) (uIcc α β) := by
    refine ((M.cp.comp (continuous_const.prodMk continuous_id)).add
      (Mt.cp.comp (continuous_const.prodMk continuous_id))).continuousOn.inv₀ fun k hk h => ?_
    have := PP_lower hM hMt (s := 0) ⟨le_rfl, zero_le_one⟩ (kin (hreg' k hk).1 (hreg' k hk).2)
    simp only [PP] at this; rw [show M.p 0 k + Mt.p 0 k = 0 from h, norm_zero] at this; linarith
  have i1 : IntervalIntegrable (fun k => e k * Jx M Mt x k) volume α β :=
    (he.mul (cont_Jx M Mt x)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun k => e k * (I * k)⁻¹ * (PP M Mt 0 k)⁻¹) volume α β :=
    ((he.continuousOn.mul hIk).mul hP0).intervalIntegrable
  have i3 : IntervalIntegrable (fun k => e k * (I * k)⁻¹ * (H.a x * cexp (-(I * k * H.σ x)))) volume α β :=
    ((he.continuousOn.mul hIk).mul (continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.mul continuous_ofReal).mul continuous_const).neg)).continuousOn).intervalIntegrable
  rw [← intervalIntegral.integral_sub i1 i2, ← intervalIntegral.integral_add (i1.sub i2) i3]
  refine intervalIntegral.norm_integral_le_of_norm_le hαβ (ae_of_all _ fun k hk => ?_) ?_
  · have hk := hreg k ⟨hk.1.le, hk.2⟩
    exact rem_pt hM hMt H hb (e k) hk.1 hk.2 hx
  · refine ContinuousOn.intervalIntegrable ?_
    exact he.norm.continuousOn.mul (continuousOn_const.div (continuous_abs.pow 2).continuousOn
      fun k hk => pow_ne_zero 2 (hkk k hk))

lemma low_part (hk0 : 1 ≤ k0) (hc2 : 0 ≤ c2) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖∫ k in (-1:ℝ)..1, e k * Jx M Mt x k‖ ≤ Cosc b c1 c2 * ∫ k in (-1:ℝ)..1, ‖e k‖ := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) (ae_of_all _ fun k hk => ?_)
    ((continuous_const.mul he.norm).intervalIntegrable _ _)
  have hkI : k ∈ Icc (-k0) k0 := ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have h1 := osc_bound M Mt hM hMt hb hc2 hx hkI
  have hm : max 1 |k| = 1 := max_eq_left (abs_le.2 ⟨hk.1.le, hk.2⟩)
  rw [hm, div_one, mul_one] at h1
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-- **Proposition 3.7** (pointwise structure): `E(x) - ℓ(ε) = -a(x) ĝ(σ(x)) + R(x)` with
`|R(x)| ≤ C‖ε‖_{L¹(-1,1)} + C ∫_{1≤|k|≤k₀} |ε|/k²`. Here `E`, `ℓ` are without the factor `2/π`. -/
theorem decomp (hk0 : 1 ≤ k0) (hc2 : 0 ≤ c2) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖EdE M Mt e x - ell M Mt e +
        Hi (k0 := k0) (fun k => e k * (I * k)⁻¹ * (H.a x * cexp (-(I * k * H.σ x))))‖ ≤
      Cosc b c1 c2 * (∫ k in (-1:ℝ)..1, ‖e k‖) +
        HiR (k0 := k0) (fun k => ‖e k‖ * ((Cr + C2c b c1 c2 c3) / |k| ^ 2)) := by
  have hF : Continuous fun k => e k * Jx M Mt x k := he.mul (cont_Jx M Mt x)
  have hsplit : EdE M Mt e x = (∫ k in -k0..(-1), e k * Jx M Mt x k) +
      (∫ k in (-1:ℝ)..1, e k * Jx M Mt x k) + ∫ k in (1:ℝ)..k0, e k * Jx M Mt x k := by
    unfold EdE
    rw [intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)]
    rfl
  have p1 := piece hM hMt H hb he (α := -k0) (β := -1) (by linarith) (fun k hk => by
    constructor <;> rw [abs_of_neg (by linarith [hk.2])] <;> linarith [hk.1, hk.2]) hx
  have p2 := piece hM hMt H hb he (α := 1) (β := k0) hk0 (fun k hk => by
    constructor <;> rw [abs_of_pos (by linarith [hk.1])] <;> linarith [hk.1, hk.2]) hx
  have hl := low_part hM hMt H hb he hk0 hc2 hx
  rw [hsplit]
  unfold ell Hi HiR
  set a1 := ∫ k in -k0..(-1), e k * Jx M Mt x k
  set a2 := ∫ k in (-1:ℝ)..1, e k * Jx M Mt x k
  set a3 := ∫ k in (1:ℝ)..k0, e k * Jx M Mt x k
  have e1 : a1 + a2 + a3 - ((∫ k in -k0..(-1), e k * (I * k)⁻¹ * (PP M Mt 0 k)⁻¹) +
      ∫ k in (1:ℝ)..k0, e k * (I * k)⁻¹ * (PP M Mt 0 k)⁻¹) +
      ((∫ k in -k0..(-1), e k * (I * k)⁻¹ * (H.a x * cexp (-(I * k * H.σ x)))) +
        ∫ k in (1:ℝ)..k0, e k * (I * k)⁻¹ * (H.a x * cexp (-(I * k * H.σ x)))) =
      a2 + ((a1 - (∫ k in -k0..(-1), e k * (I * k)⁻¹ * (PP M Mt 0 k)⁻¹) +
        ∫ k in -k0..(-1), e k * (I * k)⁻¹ * (H.a x * cexp (-(I * k * H.σ x))))) +
      ((a3 - (∫ k in (1:ℝ)..k0, e k * (I * k)⁻¹ * (PP M Mt 0 k)⁻¹) +
        ∫ k in (1:ℝ)..k0, e k * (I * k)⁻¹ * (H.a x * cexp (-(I * k * H.σ x))))) := by ring
  rw [e1]
  have := norm_add_le (a2 + ((a1 - (∫ k in -k0..(-1), e k * (I * k)⁻¹ * (PP M Mt 0 k)⁻¹) +
        ∫ k in -k0..(-1), e k * (I * k)⁻¹ * (H.a x * cexp (-(I * k * H.σ x))))))
      ((a3 - (∫ k in (1:ℝ)..k0, e k * (I * k)⁻¹ * (PP M Mt 0 k)⁻¹) +
        ∫ k in (1:ℝ)..k0, e k * (I * k)⁻¹ * (H.a x * cexp (-(I * k * H.σ x)))))
  have := norm_add_le a2 ((a1 - (∫ k in -k0..(-1), e k * (I * k)⁻¹ * (PP M Mt 0 k)⁻¹) +
        ∫ k in -k0..(-1), e k * (I * k)⁻¹ * (H.a x * cexp (-(I * k * H.σ x)))))
  simp only at p1 p2 ⊢
  linarith

end dec2

/-! ### the main part `a(x) ĝ(σ(x))` -/

/-- a continuous version of `1/(ik)` on `|k| ≥ 1` -/
noncomputable def gk (k : ℝ) : ℂ := -(I * k) * (((max 1 |k|) ^ 2 : ℝ) : ℂ)⁻¹

lemma cont_gk : Continuous gk := by
  unfold gk
  refine (continuous_const.mul continuous_ofReal).neg.mul ?_
  refine (continuous_ofReal.comp ((continuous_const.max continuous_abs).pow 2)).inv₀ fun k => ?_
  have : (0:ℝ) < max 1 |k| := lt_of_lt_of_le one_pos (le_max_left _ _)
  exact ofReal_ne_zero.2 (pow_ne_zero 2 this.ne')

lemma gk_eq {k : ℝ} (hk : 1 ≤ |k|) : (I * k)⁻¹ = gk k := by
  have hk0 : k ≠ 0 := by intro h; rw [h, abs_zero] at hk; linarith
  unfold gk
  rw [max_eq_right hk, sq_abs]
  push_cast
  field_simp
  rw [I_sq]; ring

/-- `ĝ(σ) = ∫_{1≤|k|≤k₀} g(k) e^{-ikσ} dk`, `g = ε/(ik)` -/
noncomputable def ghat (e : ℝ → ℂ) (σv : ℝ) : ℂ := Hi (k0 := k0) fun k => e k * gk k * cexp (-(I * k * σv))

lemma cont_ghat {e : ℝ → ℂ} (he : Continuous e) : Continuous (ghat (k0 := k0) e) := by
  have hF : Continuous (Function.uncurry fun (σv k : ℝ) => e k * gk k * cexp (-(I * k * σv))) :=
    ((he.comp continuous_snd).mul (cont_gk.comp continuous_snd)).mul (Complex.continuous_exp.comp
      ((continuous_const.mul (continuous_ofReal.comp continuous_snd)).mul
        (continuous_ofReal.comp continuous_fst)).neg)
  exact (continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hF _ _).add
    (continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hF _ _)

lemma hi_congr {φ ψ : ℝ → ℂ} (hk0 : 1 ≤ k0) (h : ∀ k, 1 ≤ |k| → |k| ≤ k0 → φ k = ψ k) :
    Hi (k0 := k0) φ = Hi (k0 := k0) ψ := by
  unfold Hi
  congr 1
  · refine intervalIntegral.integral_congr fun k hk => ?_
    rw [uIcc_of_le (by linarith)] at hk
    exact h k (by rw [abs_of_neg (by linarith [hk.2])]; linarith [hk.2])
      (by rw [abs_of_neg (by linarith [hk.2])]; linarith [hk.1])
  · refine intervalIntegral.integral_congr fun k hk => ?_
    rw [uIcc_of_le hk0] at hk
    exact h k (by rw [abs_of_pos (by linarith [hk.1])]; linarith [hk.1])
      (by rw [abs_of_pos (by linarith [hk.1])]; linarith [hk.2])

lemma main_eq {e : ℝ → ℂ} (hk0 : 1 ≤ k0) (a σv : ℝ) :
    Hi (k0 := k0) (fun k => e k * (I * k)⁻¹ * (a * cexp (-(I * k * σv)))) = a * ghat (k0 := k0) e σv := by
  rw [hi_congr hk0 (ψ := fun k => (a : ℂ) * (e k * gk k * cexp (-(I * k * σv)))) fun k hk _ => by
    rw [gk_eq hk]; ring]
  unfold ghat Hi
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mul_add]

/-- change of variables `σ = σ(x)`, `σ' ≥ σ₀ > 0` -/
lemma cov_le {σ σd f : ℝ → ℝ} {σ0 : ℝ} (hσ0 : 0 < σ0) (hσ : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt σ (σd x) x)
    (hσd : ContinuousOn σd (uIcc 0 1)) (hlow : ∀ x ∈ Icc (0:ℝ) 1, σ0 ≤ σd x) (hf : Continuous f)
    (hf0 : ∀ y, 0 ≤ f y) :
    ∫ x in (0:ℝ)..1, f (σ x) ≤ (1 / σ0) * ∫ y in σ 0..σ 1, f y := by
  rw [← intervalIntegral.integral_comp_mul_deriv hσ hσd hf, ← intervalIntegral.integral_const_mul]
  have hσc : ContinuousOn σ (uIcc 0 1) := fun x hx => (hσ x hx).continuousAt.continuousWithinAt
  refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun x hx => ?_
  · exact (hf.comp_continuousOn hσc).intervalIntegrable
  · exact (continuousOn_const.mul ((hf.comp_continuousOn hσc).mul hσd)).intervalIntegrable
  · simp only [Function.comp]
    have h1 := hlow x hx
    have h2 := hf0 (σ x)
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hσ0]
    nlinarith

lemma int_rpow_le {q k0 : ℝ} (hq : 1 < q) (hk0 : 1 ≤ k0) :
    ∫ k in (1:ℝ)..k0, k ^ (-q) ≤ 1 / (q - 1) := by
  rw [integral_rpow (Or.inr ⟨by linarith, by
    rw [uIcc_of_le hk0]; intro h; linarith [h.1]⟩)]
  rw [Real.one_rpow, show -q + 1 = -(q - 1) by ring]
  have h1 : 0 < k0 ^ (-(q - 1)) := Real.rpow_pos_of_pos (by linarith) _
  have : (k0 ^ (-(q - 1)) - 1) / -(q - 1) = (1 - k0 ^ (-(q - 1))) / (q - 1) := by
    rw [div_neg, ← neg_div, neg_sub]
  rw [this]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- `∫_{1≤|k|≤k₀} φ ≤ 2 A/(q-1)` when `φ(k) ≤ A |k|^{-q}` -/
lemma hiR_pow_le {φ : ℝ → ℝ} {q A : ℝ} (hφ : ∀ k, 1 ≤ |k| → ContinuousAt φ k) (hq : 1 < q) (hA : 0 ≤ A)
    (hk0 : 1 ≤ k0) (hb : ∀ k, 1 ≤ |k| → |k| ≤ k0 → φ k ≤ A * |k| ^ (-q)) :
    HiR (k0 := k0) φ ≤ 2 * (A / (q - 1)) := by
  have hint := int_rpow_le hq hk0
  have hcp : ContinuousOn (fun k : ℝ => A * |k| ^ (-q)) (uIcc 1 k0) := by
    refine continuousOn_const.mul ?_
    exact ContinuousOn.rpow_const continuous_abs.continuousOn fun k hk => Or.inl (by
      rw [uIcc_of_le hk0] at hk; rw [abs_of_pos (by linarith [hk.1])]; linarith [hk.1])
  have hφ1 : ContinuousOn φ (uIcc 1 k0) := fun k hk => (hφ k (by
    rw [uIcc_of_le hk0] at hk; rw [abs_of_pos (by linarith [hk.1])]; exact hk.1)).continuousWithinAt
  have hφ2 : ContinuousOn (fun k => φ (-k)) (uIcc 1 k0) := fun k hk => ((hφ (-k) (by
    rw [uIcc_of_le hk0] at hk; rw [abs_neg, abs_of_pos (by linarith [hk.1])]; exact hk.1)).comp
      continuous_neg.continuousAt).continuousWithinAt
  have hJ : ∫ k in (1:ℝ)..k0, A * |k| ^ (-q) ≤ A / (q - 1) := by
    rw [intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_congr (g := fun k : ℝ => k ^ (-q)) fun k hk => by
      rw [uIcc_of_le hk0] at hk; simp only [abs_of_pos (show (0:ℝ) < k by linarith [hk.1])]]
    have := mul_le_mul_of_nonneg_left hint hA
    rwa [mul_one_div] at this
  have h1 : ∫ k in (1:ℝ)..k0, φ k ≤ A / (q - 1) :=
    (intervalIntegral.integral_mono_on hk0 hφ1.intervalIntegrable hcp.intervalIntegrable
      fun k hk => hb k (by rw [abs_of_pos (by linarith [hk.1])]; exact hk.1)
        (by rw [abs_of_pos (by linarith [hk.1])]; exact hk.2)).trans hJ
  have h2 : ∫ k in -k0..(-1), φ k ≤ A / (q - 1) := by
    have e := intervalIntegral.integral_comp_neg (a := 1) (b := k0) φ
    rw [← e]
    refine (intervalIntegral.integral_mono_on hk0 hφ2.intervalIntegrable
      hcp.intervalIntegrable fun k hk => ?_).trans hJ
    have := hb (-k) (by rw [abs_neg, abs_of_pos (by linarith [hk.1])]; exact hk.1)
      (by rw [abs_neg, abs_of_pos (by linarith [hk.1])]; exact hk.2)
    rwa [abs_neg] at this
  unfold HiR; linarith

lemma cont_Jx2 (M Mt : TS k0) : Continuous fun z : ℝ × ℝ => Jx M Mt z.1 z.2 := by
  have hf : Continuous (Function.uncurry fun (z : ℝ × ℝ) (s : ℝ) => cexp (-Ap M Mt 0 s z.2)) :=
    Complex.continuous_exp.comp ((cont_Ap_0 M Mt).comp (continuous_snd.prodMk
      (continuous_snd.comp continuous_fst))).neg
  exact continuous_parametric_intervalIntegral_of_continuous (μ := volume) (a₀ := 0) hf continuous_fst

lemma cont_EdE (M Mt : TS k0) {e : ℝ → ℂ} (he : Continuous e) : Continuous (EdE M Mt e) := by
  have : Continuous (Function.uncurry fun (x k : ℝ) => e k * Jx M Mt x k) :=
    (he.comp continuous_snd).mul (cont_Jx2 M Mt)
  exact continuous_parametric_intervalIntegral_of_continuous' (μ := volume) this _ _

lemma rpow_add_le_max {u v p : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 ≤ p) :
    (u / 2 + v) ^ p ≤ u ^ p + (2 * v) ^ p := by
  rcases le_total u (2 * v) with h | h
  · have : u / 2 + v ≤ 2 * v := by linarith
    have := Real.rpow_le_rpow (by positivity) this hp
    linarith [Real.rpow_nonneg hu p]
  · have : u / 2 + v ≤ u := by linarith
    have := Real.rpow_le_rpow (by positivity) this hp
    linarith [Real.rpow_nonneg (by positivity : 0 ≤ 2 * v) p]

/-- the constant of Proposition 3.7 in `L^p` -/
noncomputable def Cdec (b c1 c2 c3 Cr σ0 : ℝ) : ℝ :=
  2 * max 1 (2 * π / σ0) + 2 * (Cosc b c1 c2 + Cr + C2c b c1 c2 c3)

section decLp
variable {M Mt} {b B c1 c2 c3 Cr : ℝ} (hM : ChenBd M b B c1 c2) (hMt : ChenBd Mt b B c1 c2)
  (H : DecHyp M Mt c3 Cr) (hb : 0 < b) {e : ℝ → ℂ} (he : Continuous e)
include hM hMt H hb he

set_option maxHeartbeats 1000000 in
/-- **Proposition 3.7** (`L^p` form, `|ε| ≤ δ`): `‖E - ℓ(ε)‖_{L^p(0,1)} ≤ C p δ`, `C` independent of
`p` and `k₀`. The Hausdorff–Young inequality for `g = ε/(ik)` enters as the hypothesis `hHY`. -/
theorem decomp_Lp (hk0 : 1 ≤ k0) (hc2 : 0 ≤ c2) {p δ σ0 : ℝ} (hp : 2 ≤ p)
    (hδ : ∀ k ∈ Icc (-k0) k0, ‖e k‖ ≤ δ) (ha : ∀ x ∈ Icc (0:ℝ) 1, |H.a x| ≤ 1 / 2)
    {σd : ℝ → ℝ} (hσ : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt H.σ (σd x) x) (hσd : ContinuousOn σd (uIcc 0 1))
    (hσ0 : 0 < σ0) (hlow : ∀ x ∈ Icc (0:ℝ) 1, σ0 ≤ σd x)
    (hHY : ∫ y in H.σ 0..H.σ 1, ‖ghat (k0 := k0) e y‖ ^ p ≤
      2 * π * (HiR (k0 := k0) fun k => ‖e k * gk k‖ ^ (p / (p - 1))) ^ (p - 1)) :
    (∫ x in (0:ℝ)..1, ‖EdE M Mt e x - ell M Mt e‖ ^ p) ^ (1 / p) ≤ Cdec b c1 c2 c3 Cr σ0 * p * δ := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hδ0 : 0 ≤ δ := le_trans (norm_nonneg _) (hδ 0 ⟨by linarith, by linarith⟩)
  have h1k : (1:ℝ) ≤ |1| ∧ |(1:ℝ)| ≤ k0 := by simp [hk0]
  have hc1 : 0 ≤ c1 := c1_nonneg' hM hMt (by linarith)
  have hCr : 0 ≤ Cr := by
    have := H.asym 0 ⟨le_rfl, zero_le_one⟩ 1 h1k.1 h1k.2
    simp only [abs_one, div_one] at this; exact (norm_nonneg _).trans this
  have hc3 : 0 ≤ c3 := (norm_nonneg _).trans (H.bP2 0 ⟨le_rfl, zero_le_one⟩ 1 h1k.1 h1k.2)
  have hC2 : 0 ≤ C2c b c1 c2 c3 := by unfold C2c; positivity
  have hCo : 0 ≤ Cosc b c1 c2 := by unfold Cosc; positivity
  set R0 := Cosc b c1 c2 * (2 * δ) + (Cr + C2c b c1 c2 c3) * (2 * δ)
  -- pointwise bound
  have hpt : ∀ x ∈ Icc (0:ℝ) 1, ‖EdE M Mt e x - ell M Mt e‖ ≤ ‖ghat (k0 := k0) e (H.σ x)‖ / 2 + R0 := by
    intro x hx
    have hd := decomp hM hMt H hb he hk0 hc2 hx
    rw [main_eq hk0] at hd
    have hlow1 : ∫ k in (-1:ℝ)..1, ‖e k‖ ≤ 2 * δ := by
      have := intervalIntegral.integral_mono_on (a := -1) (b := 1) (by norm_num)
        (he.norm.intervalIntegrable (μ := volume) _ _) (intervalIntegrable_const (c := δ))
        fun k hk => hδ k ⟨by linarith [hk.1], by linarith [hk.2]⟩
      simp at this; linarith
    have hhi : HiR (k0 := k0) (fun k => ‖e k‖ * ((Cr + C2c b c1 c2 c3) / |k| ^ 2)) ≤
        (Cr + C2c b c1 c2 c3) * (2 * δ) := by
      have := hiR_pow_le (k0 := k0) (q := 2) (A := (Cr + C2c b c1 c2 c3) * δ)
        (φ := fun k => ‖e k‖ * ((Cr + C2c b c1 c2 c3) / |k| ^ 2)) (fun k hk =>
          he.norm.continuousAt.mul (continuousAt_const.div (continuous_abs.pow 2).continuousAt
            (pow_pos (by linarith : (0:ℝ) < |k|) 2).ne')) one_lt_two (by positivity) hk0 (fun k hk1 hk2 => by
          have hkp : 0 < |k| := by linarith
          rw [Real.rpow_neg hkp.le, Real.rpow_two, mul_div_assoc', div_eq_mul_inv]
          have := hδ k (kin hk1 hk2)
          rw [show (Cr + C2c b c1 c2 c3) * δ * (|k| ^ 2)⁻¹ = δ * (Cr + C2c b c1 c2 c3) * (|k| ^ 2)⁻¹ by ring]
          gcongr)
      rw [show (2:ℝ) - 1 = 1 by norm_num, div_one] at this
      linarith
    have hn : ‖EdE M Mt e x - ell M Mt e + (H.a x : ℂ) * ghat (k0 := k0) e (H.σ x)‖ ≤ R0 := by
      refine hd.trans ?_
      have := mul_le_mul_of_nonneg_left hlow1 hCo
      linarith
    have hag : ‖(H.a x : ℂ) * ghat (k0 := k0) e (H.σ x)‖ ≤ ‖ghat (k0 := k0) e (H.σ x)‖ / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have := ha x hx
      nlinarith [norm_nonneg (ghat (k0 := k0) e (H.σ x))]
    set Y := EdE M Mt e x - ell M Mt e
    set Z := (H.a x : ℂ) * ghat (k0 := k0) e (H.σ x)
    have hYZ : ‖Y‖ ≤ ‖Y + Z‖ + ‖Z‖ := by
      have h := norm_sub_le (Y + Z) Z
      rwa [add_sub_cancel_right] at h
    linarith
  -- integrate
  have hσc : ContinuousOn H.σ (uIcc 0 1) := fun x hx => (hσ x hx).continuousAt.continuousWithinAt
  have hgc := cont_ghat (k0 := k0) he
  have hR0 : 0 ≤ R0 := by positivity
  have hI1 : ∫ x in (0:ℝ)..1, ‖EdE M Mt e x - ell M Mt e‖ ^ p ≤
      ∫ x in (0:ℝ)..1, (‖ghat (k0 := k0) e (H.σ x)‖ ^ p + (2 * R0) ^ p) := by
    refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun x hx => ?_
    · exact (((cont_EdE M Mt he).sub continuous_const).norm.rpow_const fun _ => Or.inr hp0.le).intervalIntegrable _ _
    · exact (((hgc.norm.rpow_const fun _ => Or.inr hp0.le).comp_continuousOn hσc).add
        continuousOn_const).intervalIntegrable
    · refine (Real.rpow_le_rpow (norm_nonneg _) (hpt x hx) hp0.le).trans ?_
      exact rpow_add_le_max (norm_nonneg _) hR0 hp0.le
  rw [intervalIntegral.integral_add (f := fun x => ‖ghat (k0 := k0) e (H.σ x)‖ ^ p)
    (g := fun _ => (2 * R0) ^ p) (((hgc.norm.rpow_const fun _ => Or.inr hp0.le).comp_continuousOn
    hσc).intervalIntegrable) intervalIntegrable_const] at hI1
  simp only [intervalIntegral.integral_const, sub_zero, one_smul, smul_eq_mul, one_mul] at hI1
  have hcov := cov_le hσ0 hσ hσd hlow (hgc.norm.rpow_const fun _ => Or.inr hp0.le)
    (fun y => Real.rpow_nonneg (norm_nonneg _) p)
  -- Hausdorff–Young side
  set q := p / (p - 1)
  have hq1 : 1 < q := by rw [lt_div_iff₀ hp1]; linarith
  have hqm : q - 1 = 1 / (p - 1) := by simp only [q]; field_simp; ring
  set G := HiR (k0 := k0) fun k => ‖e k * gk k‖ ^ q
  have hG0 : 0 ≤ G := add_nonneg (intervalIntegral.integral_nonneg (by linarith) fun _ _ => by positivity)
    (intervalIntegral.integral_nonneg hk0 fun _ _ => by positivity)
  have hG : G ≤ 2 * (p - 1) * δ ^ q := by
    have := hiR_pow_le (k0 := k0) (q := q) (A := δ ^ q) (φ := fun k => ‖e k * gk k‖ ^ q)
      (fun k _ => ((he.mul cont_gk).norm.rpow_const fun _ => Or.inr (by linarith)).continuousAt) hq1
      (by positivity) hk0 (fun k hk1 hk2 => by
        have hkp : 0 < |k| := by linarith
        rw [← gk_eq hk1, norm_mul, norm_inv, show ‖I * (k : ℂ)‖ = |k| by simp,
          Real.mul_rpow (norm_nonneg _) (inv_nonneg.2 hkp.le), Real.inv_rpow hkp.le, Real.rpow_neg hkp.le]
        gcongr; exact hδ k (kin hk1 hk2))
    rw [hqm] at this
    have e2 : 2 * (δ ^ q / (1 / (p - 1))) = 2 * (p - 1) * δ ^ q := by field_simp
    linarith
  have hGp : G ^ (p - 1) ≤ (2 * (p - 1)) ^ (p - 1) * δ ^ p := by
    refine (Real.rpow_le_rpow hG0 hG hp1.le).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hδ0]
    congr 2; simp only [q]; field_simp
  -- assemble
  set A := 2 * π / σ0 * ((2 * (p - 1)) ^ (p - 1) * δ ^ p)
  have hA0 : 0 ≤ A := by positivity
  have hsum : ∫ x in (0:ℝ)..1, ‖EdE M Mt e x - ell M Mt e‖ ^ p ≤ A + (2 * R0) ^ p := by
    have h1 := mul_le_mul_of_nonneg_left hHY (by positivity : (0:ℝ) ≤ 1 / σ0)
    have h2 := mul_le_mul_of_nonneg_left hGp (by positivity : (0:ℝ) ≤ 1 / σ0 * (2 * π))
    have : A = 1 / σ0 * (2 * π) * ((2 * (p - 1)) ^ (p - 1) * δ ^ p) := by simp only [A]; ring
    rw [this]; nlinarith
  have hLp0 : 0 ≤ ∫ x in (0:ℝ)..1, ‖EdE M Mt e x - ell M Mt e‖ ^ p :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => by positivity
  have hip : 0 ≤ 1 / p := by positivity
  have hip1 : 1 / p ≤ 1 := by rw [div_le_one hp0]; linarith
  refine (Real.rpow_le_rpow hLp0 hsum hip).trans ?_
  refine (Real.rpow_add_le_add_rpow hA0 (by positivity) hip hip1).trans ?_
  have hB : ((2 * R0) ^ p) ^ (1 / p) = 2 * R0 := by
    rw [one_div, Real.rpow_rpow_inv (by positivity) hp0.ne']
  have hA : A ^ (1 / p) ≤ max 1 (2 * π / σ0) * (2 * (p - 1)) * δ := by
    simp only [A]
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), one_div, Real.rpow_rpow_inv hδ0 hp0.ne', ← mul_assoc]
    gcongr
    · rcases le_total 1 (2 * π / σ0) with h | h
      · calc (2 * π / σ0) ^ p⁻¹ ≤ (2 * π / σ0) ^ (1:ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h (by rw [inv_le_one₀ hp0]; linarith)
          _ = 2 * π / σ0 := Real.rpow_one _
          _ ≤ _ := le_max_right _ _
      · exact (Real.rpow_le_one (by positivity) h (by positivity)).trans (le_max_left _ _)
    · calc (2 * (p - 1)) ^ ((p - 1) * p⁻¹) ≤ (2 * (p - 1)) ^ (1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by
              rw [← div_eq_mul_inv, div_le_one hp0]; linarith)
        _ = 2 * (p - 1) := Real.rpow_one _
  rw [hB]
  have hK : 0 ≤ max 1 (2 * π / σ0) := le_trans zero_le_one (le_max_left _ _)
  have : 2 * R0 = 4 * (Cosc b c1 c2 + Cr + C2c b c1 c2 c3) * δ := by simp only [R0]; ring
  rw [this]
  unfold Cdec
  have hS : 0 ≤ Cosc b c1 c2 + Cr + C2c b c1 c2 c3 := by positivity
  nlinarith [mul_nonneg hK hδ0, mul_nonneg hS hδ0]

end decLp

/-! ### `p = 2`: the Hausdorff–Young hypothesis holds by Plancherel -/

/-- `S = (-k₀,-1] ∪ (1,k₀]` -/
def Shi (k0 : ℝ) : Set ℝ := Ioc (-k0) (-1) ∪ Ioc 1 k0

lemma hy2 {e : ℝ → ℂ} (he : Continuous e) (hk0 : 1 ≤ k0) (α β : ℝ) (hαβ : α ≤ β) :
    ∫ y in α..β, ‖ghat (k0 := k0) e y‖ ^ (2:ℝ) ≤
      2 * π * (HiR (k0 := k0) fun k => ‖e k * gk k‖ ^ ((2:ℝ) / (2 - 1))) ^ ((2:ℝ) - 1) := by
  norm_num only [Real.rpow_two, Real.rpow_one]
  set f : ℝ → ℂ := fun k => e k * gk k
  have hfc : Continuous f := he.mul cont_gk
  set G := (Shi k0).indicator f
  have hmS : MeasurableSet (Shi k0) := measurableSet_Ioc.union measurableSet_Ioc
  have hS : Shi k0 ⊆ Icc (-k0) k0 := union_subset
    (fun k hk => ⟨hk.1.le, by linarith [hk.2]⟩) (fun k hk => ⟨by linarith [hk.1], hk.2⟩)
  have hdisj : Disjoint (Ioc (-k0) (-1)) (Ioc (1:ℝ) k0) :=
    Set.disjoint_left.2 fun k h1 h2 => by linarith [h1.2, h2.1]
  have hG1 : Integrable G :=
    (hfc.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set hS).integrable_indicator hmS
  have hsq : (fun x => ‖G x‖ ^ 2) = (Shi k0).indicator fun x => ‖f x‖ ^ 2 := by
    funext x; by_cases h : x ∈ Shi k0 <;> simp [G, h]
  have hG2 : MemLp G 2 := by
    refine (memLp_two_iff_integrable_sq_norm hG1.aestronglyMeasurable).2 ?_
    rw [hsq]
    exact ((hfc.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set hS).integrable_indicator hmS
  -- `ĝ(σ) = F(-σ)`
  set F : ℝ → ℂ := fun k => ∫ θ : ℝ, cexp (I * k * θ) * G θ
  have hgF : ∀ y, ghat (k0 := k0) e y = F (-y) := by
    intro y
    have hint : ∀ θ : ℝ, cexp (I * ((-y : ℝ) : ℂ) * θ) * G θ = (Shi k0).indicator
        (fun k => e k * gk k * cexp (-(I * k * y))) θ := fun θ => by
      by_cases h : θ ∈ Shi k0
      · simp only [G, indicator_of_mem h, f]; push_cast; ring_nf
      · simp [G, h]
    simp only [F]
    rw [integral_congr_ae (ae_of_all _ hint), MeasureTheory.integral_indicator hmS, Shi,
      setIntegral_union hdisj measurableSet_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_of_le hk0]
    · rfl
    · exact ((((he.mul cont_gk).mul (Complex.continuous_exp.comp ((continuous_const.mul
          continuous_ofReal).mul continuous_const).neg)).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self)
    · exact ((((he.mul cont_gk).mul (Complex.continuous_exp.comp ((continuous_const.mul
          continuous_ofReal).mul continuous_const).neg)).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self)
  have hFi := PlanchVar.integrable_osc_sq hG1 hG2
  have hpl := PlanchVar.plancherel_exp hG1 hG2
  have hneg : Integrable fun y => ‖ghat (k0 := k0) e y‖ ^ 2 := by
    simp_rw [hgF]; exact hFi.comp_neg
  calc ∫ y in α..β, ‖ghat (k0 := k0) e y‖ ^ 2
      ≤ ∫ y, ‖ghat (k0 := k0) e y‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le hαβ]
        exact setIntegral_le_integral hneg (ae_of_all _ fun _ => by positivity)
    _ = ∫ k, ‖F k‖ ^ 2 := by
        simp_rw [hgF]; exact integral_neg_eq_self (fun k => ‖F k‖ ^ 2) volume
    _ = 2 * π * ∫ θ, ‖G θ‖ ^ 2 := hpl
    _ = 2 * π * HiR (k0 := k0) fun k => ‖e k * gk k‖ ^ 2 := by
        congr 1
        rw [hsq, MeasureTheory.integral_indicator hmS, Shi, setIntegral_union hdisj measurableSet_Ioc,
          ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le hk0]
        · rfl
        · exact ((hfc.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
        · exact ((hfc.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

end PaperVerify.Bao
