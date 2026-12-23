import PaperVerify.IM1Lower3

/-!
# thm:small Step 3：`ℓ` 的下界

由 `γ(−k) = conj γ(k)`，`∫_{−K}^{−1} γ/k + ∫_1^K γ/k = 2i ∫_1^K Im γ(k)/k dk`；
再由 `gam_approx` 与 `Im(W/2) = −Re(k𝓗(k))/2`，得
`∫₁ᴷ Re(k𝓗_g(k)) dk/k − (E/μ)(c₁³‖g‖₁²K³ + βC_d(4A+3)) ≤ |∫_{1≤|k|≤K} γ/k|`（`ell_perturb`）。
-/

open Complex Real MeasureTheory Set Filter Topology intervalIntegral
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen
open scoped ComplexConjugate

namespace PaperVerify.IM1

variable {M Mt : Med} {μ Q K : ℝ} {m : ℕ}

lemma continuous_dreal (hZ : M.InZ μ Q) : Continuous fun x : ℝ => pz M.q (x : ℂ) 0 :=
  (data_continuousOn hZ).comp_continuous continuous_ofReal fun x => by simp

lemma continuous_gam (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q) : Continuous fun x : ℝ => gam Mt M (x : ℂ) := by
  unfold gam
  refine ((continuous_dreal hZt).sub (continuous_dreal hZ)).div
    ((continuous_dreal hZt).add (continuous_dreal hZ)) fun x => ?_
  have h1 := (data_uhp_bounds hZ (x : ℂ) (by simp)).2
  have h2 := (data_uhp_bounds hZt (x : ℂ) (by simp)).2
  have hE : 0 < Med.Ebar μ Q := by have := hZ.hμ; unfold Med.Ebar; positivity
  have : 0 < μ / Med.Ebar μ Q := div_pos hZ.hμ hE
  intro h
  have := congrArg Complex.re h
  rw [Complex.add_re, Complex.zero_re] at this
  linarith

lemma gam_conj (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q) (u : ℝ) :
    gam Mt M ((-u : ℝ) : ℂ) = conj (gam Mt M (u : ℂ)) := by
  have h1 := pz_neg M.qc (UHP.hN hZ) (UHP.hqN hZ) u (x := 0) ⟨le_rfl, zero_le_one⟩
  have h2 := pz_neg Mt.qc (UHP.hN hZt) (UHP.hqN hZt) u (x := 0) ⟨le_rfl, zero_le_one⟩
  rw [ofReal_neg, gam, gam, h1, h2, map_div₀, map_sub, map_add]

/-- `∫₁ᴷ x⁻² = 1 − 1/K` -/
lemma integral_inv_sq {Kc : ℝ} (hKc : 1 ≤ Kc) : ∫ x in (1:ℝ)..Kc, (x ^ 2)⁻¹ = 1 - 1 / Kc := by
  have hne : ∀ x ∈ uIcc (1:ℝ) Kc, x ≠ 0 := fun x hx => by
    rw [uIcc_of_le hKc] at hx; linarith [hx.1]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => -x⁻¹)
    (f' := fun x => (x ^ 2)⁻¹) (fun x hx => by
      convert (hasDerivAt_inv (hne x hx)).neg using 1
      simp)
    ((continuousOn_id.pow 2).inv₀ fun x hx => pow_ne_zero 2 (hne x hx)).intervalIntegrable
  rw [h]; simp; ring

/-- 比较函数 `a x² + b x⁻²` -/
noncomputable def Ub (a b x : ℝ) : ℝ := a * x ^ 2 + b * (x ^ 2)⁻¹

lemma continuousOn_Ub {a b Kc : ℝ} (hKc : 1 ≤ Kc) : ContinuousOn (Ub a b) (uIcc 1 Kc) := by
  unfold Ub
  refine (continuousOn_const.mul (continuousOn_id.pow 2)).add (continuousOn_const.mul
    ((continuousOn_id.pow 2).inv₀ fun x hx => ?_))
  rw [uIcc_of_le hKc] at hx
  exact pow_ne_zero 2 (ne_of_gt (by simp only [id]; linarith [hx.1]))

lemma integral_Ub (a b : ℝ) {Kc : ℝ} (hKc : 1 ≤ Kc) :
    ∫ x in (1:ℝ)..Kc, Ub a b x = a * ((Kc ^ 3 - 1) / 3) + b * (1 - 1 / Kc) := by
  have hne : ∀ x ∈ uIcc (1:ℝ) Kc, x ^ 2 ≠ 0 := fun x hx => by
    rw [uIcc_of_le hKc] at hx; exact pow_ne_zero 2 (by linarith [hx.1])
  unfold Ub
  rw [intervalIntegral.integral_add (f := fun x : ℝ => a * x ^ 2) (g := fun x : ℝ => b * (x ^ 2)⁻¹)
    (((continuous_pow 2).const_mul a).intervalIntegrable _ _)
    ((continuousOn_const.mul ((continuousOn_id.pow 2).inv₀ hne)).intervalIntegrable),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    integral_inv_sq hKc]
  ring

set_option maxHeartbeats 1000000 in
/-- `ℓ` 的下界（`gam` 形式） -/
theorem ell_perturb (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q)
    (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
    (hqt : ContDiff ℝ (m + 1) Mt.q) (hKt : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i Mt.q x| ≤ K)
    (hm : 3 ≤ m) {g : ℝ → ℝ} (hg : Continuous g) (hqg : ∀ x, Mt.q x = M.q x + g x)
    {r0 : ℝ} (hr1 : r0 ≤ 1) (hflat : ∀ t ∈ Icc (0:ℝ) r0, M.q t = 0)
    (hsupp : ∀ t ∈ Ioc r0 1, g t = 0) {Kc β : ℝ} (hKc : 1 ≤ Kc)
    (hβ : ∀ k : ℝ, |k| ≤ Kc → ‖(k : ℂ) * Hh g k‖ ≤ β) (hβ0 : ‖Hh g 0‖ ≤ β) :
    (∫ k in (1:ℝ)..Kc, ((k : ℂ) * Hh g k).re / k) -
      Med.Ebar μ Q / μ * (c1D μ Q ^ 3 * (∫ t in (0:ℝ)..1, |g t|) ^ 2 * Kc ^ 3 +
        β * Decay.Cdec μ Q K m * (4 * ((1 + Med.Ebar μ Q) / 2) + 3)) ≤
      ‖(∫ k in -Kc..(-1), gam Mt M k / k) + ∫ k in (1:ℝ)..Kc, gam Mt M k / k‖ := by
  have hμ := hZ.hμ
  have hE : 0 < Med.Ebar μ Q := by unfold Med.Ebar; positivity
  have hβ' : 0 ≤ β := (norm_nonneg _).trans hβ0
  have hCd0 : 0 ≤ Decay.Cdec μ Q K m := by
    have h1 : (1:ℝ) ≤ |1| := by simp
    have := (norm_nonneg _).trans (d_sub_one_real hZ hq hK (by omega) h1)
    simpa using this
  have hc10 := c1D_nonneg hZ
  set E := Med.Ebar μ Q with hEdef
  set Cd := Decay.Cdec μ Q K m with hCd
  set A := (1 + E) / 2 with hA
  set c1 := c1D μ Q with hc1
  set Lg := ∫ t in (0:ℝ)..1, |g t| with hLg
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hcg := continuous_gam hZ hZt
  have hHc := continuous_Hh hg
  have hIcc : ∀ x ∈ uIcc (1:ℝ) Kc, 1 ≤ x := fun x hx => by rw [uIcc_of_le hKc] at hx; exact hx.1
  have hfc : ContinuousOn (fun x : ℝ => gam Mt M (x : ℂ) / (x : ℂ)) (uIcc 1 Kc) :=
    hcg.continuousOn.div continuous_ofReal.continuousOn fun x hx => by
      have := hIcc x hx; exact_mod_cast (show x ≠ 0 by linarith)
  -- 负半轴换到正半轴
  have hneg : ∫ k in -Kc..(-1), gam Mt M (k : ℂ) / (k : ℂ) =
      ∫ x in (1:ℝ)..Kc, -conj (gam Mt M (x : ℂ) / (x : ℂ)) := by
    rw [show ∫ k in -Kc..(-1), gam Mt M (k : ℂ) / (k : ℂ) =
        ∫ x in (1:ℝ)..Kc, gam Mt M ((-x : ℝ) : ℂ) / ((-x : ℝ) : ℂ) from
      (intervalIntegral.integral_comp_neg (fun k : ℝ => gam Mt M (k : ℂ) / (k : ℂ))).symm]
    refine intervalIntegral.integral_congr fun x _ => ?_
    show gam Mt M ((-x : ℝ) : ℂ) / ((-x : ℝ) : ℂ) = -conj (gam Mt M (x : ℂ) / (x : ℂ))
    rw [gam_conj hZ hZt, map_div₀, Complex.conj_ofReal, ofReal_neg, div_neg]
  have hi1 : IntervalIntegrable (fun x : ℝ => -conj (gam Mt M (x : ℂ) / (x : ℂ))) volume 1 Kc :=
    ((continuous_conj.comp_continuousOn hfc).neg).intervalIntegrable
  have hi2 : IntervalIntegrable (fun x : ℝ => gam Mt M (x : ℂ) / (x : ℂ)) volume 1 Kc :=
    hfc.intervalIntegrable
  have hsum : (∫ k in -Kc..(-1), gam Mt M (k : ℂ) / (k : ℂ)) +
      ∫ k in (1:ℝ)..Kc, gam Mt M (k : ℂ) / (k : ℂ) =
      ((∫ x in (1:ℝ)..Kc, 2 * (gam Mt M (x : ℂ) / (x : ℂ)).im : ℝ) : ℂ) * I := by
    rw [hneg, ← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_ofReal,
      ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun x _ => ?_
    show -conj (gam Mt M (x : ℂ) / (x : ℂ)) + gam Mt M (x : ℂ) / (x : ℂ) =
      ((2 * (gam Mt M (x : ℂ) / (x : ℂ)).im : ℝ) : ℂ) * I
    rw [← Complex.sub_conj]; ring
  rw [hsum, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  refine le_trans ?_ (neg_le_abs _)
  rw [← intervalIntegral.integral_neg]
  -- 逐点下界
  have hlow : ∀ x ∈ Icc (1:ℝ) Kc, ((x : ℂ) * Hh g x).re / x -
      2 * (E / (2 * μ) * Ub (c1 ^ 3 * Lg ^ 2) (β * Cd * (4 * A + 3)) x) ≤
      -(2 * (gam Mt M (x : ℂ) / (x : ℂ)).im) := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hxa : |x| ≤ Kc := by rw [abs_of_pos hx0]; exact hx.2
    have hxm : |-x| ≤ Kc := by rw [abs_neg, abs_of_pos hx0]; exact hx.2
    have ga := gam_approx hZ hZt hq hK hqt hKt hm hg hqg hr1 hflat hsupp hx.1 (hβ x hxa)
      (hβ (-x) hxm) hβ0
    rw [← hEdef, ← hA, ← hCd, ← hc1, ← hLg] at ga
    have him := Complex.abs_im_le_norm (gam Mt M (x : ℂ) - (-(I * (x : ℂ)) * Hh g x) / 2)
    have e1 : ((-(I * (x : ℂ)) * Hh g x) / 2).im = -(((x : ℂ) * Hh g x).re) / 2 := by
      first | (simp [Complex.mul_re, Complex.mul_im]; ring) | simp [Complex.mul_re, Complex.mul_im]
    rw [Complex.sub_im, e1] at him
    have hzim : (gam Mt M (x : ℂ)).im ≤ -(((x : ℂ) * Hh g x).re) / 2 +
        E / (2 * μ) * (c1 ^ 3 * x ^ 3 * Lg ^ 2 + β * Cd * (4 * A + 3) / x ^ 2) := by
      have := (abs_le.1 (him.trans ga)).2; linarith
    have hD : 0 ≤ β * Cd * (4 * A + 3) := mul_nonneg (mul_nonneg hβ' hCd0) (by linarith)
    have hinner : (c1 ^ 3 * x ^ 3 * Lg ^ 2 + β * Cd * (4 * A + 3) / x ^ 2) / x ≤
        Ub (c1 ^ 3 * Lg ^ 2) (β * Cd * (4 * A + 3)) x := by
      unfold Ub
      rw [div_le_iff₀ hx0]
      have h1 : β * Cd * (4 * A + 3) / x ^ 2 ≤ β * Cd * (4 * A + 3) * (x ^ 2)⁻¹ * x := by
        rw [div_eq_mul_inv]
        exact le_mul_of_one_le_right (mul_nonneg hD (by positivity)) hx.1
      have e2 : (c1 ^ 3 * Lg ^ 2 * x ^ 2 + β * Cd * (4 * A + 3) * (x ^ 2)⁻¹) * x =
          c1 ^ 3 * x ^ 3 * Lg ^ 2 + β * Cd * (4 * A + 3) * (x ^ 2)⁻¹ * x := by ring
      rw [e2]; linarith
    have hEμ : 0 ≤ E / (2 * μ) := by positivity
    have hB : E / (2 * μ) * (c1 ^ 3 * x ^ 3 * Lg ^ 2 + β * Cd * (4 * A + 3) / x ^ 2) / x ≤
        E / (2 * μ) * Ub (c1 ^ 3 * Lg ^ 2) (β * Cd * (4 * A + 3)) x := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hinner hEμ
    rw [Complex.div_ofReal_im]
    have h3 : (((x : ℂ) * Hh g x).re -
        2 * (E / (2 * μ) * (c1 ^ 3 * x ^ 3 * Lg ^ 2 + β * Cd * (4 * A + 3) / x ^ 2))) / x ≤
        (-2 * (gam Mt M (x : ℂ)).im) / x :=
      div_le_div_of_nonneg_right (by linarith) hx0.le
    have e3 : (((x : ℂ) * Hh g x).re -
        2 * (E / (2 * μ) * (c1 ^ 3 * x ^ 3 * Lg ^ 2 + β * Cd * (4 * A + 3) / x ^ 2))) / x =
        ((x : ℂ) * Hh g x).re / x -
          2 * (E / (2 * μ) * (c1 ^ 3 * x ^ 3 * Lg ^ 2 + β * Cd * (4 * A + 3) / x ^ 2) / x) := by
      ring
    have e4 : -(2 * ((gam Mt M (x : ℂ)).im / x)) = (-2 * (gam Mt M (x : ℂ)).im) / x := by ring
    rw [e4]; linarith
  -- 积分
  have hRc : ContinuousOn (fun x : ℝ => ((x : ℂ) * Hh g x).re / x) (uIcc 1 Kc) :=
    (Complex.continuous_re.comp (continuous_ofReal.mul hHc)).continuousOn.div continuousOn_id
      fun x hx => by have := hIcc x hx; exact (show x ≠ 0 by linarith)
  have hUc : ContinuousOn (Ub (c1 ^ 3 * Lg ^ 2) (β * Cd * (4 * A + 3))) (uIcc 1 Kc) :=
    continuousOn_Ub hKc
  have hGc : ContinuousOn (fun x : ℝ => -(2 * (gam Mt M (x : ℂ) / (x : ℂ)).im)) (uIcc 1 Kc) :=
    (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hfc)).neg
  have hmono := intervalIntegral.integral_mono_on (μ := volume)
    (f := fun x : ℝ => ((x : ℂ) * Hh g x).re / x -
      2 * (E / (2 * μ) * Ub (c1 ^ 3 * Lg ^ 2) (β * Cd * (4 * A + 3)) x))
    (g := fun x : ℝ => -(2 * (gam Mt M (x : ℂ) / (x : ℂ)).im)) hKc
    ((hRc.sub (continuousOn_const.mul (continuousOn_const.mul hUc))).intervalIntegrable)
    hGc.intervalIntegrable hlow
  rw [intervalIntegral.integral_sub (f := fun x : ℝ => ((x : ℂ) * Hh g x).re / x)
      (g := fun x => 2 * (E / (2 * μ) * Ub (c1 ^ 3 * Lg ^ 2) (β * Cd * (4 * A + 3)) x))
      hRc.intervalIntegrable ((continuousOn_const.mul (continuousOn_const.mul hUc)).intervalIntegrable),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_Ub _ _ hKc] at hmono
  have hK3 : (Kc ^ 3 - 1) / 3 ≤ Kc ^ 3 := by
    have : 0 ≤ Kc ^ 3 := by positivity
    linarith
  have hK1 : 1 - 1 / Kc ≤ 1 := by
    have : 0 ≤ 1 / Kc := by positivity
    linarith
  have hD : 0 ≤ β * Cd * (4 * A + 3) := mul_nonneg (mul_nonneg hβ' hCd0) (by linarith)
  have hcL : 0 ≤ c1 ^ 3 * Lg ^ 2 := mul_nonneg (pow_nonneg hc10 3) (sq_nonneg _)
  have hX : c1 ^ 3 * Lg ^ 2 * ((Kc ^ 3 - 1) / 3) + β * Cd * (4 * A + 3) * (1 - 1 / Kc) ≤
      c1 ^ 3 * Lg ^ 2 * Kc ^ 3 + β * Cd * (4 * A + 3) := by
    have := mul_le_mul_of_nonneg_left hK3 hcL
    have := mul_le_mul_of_nonneg_left hK1 hD
    linarith
  have hEμ : 0 ≤ E / (2 * μ) := by positivity
  have hfin := mul_le_mul_of_nonneg_left hX hEμ
  have e5 : E / μ * (c1 ^ 3 * Lg ^ 2 * Kc ^ 3 + β * Cd * (4 * A + 3)) =
      2 * (E / (2 * μ) * (c1 ^ 3 * Lg ^ 2 * Kc ^ 3 + β * Cd * (4 * A + 3))) := by
    first | (field_simp; ring) | field_simp
  linarith

end PaperVerify.IM1

#print axioms PaperVerify.IM1.ell_perturb
