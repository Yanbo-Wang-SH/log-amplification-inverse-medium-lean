import PaperVerify.RLMJostBounds

/-! # paper2, lem:tail — `|DF(q)h(k)| ≤ C ‖h‖_{C²}/|k|`

Two integrations by parts against the phase `e^{2ikτ(x)}` (`τ' = ν`):
`∫₀¹ U ν e^{2ikτ} = (2ik)⁻² ∫₀¹ (U'/ν)' e^{2ikτ}` when `U, U'` vanish at `0, 1`, applied to
`U = (h/(1+q)) m(τ)²`, with the lem:jost bounds for `m, m', m''`. -/

open MeasureTheory Set Filter Topology intervalIntegral Complex

namespace PaperVerify.RLM

namespace Med

variable (M : Med)

/-- the phase `e^{2ikτ(x)}` -/
noncomputable def ph (k x : ℝ) : ℂ := cexp (2 * I * k * M.tau x)

lemma norm_ph (k x : ℝ) : ‖M.ph k x‖ = 1 := norm_e2 k (M.tau x)

lemma hasDerivAt_ph (k x : ℝ) :
    HasDerivAt (M.ph k) (2 * I * k * (nu M.q x : ℂ) * M.ph k x) x := by
  have h := (hasDerivAt_e2 k (M.tau x)).scomp x (M.hasDerivAt_tau x)
  refine h.congr_deriv ?_
  simp only [ph, Complex.real_smul]; ring

lemma continuous_ph (k : ℝ) : Continuous (M.ph k) :=
  continuous_iff_continuousAt.2 fun x => (M.hasDerivAt_ph k x).continuousAt

/-- one integration by parts: `∫₀¹ U ν φ = -(2ik)⁻¹ ∫₀¹ U' φ` if `U(0) = U(1) = 0` -/
lemma ibp_one {k : ℝ} (hk : k ≠ 0) {U U1 : ℝ → ℂ} (hU : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt U (U1 x) x)
    (hUc : ContinuousOn U (Icc 0 1)) (hU1c : ContinuousOn U1 (Icc 0 1)) (h0 : U 0 = 0) (h1 : U 1 = 0) :
    ∫ x in (0:ℝ)..1, U x * (nu M.q x : ℂ) * M.ph k x =
      -(1 / (2 * I * k)) * ∫ x in (0:ℝ)..1, U1 x * M.ph k x := by
  have hk' : (2 * I * (k : ℂ)) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (by exact_mod_cast hk)
  have hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (fun x => U x * M.ph k x)
      (U1 x * M.ph k x + 2 * I * k * (U x * (nu M.q x : ℂ) * M.ph k x)) x := by
    intro x hx
    exact ((hU x hx).mul (M.hasDerivAt_ph k x)).congr_deriv (by ring)
  have hc1 : ContinuousOn (fun x => U1 x * M.ph k x) (Icc 0 1) := hU1c.mul (M.continuous_ph k).continuousOn
  have hc2 : ContinuousOn (fun x => U x * (nu M.q x : ℂ) * M.ph k x) (Icc 0 1) :=
    (hUc.mul (Complex.continuous_ofReal.comp M.nu_cont).continuousOn).mul (M.continuous_ph k).continuousOn
  have hi1 := hc1.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hi2 := hc2.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (hUc.mul (M.continuous_ph k).continuousOn) hd (hi1.add (hi2.const_mul _))
  rw [intervalIntegral.integral_add hi1 (hi2.const_mul _), intervalIntegral.integral_const_mul] at hftc
  simp only [Pi.mul_apply, h0, h1, zero_mul, sub_self] at hftc
  field_simp
  linear_combination hftc

end Med

namespace Med

variable (M : Med)

/-- two integrations by parts -/
lemma ibp_two {k : ℝ} (hk : k ≠ 0) {U U1 W1 : ℝ → ℂ} (hU : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt U (U1 x) x)
    (hUc : ContinuousOn U (Icc 0 1)) (hU1c : ContinuousOn U1 (Icc 0 1))
    (hW : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (fun x => U1 x / (nu M.q x : ℂ)) (W1 x) x)
    (hW1c : ContinuousOn W1 (Icc 0 1)) (h0 : U 0 = 0) (h1 : U 1 = 0) (h0' : U1 0 = 0) (h1' : U1 1 = 0) :
    ∫ x in (0:ℝ)..1, U x * (nu M.q x : ℂ) * M.ph k x =
      (1 / (2 * I * k)) ^ 2 * ∫ x in (0:ℝ)..1, W1 x * M.ph k x := by
  rw [M.ibp_one hk hU hUc hU1c h0 h1]
  have hν : ∀ x, (nu M.q x : ℂ) ≠ 0 := fun x => by exact_mod_cast (M.nu_pos x).ne'
  have e : ∫ x in (0:ℝ)..1, U1 x * M.ph k x =
      ∫ x in (0:ℝ)..1, U1 x / (nu M.q x : ℂ) * (nu M.q x : ℂ) * M.ph k x :=
    intervalIntegral.integral_congr fun x _ => by field_simp [hν x]
  rw [e, M.ibp_one hk hW (hU1c.div (Complex.continuous_ofReal.comp M.nu_cont).continuousOn
    fun x _ => hν x) hW1c (by simp [h0']) (by simp [h1'])]
  ring

/-- the bound `|∫₀¹ U ν φ| ≤ sup|W₁|/(4k²)` -/
lemma ibp_two_bound {k : ℝ} (hk : k ≠ 0) {U U1 W1 : ℝ → ℂ} (hU : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt U (U1 x) x)
    (hUc : ContinuousOn U (Icc 0 1)) (hU1c : ContinuousOn U1 (Icc 0 1))
    (hW : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (fun x => U1 x / (nu M.q x : ℂ)) (W1 x) x)
    (hW1c : ContinuousOn W1 (Icc 0 1)) (h0 : U 0 = 0) (h1 : U 1 = 0) (h0' : U1 0 = 0) (h1' : U1 1 = 0)
    {Wb : ℝ} (hWb : ∀ x ∈ Icc (0:ℝ) 1, ‖W1 x‖ ≤ Wb) :
    ‖∫ x in (0:ℝ)..1, U x * (nu M.q x : ℂ) * M.ph k x‖ ≤ Wb / (4 * k ^ 2) := by
  rw [M.ibp_two hk hU hUc hU1c hW hW1c h0 h1 h0' h1', norm_mul, norm_pow, norm_div, norm_one,
    norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
  have hint : ‖∫ x in (0:ℝ)..1, W1 x * M.ph k x‖ ≤ Wb * |1 - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
      rw [uIoc_of_le zero_le_one] at hx
      rw [norm_mul, M.norm_ph, mul_one]; exact hWb x ⟨hx.1.le, hx.2⟩
  rw [sub_zero, abs_one, mul_one] at hint
  have hk2 : 0 < k ^ 2 := by positivity
  have e : (1 / (‖(2:ℂ)‖ * 1 * |k|)) ^ 2 = 1 / (4 * k ^ 2) := by
    rw [show ‖(2:ℂ)‖ = 2 by simp, mul_one, div_pow, one_pow, mul_pow, sq_abs]; norm_num
  calc (1 / (‖(2:ℂ)‖ * 1 * |k|)) ^ 2 * ‖∫ x in (0:ℝ)..1, W1 x * M.ph k x‖
      ≤ (1 / (‖(2:ℂ)‖ * 1 * |k|)) ^ 2 * Wb := by gcongr
    _ = Wb / (4 * k ^ 2) := by rw [e]; ring

end Med

/-- admissible perturbations: `C¹` on `ℝ`, zero outside `(0,1)`, `h''` continuous on `[0,1]` -/
structure Pert where
  h : ℝ → ℝ
  h1 : ℝ → ℝ
  h2 : ℝ → ℝ
  hd : ∀ x, HasDerivAt h (h1 x) x
  hc1 : Continuous h1
  h0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → h t = 0
  hd2 : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt h1 (h2 x) x
  hc2 : ContinuousOn h2 (Icc 0 1)

namespace Pert

variable (P : Pert)

lemma hc : Continuous P.h := continuous_iff_continuousAt.2 fun x => (P.hd x).continuousAt

lemma h1_zero_of_gt {x : ℝ} (hx : 1 < x) : P.h1 x = 0 := by
  have h0 : P.h =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact P.h0 y fun h => by linarith [h.2, show (1:ℝ) < y from hy]
  exact (P.hd x).unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq h0)

lemma h1_zero_of_lt {x : ℝ} (hx : x < 0) : P.h1 x = 0 := by
  have h0 : P.h =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact P.h0 y fun h => by linarith [h.1, show y < (0:ℝ) from hy]
  exact (P.hd x).unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq h0)

lemma h1_one : P.h1 1 = 0 := by
  have hcl : IsClosed {x | P.h1 x = 0} := isClosed_eq P.hc1 continuous_const
  have := hcl.closure_subset_iff.2 (fun x (hx : x ∈ Ioi (1:ℝ)) => P.h1_zero_of_gt hx)
  rw [closure_Ioi] at this; exact this (le_refl (1:ℝ))

lemma h1_zero : P.h1 0 = 0 := by
  have hcl : IsClosed {x | P.h1 x = 0} := isClosed_eq P.hc1 continuous_const
  have := hcl.closure_subset_iff.2 (fun x (hx : x ∈ Iio (0:ℝ)) => P.h1_zero_of_lt hx)
  rw [closure_Iio] at this; exact this (le_refl (0:ℝ))

lemma h_zero : P.h 0 = 0 := P.h0 0 (by simp)
lemma h_one : P.h 1 = 0 := P.h0 1 (by simp)

end Pert

namespace Med

variable (M : Med) (P : Pert)

noncomputable def ip (x : ℝ) : ℝ := (1 + M.q x)⁻¹
noncomputable def iv (x : ℝ) : ℝ := (nu M.q x)⁻¹
noncomputable def uu (x : ℝ) : ℝ := P.h x * M.ip x
noncomputable def uu1 (x : ℝ) : ℝ := P.h1 x * M.ip x - P.h x * M.q1 x * M.ip x ^ 2
noncomputable def uu2 (x : ℝ) : ℝ := P.h2 x * M.ip x - 2 * P.h1 x * M.q1 x * M.ip x ^ 2
  - P.h x * M.q2 x * M.ip x ^ 2 + 2 * P.h x * M.q1 x ^ 2 * M.ip x ^ 3
noncomputable def vv1 (x : ℝ) : ℝ := M.uu2 P x * M.iv x - M.uu1 P x * M.q1 x * M.iv x ^ 3 / 2

lemma hasDerivAt_ip (x : ℝ) : HasDerivAt M.ip (-(M.q1 x) * M.ip x ^ 2) x := by
  have hp := (M.one_add_q_pos x).ne'
  have h := ((M.hd x).const_add 1).inv hp
  refine h.congr_deriv ?_
  simp only [ip]; field_simp

lemma hasDerivAt_iv (x : ℝ) : HasDerivAt M.iv (-(M.q1 x) * M.iv x ^ 3 / 2) x := by
  have hp := (M.nu_pos x).ne'
  have h := (PaperVerify.RLM.hasDerivAt_nu M.hμ0 M.hd M.hc1 M.h0 M.hμ x).inv hp
  refine h.congr_deriv ?_
  simp only [iv, nu']; field_simp

lemma hasDerivAt_uu (x : ℝ) : HasDerivAt (M.uu P) (M.uu1 P x) x := by
  have h := (P.hd x).mul (M.hasDerivAt_ip x)
  refine h.congr_deriv ?_
  simp only [uu1]; ring

lemma hasDerivAt_uu1 {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt (M.uu1 P) (M.uu2 P x) x := by
  have hip := M.hasDerivAt_ip x
  have h := ((P.hd2 x hx).mul hip).sub (((P.hd x).mul (M.hd2 x hx)).mul (hip.pow 2))
  refine h.congr_deriv ?_
  simp only [uu2, Pi.pow_apply, Pi.mul_apply]; ring

lemma hasDerivAt_uu1iv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => M.uu1 P x * M.iv x) (M.vv1 P x) x := by
  have h := (M.hasDerivAt_uu1 P hx).mul (M.hasDerivAt_iv x)
  refine h.congr_deriv ?_
  simp only [vv1]; ring

end Med

namespace Med

variable (M : Med) (P : Pert)

noncomputable def Mx (k x : ℝ) : ℂ := M.mfun k (M.tau x)
noncomputable def M1x (k x : ℝ) : ℂ := M.m1 k (M.tau x)
noncomputable def M2x (k x : ℝ) : ℂ := M.Fx k (M.tau x) - 2 * I * k * M.m1 k (M.tau x)
noncomputable def UU (k x : ℝ) : ℂ := (M.uu P x : ℂ) * M.Mx k x ^ 2
noncomputable def UU1 (k x : ℝ) : ℂ :=
  (M.uu1 P x : ℂ) * M.Mx k x ^ 2 + 2 * (M.uu P x : ℂ) * M.Mx k x * M.M1x k x * (nu M.q x : ℂ)
noncomputable def WW1 (k x : ℝ) : ℂ :=
  (M.vv1 P x : ℂ) * M.Mx k x ^ 2 + 4 * (M.uu1 P x : ℂ) * M.Mx k x * M.M1x k x
    + 2 * (M.uu P x : ℂ) * (nu M.q x : ℂ) * (M.M1x k x ^ 2 + M.Mx k x * M.M2x k x)

lemma tau_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : M.tau x ∈ Ioo 0 M.T1 := by
  constructor
  · have := M.tau_strictMono hx.1; rwa [M.tau_zero] at this
  · exact M.tau_strictMono hx.2

lemma tau_mem_Icc {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : M.tau x ∈ Icc 0 M.T1 := by
  constructor
  · have := M.tau_strictMono.monotone hx.1; rwa [M.tau_zero] at this
  · exact M.tau_strictMono.monotone hx.2

lemma hasDerivAt_Mx (k x : ℝ) : HasDerivAt (M.Mx k) ((nu M.q x : ℂ) * M.M1x k x) x := by
  have h := (M.hasDerivAt_mfun k (M.tau x)).scomp x (M.hasDerivAt_tau x)
  exact h.congr_deriv (by simp [M1x, Complex.real_smul])

lemma hasDerivAt_M1x (k : ℝ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (M.M1x k) ((nu M.q x : ℂ) * M.M2x k x) x := by
  have h := (M.hasDerivAt_m1 k (M.tau_mem_Ioo hx)).scomp x (M.hasDerivAt_tau x)
  exact h.congr_deriv (by simp [M2x, Complex.real_smul])

lemma continuous_Mx (k : ℝ) : Continuous (M.Mx k) := (M.continuous_mfun k).comp M.tau_continuous
lemma continuous_M1x (k : ℝ) : Continuous (M.M1x k) := (M.continuous_m1 k).comp M.tau_continuous
lemma continuousOn_M2x (k : ℝ) : ContinuousOn (M.M2x k) (Icc 0 1) :=
  (((M.continuousOn_Fx k).comp M.tau_continuous.continuousOn fun x hx => M.tau_mem_Icc hx)).sub
    (continuousOn_const.mul (M.continuous_M1x k).continuousOn)

lemma continuous_uu : Continuous (M.uu P) :=
  continuous_iff_continuousAt.2 fun x => (M.hasDerivAt_uu P x).continuousAt
lemma continuous_ip : Continuous M.ip :=
  continuous_iff_continuousAt.2 fun x => (M.hasDerivAt_ip x).continuousAt
lemma continuous_iv : Continuous M.iv :=
  continuous_iff_continuousAt.2 fun x => (M.hasDerivAt_iv x).continuousAt
lemma continuous_uu1 : Continuous (M.uu1 P) := by
  unfold uu1
  exact (P.hc1.mul M.continuous_ip).sub ((P.hc.mul M.hc1).mul (M.continuous_ip.pow 2))
lemma continuousOn_uu2 : ContinuousOn (M.uu2 P) (Icc 0 1) := by
  unfold uu2
  have hi := M.continuous_ip.continuousOn (s := Icc (0:ℝ) 1)
  exact (((P.hc2.mul hi).sub (((continuousOn_const.mul P.hc1.continuousOn).mul M.hc1.continuousOn).mul
    (hi.pow 2))).sub ((P.hc.continuousOn.mul M.hc2).mul (hi.pow 2))).add
    (((continuousOn_const.mul P.hc.continuousOn).mul (M.hc1.continuousOn.pow 2)).mul (hi.pow 3))
lemma continuousOn_vv1 : ContinuousOn (M.vv1 P) (Icc 0 1) := by
  unfold vv1
  exact ((M.continuousOn_uu2 P).mul M.continuous_iv.continuousOn).sub
    ((((M.continuous_uu1 P).mul M.hc1).mul (M.continuous_iv.pow 3)).continuousOn.div_const 2)

lemma hasDerivAt_UU (k x : ℝ) : HasDerivAt (M.UU P k) (M.UU1 P k x) x := by
  have h := ((M.hasDerivAt_uu P x).ofReal_comp).mul ((M.hasDerivAt_Mx k x).pow 2)
  refine h.congr_deriv ?_
  simp only [UU1, Pi.pow_apply]; push_cast; ring

lemma UU1_div (k x : ℝ) : M.UU1 P k x / (nu M.q x : ℂ) =
    ((M.uu1 P x * M.iv x : ℝ) : ℂ) * M.Mx k x ^ 2 + 2 * (M.uu P x : ℂ) * M.Mx k x * M.M1x k x := by
  have hn : (nu M.q x : ℂ) ≠ 0 := by exact_mod_cast (M.nu_pos x).ne'
  simp only [UU1, iv]; push_cast; field_simp

lemma hasDerivAt_UU1div (k : ℝ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => M.UU1 P k x / (nu M.q x : ℂ)) (M.WW1 P k x) x := by
  have e : (fun x => M.UU1 P k x / (nu M.q x : ℂ)) = fun x =>
      ((M.uu1 P x * M.iv x : ℝ) : ℂ) * M.Mx k x ^ 2 + 2 * (M.uu P x : ℂ) * M.Mx k x * M.M1x k x :=
    funext (M.UU1_div P k)
  rw [e]
  have h := (((M.hasDerivAt_uu1iv P hx).ofReal_comp).mul ((M.hasDerivAt_Mx k x).pow 2)).add
    ((((M.hasDerivAt_uu P x).ofReal_comp.const_mul 2).mul (M.hasDerivAt_Mx k x)).mul
      (M.hasDerivAt_M1x k hx))
  refine h.congr_deriv ?_
  have hiv : (M.iv x : ℂ) * (nu M.q x : ℂ) = 1 := by
    simp only [iv]; push_cast; field_simp [(M.nu_pos x).ne']
  simp only [WW1, Pi.pow_apply, Pi.mul_apply]
  push_cast
  linear_combination (2 * (M.uu1 P x : ℂ) * M.Mx k x * M.M1x k x) * hiv

lemma UU_zero (k : ℝ) : M.UU P k 0 = 0 := by simp [UU, uu, P.h_zero]
lemma UU_one (k : ℝ) : M.UU P k 1 = 0 := by simp [UU, uu, P.h_one]
lemma UU1_zero (k : ℝ) : M.UU1 P k 0 = 0 := by simp [UU1, uu1, uu, P.h_zero, P.h1_zero]
lemma UU1_one (k : ℝ) : M.UU1 P k 1 = 0 := by simp [UU1, uu1, uu, P.h_one, P.h1_one]

lemma continuous_UU (k : ℝ) : Continuous (M.UU P k) :=
  continuous_iff_continuousAt.2 fun x => (M.hasDerivAt_UU P k x).continuousAt

lemma continuous_UU1 (k : ℝ) : Continuous (M.UU1 P k) := by
  unfold UU1
  exact ((Complex.continuous_ofReal.comp (M.continuous_uu1 P)).mul ((M.continuous_Mx k).pow 2)).add
    ((((continuous_const.mul (Complex.continuous_ofReal.comp (M.continuous_uu P))).mul
      (M.continuous_Mx k)).mul (M.continuous_M1x k)).mul (Complex.continuous_ofReal.comp M.nu_cont))

lemma continuousOn_WW1 (k : ℝ) : ContinuousOn (M.WW1 P k) (Icc 0 1) := by
  unfold WW1
  have hM := (M.continuous_Mx k).continuousOn (s := Icc (0:ℝ) 1)
  have hM1 := (M.continuous_M1x k).continuousOn (s := Icc (0:ℝ) 1)
  exact (((Complex.continuous_ofReal.comp_continuousOn (M.continuousOn_vv1 P)).mul (hM.pow 2)).add
    (((continuousOn_const.mul (Complex.continuous_ofReal.comp (M.continuous_uu1 P)).continuousOn).mul hM).mul
      hM1)).add (((continuousOn_const.mul (Complex.continuous_ofReal.comp (M.continuous_uu P)).continuousOn).mul
      (Complex.continuous_ofReal.comp M.nu_cont).continuousOn).mul ((hM1.pow 2).add (hM.mul (M.continuousOn_M2x k))))

/-- `∫₀¹ h 𝓔 = ψ(0)⁻² ∫₀¹ U ν e^{2ikτ}` -/
lemma integral_hEf {k : ℝ} (hk : k ≠ 0) :
    ∫ x in (0:ℝ)..1, (P.h x : ℂ) * Ef M.q k x =
      (M.psi k 0 ^ 2)⁻¹ * ∫ x in (0:ℝ)..1, M.UU P k x * (nu M.q x : ℂ) * M.ph k x := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have h0 := M.psi0_ne hk
  have hn : (nu M.q x : ℂ) ≠ 0 := by exact_mod_cast (M.nu_pos x).ne'
  have hsq : (nu M.q x : ℂ) ^ 2 = ((1 + M.q x : ℝ) : ℂ) := by
    rw [← nu_sq M.hμ0 M.hd M.hc1 M.h0 M.hμ x]; push_cast; ring
  have hpsi : M.psi k (M.tau x) = cexp (I * k * M.tau x) * M.Mx k x := by
    simp only [Mx, mfun, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have hph : M.ph k x = cexp (I * k * M.tau x) ^ 2 := by
    rw [ph, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  have hp : ((1 + M.q x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (M.one_add_q_pos x).ne'
  simp only [M.Ef_eq hk, hpsi, UU, uu, ip, hph]
  push_cast at hsq hp ⊢
  rw [← hsq] at hp ⊢
  field_simp

end Med

namespace Med

variable (M : Med)

lemma bound_on {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) : ∃ C, 0 ≤ C ∧ ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨max C 0, le_max_right _ _, fun x hx => (Real.norm_eq_abs _ ▸ hC x hx).trans (le_max_left _ _)⟩

/-- **lem:tail**, parametric form (all constants supplied). -/
theorem DF_tail_le {Pb Q1 Q2 N R Cm C1 C2 B : ℝ}
    (hPb0 : 0 ≤ Pb) (hPb : ∀ x ∈ Icc (0:ℝ) 1, |M.ip x| ≤ Pb)
    (hQ10 : 0 ≤ Q1) (hQ1 : ∀ x ∈ Icc (0:ℝ) 1, |M.q1 x| ≤ Q1)
    (hQ20 : 0 ≤ Q2) (hQ2 : ∀ x ∈ Icc (0:ℝ) 1, |M.q2 x| ≤ Q2)
    (hN0 : 0 ≤ N) (hN : ∀ x ∈ Icc (0:ℝ) 1, |nu M.q x| ≤ N)
    (hR0 : 0 ≤ R) (hR : ∀ x ∈ Icc (0:ℝ) 1, |M.iv x| ≤ R)
    (hCm0 : 0 ≤ Cm) (hCm : ∀ k : ℝ, k ≠ 0 → ∀ s ∈ Icc 0 M.T1, ‖M.mfun k s‖ ≤ Cm)
    (hC10 : 0 ≤ C1) (hC1 : ∀ k : ℝ, k ≠ 0 → ∀ s ∈ Icc 0 M.T1, ‖M.m1 k s‖ ≤ C1)
    (hC20 : 0 ≤ C2) (hC2 : ∀ k : ℝ, k ≠ 0 → ∀ s ∈ Icc 0 M.T1, ‖M.Fx k s - 2 * I * k * M.m1 k s‖ ≤ C2)
    (hB : ∫ s in (0:ℝ)..1, 2 * |nu' M.q M.q1 s| / nu M.q s ≤ B) :
    ∀ (P : Pert) (S : ℝ),
    (∀ x ∈ Icc (0:ℝ) 1, |P.h x| ≤ S ∧ |P.h1 x| ≤ S ∧ |P.h2 x| ≤ S) →
    ∀ k : ℝ, k ≠ 0 → ‖DF M.q P.h k‖ ≤
      (2 * Real.exp B) * ((Pb + 2 * Q1 * Pb ^ 2 + Q2 * Pb ^ 2 + 2 * Q1 ^ 2 * Pb ^ 3) * R
        + (Pb + Q1 * Pb ^ 2) * Q1 * R ^ 3 / 2) * Cm ^ 2 / 4 * S / |k|
      + (2 * Real.exp B) * (4 * (Pb + Q1 * Pb ^ 2) * Cm * C1 + 2 * Pb * N * (C1 ^ 2 + Cm * C2)) / 4
        * S / |k| := by
  intro P S hS k hk
  set cE := 2 * Real.exp B
  have hcE : 0 < cE := by positivity
  set cu1 := Pb + Q1 * Pb ^ 2
  set cu2 := Pb + 2 * Q1 * Pb ^ 2 + Q2 * Pb ^ 2 + 2 * Q1 ^ 2 * Pb ^ 3
  set cv := cu2 * R + cu1 * Q1 * R ^ 3 / 2
  set Kw := cv * Cm ^ 2 + 4 * cu1 * Cm * C1 + 2 * Pb * N * (C1 ^ 2 + Cm * C2)
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS 0 ⟨le_rfl, zero_le_one⟩).1
  -- pointwise bounds
  have bu : ∀ x ∈ Icc (0:ℝ) 1, |M.uu P x| ≤ S * Pb := fun x hx => by
    rw [uu, abs_mul]; exact mul_le_mul (hS x hx).1 (hPb x hx) (abs_nonneg _) hS0
  have bu1 : ∀ x ∈ Icc (0:ℝ) 1, |M.uu1 P x| ≤ S * cu1 := fun x hx => by
    obtain ⟨h0, h1, -⟩ := hS x hx
    have := hPb x hx; have := hQ1 x hx
    calc |M.uu1 P x| ≤ |P.h1 x| * |M.ip x| + |P.h x| * |M.q1 x| * |M.ip x| ^ 2 := by
          rw [uu1]; refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul, abs_mul, abs_pow]
      _ ≤ S * Pb + S * Q1 * Pb ^ 2 := by gcongr
      _ = S * cu1 := by ring
  have bu2 : ∀ x ∈ Icc (0:ℝ) 1, |M.uu2 P x| ≤ S * cu2 := fun x hx => by
    obtain ⟨h0, h1, h2⟩ := hS x hx
    have := hPb x hx; have := hQ1 x hx; have := hQ2 x hx
    calc |M.uu2 P x| ≤ |P.h2 x| * |M.ip x| + 2 * |P.h1 x| * |M.q1 x| * |M.ip x| ^ 2
          + |P.h x| * |M.q2 x| * |M.ip x| ^ 2 + 2 * |P.h x| * |M.q1 x| ^ 2 * |M.ip x| ^ 3 := by
          rw [uu2]
          refine (abs_add_le _ _).trans ?_
          refine add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans ?_) ?_)) ?_
          · simp only [abs_mul, abs_pow, abs_two]; exact le_rfl
          · simp only [abs_mul, abs_pow]; exact le_rfl
          · simp only [abs_mul, abs_pow, abs_two]; exact le_rfl
      _ ≤ S * Pb + 2 * S * Q1 * Pb ^ 2 + S * Q2 * Pb ^ 2 + 2 * S * Q1 ^ 2 * Pb ^ 3 := by gcongr
      _ = S * cu2 := by ring
  have bv : ∀ x ∈ Icc (0:ℝ) 1, |M.vv1 P x| ≤ S * cv := fun x hx => by
    have := hR x hx; have := hQ1 x hx
    have h1 := bu1 x hx; have h2 := bu2 x hx
    calc |M.vv1 P x| ≤ |M.uu2 P x| * |M.iv x| + |M.uu1 P x| * |M.q1 x| * |M.iv x| ^ 3 / 2 := by
          rw [vv1]; refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_div, abs_mul, abs_mul, abs_pow, abs_two]
      _ ≤ S * cu2 * R + S * cu1 * Q1 * R ^ 3 / 2 := by gcongr
      _ = S * cv := by ring
  have bW : ∀ x ∈ Icc (0:ℝ) 1, ‖M.WW1 P k x‖ ≤ S * Kw := fun x hx => by
    have hτ := M.tau_mem_Icc hx
    have hm := hCm k hk _ hτ; have hm1 := hC1 k hk _ hτ; have hm2 := hC2 k hk _ hτ
    have hn := hN x hx
    have h0 := bu x hx; have h1 := bu1 x hx; have hv := bv x hx
    have hνa : |nu M.q x| = nu M.q x := abs_of_pos (M.nu_pos x)
    calc ‖M.WW1 P k x‖ ≤ |M.vv1 P x| * ‖M.Mx k x‖ ^ 2 + 4 * |M.uu1 P x| * ‖M.Mx k x‖ * ‖M.M1x k x‖
          + 2 * |M.uu P x| * |nu M.q x| * (‖M.M1x k x‖ ^ 2 + ‖M.Mx k x‖ * ‖M.M2x k x‖) := by
          rw [WW1]
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
          · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
          · rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]; norm_num
          · rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, show ‖(2:ℂ)‖ = 2 by simp]
            gcongr
            exact (norm_add_le _ _).trans (by rw [norm_pow, norm_mul])
      _ ≤ S * cv * Cm ^ 2 + 4 * (S * cu1) * Cm * C1 + 2 * (S * Pb) * N * (C1 ^ 2 + Cm * C2) := by
          unfold Mx M1x M2x
          gcongr
      _ = S * Kw := by ring
  -- assemble
  have hint := M.ibp_two_bound hk (fun x _ => M.hasDerivAt_UU P k x) (M.continuous_UU P k).continuousOn
    (M.continuous_UU1 P k).continuousOn (fun x hx => M.hasDerivAt_UU1div P k hx) (M.continuousOn_WW1 P k)
    (M.UU_zero P k) (M.UU_one P k) (M.UU1_zero P k) (M.UU1_one P k) bW
  have hψ : 1 / cE ≤ ‖M.psi k 0‖ ^ 2 := by
    have hb := (lem_basic M.hμ0 M.hd M.hc1 M.h0 M.hμ hB hk (x := 0) ⟨le_rfl, zero_le_one⟩).2.2
    rw [M.Psi_zero, norm_mul, show -(I * (k:ℂ) * (1 - M.T1)) = ((-(k * (1 - M.T1)) : ℝ) : ℂ) * I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
    have := pow_le_pow_left₀ (by positivity) hb 2
    rwa [div_pow, one_pow, Real.sq_sqrt hcE.le] at this
  have hψ0 : 0 < ‖M.psi k 0‖ ^ 2 := lt_of_lt_of_le (by positivity) hψ
  have hka : 0 < |k| := abs_pos.2 hk
  rw [DF, M.integral_hEf P hk, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, norm_mul, norm_inv, norm_pow]
  have hinv : (‖M.psi k 0‖ ^ 2)⁻¹ ≤ cE := by
    rw [inv_le_comm₀ hψ0 hcE]; simpa using hψ
  calc |k| * ((‖M.psi k 0‖ ^ 2)⁻¹ * ‖∫ x in (0:ℝ)..1, M.UU P k x * (nu M.q x : ℂ) * M.ph k x‖)
      ≤ |k| * (cE * (S * Kw / (4 * k ^ 2))) := by gcongr
    _ = _ := by
        rw [← sq_abs k]; field_simp; ring


/-- **lem:tail**: `|DF(q)h(k)| ≤ K_t S/|k|` when `|h|, |h'|, |h''| ≤ S` on `[0,1]` -/
theorem DF_tail : ∃ Kt, 0 ≤ Kt ∧ ∀ (P : Pert) (S : ℝ),
    (∀ x ∈ Icc (0:ℝ) 1, |P.h x| ≤ S ∧ |P.h1 x| ≤ S ∧ |P.h2 x| ≤ S) →
    ∀ k : ℝ, k ≠ 0 → ‖DF M.q P.h k‖ ≤ Kt * S / |k| := by
  obtain ⟨Pb, hPb0, hPb⟩ := bound_on M.continuous_ip.continuousOn
  obtain ⟨Q1, hQ10, hQ1⟩ := bound_on M.hc1.continuousOn
  obtain ⟨Q2, hQ20, hQ2⟩ := bound_on M.hc2
  obtain ⟨N, hN0, hN⟩ := bound_on M.nu_cont.continuousOn
  obtain ⟨R, hR0, hR⟩ := bound_on M.continuous_iv.continuousOn
  obtain ⟨Cm, hCm0, hCm⟩ := M.mfun_bound
  obtain ⟨C1, hC10, hC1⟩ := M.m1_bound
  obtain ⟨C2, hC20, hC2⟩ := M.m2_bound
  have h := M.DF_tail_le hPb0 hPb hQ10 hQ1 hQ20 hQ2 hN0 hN hR0 hR hCm0 hCm hC10 hC1 hC20 hC2 le_rfl
  refine ⟨(2 * Real.exp (∫ s in (0:ℝ)..1, 2 * |nu' M.q M.q1 s| / nu M.q s)) *
    ((Pb + 2 * Q1 * Pb ^ 2 + Q2 * Pb ^ 2 + 2 * Q1 ^ 2 * Pb ^ 3) * R + (Pb + Q1 * Pb ^ 2) * Q1 * R ^ 3 / 2)
      * Cm ^ 2 / 4 + (2 * Real.exp (∫ s in (0:ℝ)..1, 2 * |nu' M.q M.q1 s| / nu M.q s)) *
    (4 * (Pb + Q1 * Pb ^ 2) * Cm * C1 + 2 * Pb * N * (C1 ^ 2 + Cm * C2)) / 4, by positivity,
    fun P S hS k hk => ?_⟩
  refine (h P S hS k hk).trans (le_of_eq ?_)
  ring

end Med

end PaperVerify.RLM
