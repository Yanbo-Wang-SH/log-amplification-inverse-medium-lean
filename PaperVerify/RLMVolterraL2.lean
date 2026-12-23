/-
  论文：Sharp stability estimates and recursive linearization for the one-dimensional multi-frequency inverse medium problem
  `RLMVolterra.lean` 的 L² 版本：`G` 不必连续，只需 `‖G‖, ‖G‖² ∈ L¹(0,T)`（`g` 仍连续）。
  thm:ls 中 `G = (I + 𝒦)g` 的核 `L` 只是有界可测，`G` 一般不连续，因此需要这一版本。
  常数不变：`‖g‖² ≤ e^{2ΛT} ‖G‖²`。
-/
import PaperVerify.RLMVolterra

open MeasureTheory Set intervalIntegral

namespace PaperVerify.RLM

lemma sub01 {ϑ T : ℝ} (hϑ : ϑ ∈ Icc (0:ℝ) T) : uIcc (0:ℝ) ϑ ⊆ uIcc 0 T := by
  rw [uIcc_of_le hϑ.1, uIcc_of_le (hϑ.1.trans hϑ.2)]; exact Icc_subset_Icc le_rfl hϑ.2

lemma weighted_cs_L2 {w φ : ℝ → ℝ} (hw : Continuous w) {a b : ℝ}
    (hφ1 : IntervalIntegrable φ volume a b) (hφ2 : IntervalIntegrable (fun x => φ x ^ 2) volume a b)
    (hab : a ≤ b)
    (hw0 : ∀ x ∈ Icc a b, 0 ≤ w x) :
    (∫ x in a..b, w x * φ x) ^ 2 ≤ (∫ x in a..b, w x) * ∫ x in a..b, w x * φ x ^ 2 := by
  set A := ∫ x in a..b, w x
  set B := ∫ x in a..b, w x * φ x
  set C := ∫ x in a..b, w x * φ x ^ 2
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab hw0
  -- 对任意 t：0 ≤ ∫ w(φ - t)² = C - 2tB + t²A
  have hq : ∀ t : ℝ, 0 ≤ C - 2 * t * B + t ^ 2 * A := by
    intro t
    have h0 : 0 ≤ ∫ x in a..b, w x * (φ x - t) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun x hx => mul_nonneg (hw0 x hx) (sq_nonneg _))
    have e : (fun x => w x * (φ x - t) ^ 2)
        = fun x => (w x * φ x ^ 2 - 2 * t * (w x * φ x)) + t ^ 2 * w x := by
      funext x; ring
    rw [e, intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h0
    · exact h0
    · exact hφ2.continuousOn_mul hw.continuousOn
    · exact (hφ1.continuousOn_mul hw.continuousOn).const_mul _
    · exact (hφ2.continuousOn_mul hw.continuousOn).sub ((hφ1.continuousOn_mul hw.continuousOn).const_mul _)
    · exact (continuous_const.mul hw).intervalIntegrable _ _
  rcases hA.eq_or_lt with hA0 | hApos
  · -- A = 0：则 B = 0
    rw [← hA0]
    by_cases hB : B = 0
    · rw [hB]; simp
    · exfalso
      have := hq ((C + 1) / (2 * B))
      rw [← hA0] at this
      have e : C - 2 * ((C + 1) / (2 * B)) * B + ((C + 1) / (2 * B)) ^ 2 * 0 = -1 := by
        field_simp; ring
      rw [e] at this; linarith
  · have := hq (B / A)
    have e : C - 2 * (B / A) * B + (B / A) ^ 2 * A = C - B ^ 2 / A := by field_simp; ring
    rw [e] at this
    rw [sub_nonneg, div_le_iff₀ hApos] at this
    linarith [mul_comm A C]



/-- 前向 Gronwall（`f` 只需可积）：`u ≤ f + Λ∫₀^ϑ u` ⇒ `∫₀^ϑ u ≤ ∫₀^ϑ e^{Λ(ϑ-τ)} f(τ) dτ`。 -/
lemma gronwall_forward_L2 {u f : ℝ → ℝ} (hu : Continuous u) {Λ T : ℝ}
    (hf : IntervalIntegrable f volume 0 T)
    (hle : ∀ ϑ ∈ Icc (0:ℝ) T, u ϑ ≤ f ϑ + Λ * ∫ τ in (0:ℝ)..ϑ, u τ) :
    ∀ ϑ ∈ Icc (0:ℝ) T, ∫ τ in (0:ℝ)..ϑ, u τ ≤ ∫ τ in (0:ℝ)..ϑ, Real.exp (Λ * (ϑ - τ)) * f τ := by
  set R : ℝ → ℝ := fun ϑ => ∫ τ in (0:ℝ)..ϑ, u τ with hR
  have hRd : ∀ ϑ, HasDerivAt R (u ϑ) ϑ := fun ϑ => (hu.integral_hasStrictDerivAt 0 ϑ).hasDerivAt
  have hRc : Continuous R := continuous_iff_continuousAt.mpr fun ϑ => (hRd ϑ).continuousAt
  have hec : Continuous fun τ : ℝ => Real.exp (-(Λ * τ)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
  set V' : ℝ → ℝ := fun ϑ => Real.exp (-(Λ * ϑ)) * (u ϑ - Λ * R ϑ) with hV'
  have hVd : ∀ ϑ, HasDerivAt (fun ϑ => Real.exp (-(Λ * ϑ)) * R ϑ) (V' ϑ) ϑ := by
    intro ϑ
    have h1 : HasDerivAt (fun ϑ : ℝ => Real.exp (-(Λ * ϑ))) (Real.exp (-(Λ * ϑ)) * (-Λ)) ϑ := by
      have := ((hasDerivAt_id ϑ).const_mul Λ).neg.exp
      simpa using this
    exact (h1.mul (hRd ϑ)).congr_deriv (by simp only [hV']; ring)
  have hV'c : Continuous V' := hec.mul (hu.sub (continuous_const.mul hRc))
  intro ϑ hϑ
  have hfϑ : IntervalIntegrable f volume 0 ϑ :=
    hf.mono_set (by rw [uIcc_of_le hϑ.1, uIcc_of_le (hϑ.1.trans hϑ.2)]; exact Icc_subset_Icc le_rfl hϑ.2)
  have hef : IntervalIntegrable (fun τ => Real.exp (-(Λ * τ)) * f τ) volume 0 ϑ :=
    hfϑ.continuousOn_mul hec.continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := ϑ)
    (fun x _ => hVd x) (hV'c.intervalIntegrable (μ := volume) _ _)
  simp only [mul_zero, neg_zero, Real.exp_zero, one_mul, hR, intervalIntegral.integral_same,
    sub_zero] at hftc
  have hnp : ∫ x in (0:ℝ)..ϑ, V' x ≤ ∫ x in (0:ℝ)..ϑ, Real.exp (-(Λ * x)) * f x :=
    intervalIntegral.integral_mono_on hϑ.1 (hV'c.intervalIntegrable (μ := volume) _ _) hef
      (fun x hx => by
        simp only [hV']
        have h1 := hle x ⟨hx.1, hx.2.trans hϑ.2⟩
        exact mul_le_mul_of_nonneg_left (by simp only [hR] at *; linarith) (Real.exp_pos _).le)
  have hWle : Real.exp (-(Λ * ϑ)) * R ϑ ≤ ∫ x in (0:ℝ)..ϑ, Real.exp (-(Λ * x)) * f x := by
    simp only [hR]; rw [← hftc]; exact hnp
  have hexp : 0 < Real.exp (Λ * ϑ) := Real.exp_pos _
  have h2 : R ϑ ≤ Real.exp (Λ * ϑ) * ∫ x in (0:ℝ)..ϑ, Real.exp (-(Λ * x)) * f x := by
    have : Real.exp (Λ * ϑ) * (Real.exp (-(Λ * ϑ)) * R ϑ) = R ϑ := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [← this]; exact mul_le_mul_of_nonneg_left hWle hexp.le
  refine h2.trans (le_of_eq ?_)
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  show Real.exp (Λ * ϑ) * (Real.exp (-(Λ * τ)) * f τ) = Real.exp (Λ * (ϑ - τ)) * f τ
  rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

lemma contOn_primitive {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hf : IntervalIntegrable f volume 0 T) :
    ContinuousOn (fun ϑ => ∫ τ in (0:ℝ)..ϑ, f τ) (uIcc 0 T) := by
  have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T)
    (f := f) (by rw [uIcc_of_le hT]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 hf)
  exact this

/-- `H(ϑ) = ∫₀^ϑ e^{Λ(ϑ-τ)} f` is continuous on `[0,T]` for integrable `f` -/
lemma contOn_H {f : ℝ → ℝ} {Λ T : ℝ} (hT : 0 ≤ T) (hf : IntervalIntegrable f volume 0 T) :
    ContinuousOn (fun ϑ => ∫ τ in (0:ℝ)..ϑ, Real.exp (Λ * (ϑ - τ)) * f τ) (uIcc 0 T) := by
  have e : (fun ϑ => ∫ τ in (0:ℝ)..ϑ, Real.exp (Λ * (ϑ - τ)) * f τ)
      = fun ϑ => Real.exp (Λ * ϑ) * ∫ τ in (0:ℝ)..ϑ, Real.exp (-(Λ * τ)) * f τ := by
    funext ϑ
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    show Real.exp (Λ * (ϑ - τ)) * f τ = Real.exp (Λ * ϑ) * (Real.exp (-(Λ * τ)) * f τ)
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [e]
  have hec : Continuous fun τ : ℝ => Real.exp (-(Λ * τ)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
    (contOn_primitive hT (hf.continuousOn_mul hec.continuousOn))

lemma H_bound_L2 {f : ℝ → ℝ} {Λ T : ℝ} (hΛ : 0 < Λ) (hT : 0 ≤ T)
    (hf1 : IntervalIntegrable f volume 0 T) (hf2 : IntervalIntegrable (fun x => f x ^ 2) volume 0 T) :
    ∫ ϑ in (0:ℝ)..T, (∫ τ in (0:ℝ)..ϑ, Real.exp (Λ * (ϑ - τ)) * f τ) ^ 2
      ≤ ((Real.exp (Λ * T) - 1) / Λ) ^ 2 * ∫ ϑ in (0:ℝ)..T, f ϑ ^ 2 := by
  set c := (Real.exp (Λ * T) - 1) / Λ with hc
  have hc0 : 0 ≤ c := by
    rw [hc]; apply div_nonneg _ hΛ.le
    have : 1 ≤ Real.exp (Λ * T) := Real.one_le_exp (by positivity)
    linarith
  -- 逐点
  have hw : ∀ ϑ, Continuous fun τ => Real.exp (Λ * (ϑ - τ)) := fun ϑ =>
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hpt : ∀ ϑ ∈ Icc (0:ℝ) T, (∫ τ in (0:ℝ)..ϑ, Real.exp (Λ * (ϑ - τ)) * f τ) ^ 2
      ≤ c * ∫ τ in (0:ℝ)..ϑ, Real.exp (Λ * ϑ) * (Real.exp (-(Λ * τ)) * f τ ^ 2) := by
    intro ϑ hϑ
    have h1 := weighted_cs_L2 (hw ϑ) (hf1.mono_set (sub01 hϑ)) (hf2.mono_set (sub01 hϑ)) hϑ.1 (fun τ _ => (Real.exp_pos _).le)
    have hwint : ∫ τ in (0:ℝ)..ϑ, Real.exp (Λ * (ϑ - τ)) ≤ c := by
      have e := intervalIntegral.integral_comp_sub_left (fun u => Real.exp (Λ * u)) (a := 0) (b := ϑ) ϑ
      simp only [sub_self, sub_zero] at e
      rw [e, integral_exp_lin hΛ.ne', hc, mul_zero, Real.exp_zero]
      apply div_le_div_of_nonneg_right _ hΛ.le
      have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hϑ.2 hΛ.le)
      linarith
    have hnn : 0 ≤ ∫ τ in (0:ℝ)..ϑ, Real.exp (Λ * (ϑ - τ)) * f τ ^ 2 :=
      intervalIntegral.integral_nonneg hϑ.1 (fun _ _ => by positivity)
    have e2 : ∫ τ in (0:ℝ)..ϑ, Real.exp (Λ * (ϑ - τ)) * f τ ^ 2
        = ∫ τ in (0:ℝ)..ϑ, Real.exp (Λ * ϑ) * (Real.exp (-(Λ * τ)) * f τ ^ 2) := by
      refine intervalIntegral.integral_congr fun τ _ => ?_
      show Real.exp (Λ * (ϑ - τ)) * f τ ^ 2 = Real.exp (Λ * ϑ) * (Real.exp (-(Λ * τ)) * f τ ^ 2)
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [← e2]
    calc _ ≤ (∫ τ in (0:ℝ)..ϑ, Real.exp (Λ * (ϑ - τ))) * ∫ τ in (0:ℝ)..ϑ, Real.exp (Λ * (ϑ - τ)) * f τ ^ 2 := h1
      _ ≤ c * ∫ τ in (0:ℝ)..ϑ, Real.exp (Λ * (ϑ - τ)) * f τ ^ 2 := mul_le_mul_of_nonneg_right hwint hnn
  -- 可积性
  have hec : Continuous fun τ : ℝ => Real.exp (-(Λ * τ)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
  have hh : IntervalIntegrable (fun τ => Real.exp (-(Λ * τ)) * f τ ^ 2) volume 0 T :=
    hf2.continuousOn_mul hec.continuousOn
  have hk : Continuous fun ϑ => Real.exp (Λ * ϑ) := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hHc : ContinuousOn (fun ϑ => (∫ τ in (0:ℝ)..ϑ, Real.exp (Λ * (ϑ - τ)) * f τ) ^ 2) (uIcc 0 T) :=
    (contOn_H hT hf1).pow 2
  have hpc : ContinuousOn (fun ϑ => ∫ τ in (0:ℝ)..ϑ, Real.exp (Λ * ϑ) * (Real.exp (-(Λ * τ)) * f τ ^ 2)) (uIcc 0 T) := by
    have e : (fun ϑ => ∫ τ in (0:ℝ)..ϑ, Real.exp (Λ * ϑ) * (Real.exp (-(Λ * τ)) * f τ ^ 2))
        = fun ϑ => Real.exp (Λ * ϑ) * ∫ τ in (0:ℝ)..ϑ, Real.exp (-(Λ * τ)) * f τ ^ 2 := by
      funext ϑ; rw [intervalIntegral.integral_const_mul]
    rw [e]
    exact hk.continuousOn.mul (contOn_primitive hT hh)
  have step1 : ∫ ϑ in (0:ℝ)..T, (∫ τ in (0:ℝ)..ϑ, Real.exp (Λ * (ϑ - τ)) * f τ) ^ 2
      ≤ ∫ ϑ in (0:ℝ)..T, c * ∫ τ in (0:ℝ)..ϑ, Real.exp (Λ * ϑ) * (Real.exp (-(Λ * τ)) * f τ ^ 2) :=
    intervalIntegral.integral_mono_on hT (hHc.intervalIntegrable (μ := volume))
    ((continuousOn_const.mul hpc).intervalIntegrable (μ := volume)) hpt
  rw [intervalIntegral.integral_const_mul] at step1
  -- 三角形 Fubini
  have hswap := integral_triangle_swap_real hT (k := fun ϑ => Real.exp (Λ * ϑ))
    (h := fun τ => Real.exp (-(Λ * τ)) * f τ ^ 2)
    (hk.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
    hh.1
  have e3 : ∫ ϑ in (0:ℝ)..T, ∫ τ in (0:ℝ)..ϑ, Real.exp (Λ * ϑ) * (Real.exp (-(Λ * τ)) * f τ ^ 2)
      = ∫ ϑ in (0:ℝ)..T, Real.exp (Λ * ϑ) * ∫ τ in (0:ℝ)..ϑ, Real.exp (-(Λ * τ)) * f τ ^ 2 :=
    intervalIntegral.integral_congr fun ϑ _ => intervalIntegral.integral_const_mul _ _
  rw [e3, hswap] at step1
  have step2 : ∫ τ in (0:ℝ)..T, Real.exp (-(Λ * τ)) * f τ ^ 2 * ∫ ϑ in τ..T, Real.exp (Λ * ϑ)
      ≤ ∫ τ in (0:ℝ)..T, c * f τ ^ 2 := by
    show _ ≤ ∫ τ in (0:ℝ)..T, c * f τ ^ 2
    have hcont : IntervalIntegrable (fun τ => Real.exp (-(Λ * τ)) * f τ ^ 2 * ∫ ϑ in τ..T, Real.exp (Λ * ϑ)) volume 0 T := by
      refine hh.mul_continuousOn (Continuous.continuousOn ?_)
      have e : (fun τ => ∫ ϑ in τ..T, Real.exp (Λ * ϑ)) = fun τ => (Real.exp (Λ * T) - Real.exp (Λ * τ)) / Λ := by
        funext τ; exact integral_exp_lin hΛ.ne'
      rw [e]; exact (continuous_const.sub hk).div_const _
    refine intervalIntegral.integral_mono_on hT hcont (hf2.const_mul c) (fun τ hτ => ?_)
    rw [integral_exp_lin hΛ.ne']
    have h1 : Real.exp (-(Λ * τ)) * ((Real.exp (Λ * T) - Real.exp (Λ * τ)) / Λ)
        = (Real.exp (Λ * (T - τ)) - 1) / Λ := by
      rw [mul_div_assoc', mul_sub, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      congr 3; ring
    have h2 : (Real.exp (Λ * (T - τ)) - 1) / Λ ≤ c := by
      rw [hc]; apply div_le_div_of_nonneg_right _ hΛ.le
      have := Real.exp_le_exp.mpr (show Λ * (T - τ) ≤ Λ * T by nlinarith [hτ.1])
      linarith
    calc Real.exp (-(Λ * τ)) * f τ ^ 2 * ((Real.exp (Λ * T) - Real.exp (Λ * τ)) / Λ)
        = f τ ^ 2 * (Real.exp (-(Λ * τ)) * ((Real.exp (Λ * T) - Real.exp (Λ * τ)) / Λ)) := by ring
      _ = f τ ^ 2 * ((Real.exp (Λ * (T - τ)) - 1) / Λ) := by rw [h1]
      _ ≤ f τ ^ 2 * c := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = c * f τ ^ 2 := mul_comm _ _
  rw [intervalIntegral.integral_const_mul] at step2
  have e4 : ∫ τ in (0:ℝ)..T, Real.exp (-(Λ * τ)) * f τ ^ 2 * ∫ ϑ in τ..T, Real.exp (Λ * ϑ)
      = ∫ τ in (0:ℝ)..T, (fun τ => Real.exp (-(Λ * τ)) * f τ ^ 2) τ * ∫ ϑ in τ..T, (fun ϑ => Real.exp (Λ * ϑ)) ϑ := rfl
  rw [← e4] at step1
  calc _ ≤ c * ∫ τ in (0:ℝ)..T, Real.exp (-(Λ * τ)) * f τ ^ 2 * ∫ ϑ in τ..T, Real.exp (Λ * ϑ) := step1
    _ ≤ c * (c * ∫ τ in (0:ℝ)..T, f τ ^ 2) := mul_le_mul_of_nonneg_left step2 hc0
    _ = c ^ 2 * ∫ ϑ in (0:ℝ)..T, f ϑ ^ 2 := by ring


theorem volterra_inverse_bound_L2 {T Λ : ℝ} (hT : 0 < T) (hΛ : 0 < Λ) {g G : ℝ → ℂ}
    (hg : Continuous g) (hG1 : IntervalIntegrable (fun ϑ => ‖G ϑ‖) volume 0 T)
    (hG2 : IntervalIntegrable (fun ϑ => ‖G ϑ‖ ^ 2) volume 0 T) {L : ℝ → ℝ → ℂ} (hL : ∀ τ ϑ, ‖L τ ϑ‖ ≤ Λ)
    (hLi : ∀ ϑ ∈ Icc (0:ℝ) T, IntervalIntegrable (fun τ => g τ * L τ ϑ) volume 0 ϑ)
    (heq : ∀ ϑ ∈ Icc (0:ℝ) T, G ϑ = g ϑ + ∫ τ in (0:ℝ)..ϑ, g τ * L τ ϑ) :
    ∫ ϑ in (0:ℝ)..T, ‖g ϑ‖ ^ 2 ≤ Real.exp (2 * Λ * T) * ∫ ϑ in (0:ℝ)..T, ‖G ϑ‖ ^ 2 := by
  set u : ℝ → ℝ := fun ϑ => ‖g ϑ‖ with hu
  set f : ℝ → ℝ := fun ϑ => ‖G ϑ‖ with hf
  have huc : Continuous u := hg.norm
  -- (1) u ≤ f + Λ ∫ u
  have h1 : ∀ ϑ ∈ Icc (0:ℝ) T, u ϑ ≤ f ϑ + Λ * ∫ τ in (0:ℝ)..ϑ, u τ := by
    intro ϑ hϑ
    have e : g ϑ = G ϑ - ∫ τ in (0:ℝ)..ϑ, g τ * L τ ϑ := by rw [heq ϑ hϑ]; ring
    have hI : ‖∫ τ in (0:ℝ)..ϑ, g τ * L τ ϑ‖ ≤ ∫ τ in (0:ℝ)..ϑ, Λ * u τ := by
      refine intervalIntegral.norm_integral_le_of_norm_le hϑ.1 (Filter.Eventually.of_forall
        fun τ _ => ?_) ((continuous_const.mul huc).intervalIntegrable _ _)
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hL τ ϑ) (norm_nonneg _)
    rw [intervalIntegral.integral_const_mul] at hI
    simp only [hu, hf]
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith)
  -- (2) Gronwall
  have h2 := gronwall_forward_L2 huc hG1 h1
  set H : ℝ → ℝ := fun ϑ => ∫ τ in (0:ℝ)..ϑ, Real.exp (Λ * (ϑ - τ)) * f τ with hH
  have h3 : ∀ ϑ ∈ Icc (0:ℝ) T, u ϑ ≤ f ϑ + Λ * H ϑ := by
    intro ϑ hϑ
    have := h2 ϑ hϑ
    have := h1 ϑ hϑ
    nlinarith
  -- (3) 逐点平方
  set c := (Real.exp (Λ * T) - 1) / Λ with hc
  have hcpos : 0 < c := by
    rw [hc]; apply div_pos _ hΛ
    have : 1 < Real.exp (Λ * T) := by have := Real.add_one_lt_exp (show Λ * T ≠ 0 by positivity); nlinarith [mul_pos hΛ hT]
    linarith
  set ε := Λ * c with hε
  have hεpos : 0 < ε := by positivity
  have hH0 : ∀ ϑ ∈ Icc (0:ℝ) T, 0 ≤ H ϑ := fun ϑ hϑ =>
    intervalIntegral.integral_nonneg hϑ.1 (fun τ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  have h4 : ∀ ϑ ∈ Icc (0:ℝ) T, u ϑ ^ 2 ≤ (1 + ε) * f ϑ ^ 2 + (1 + 1 / ε) * Λ ^ 2 * H ϑ ^ 2 := by
    intro ϑ hϑ
    have hu0 : 0 ≤ u ϑ := norm_nonneg _
    have h := h3 ϑ hϑ
    have hsq : u ϑ ^ 2 ≤ (f ϑ + Λ * H ϑ) ^ 2 := pow_le_pow_left₀ hu0 h 2
    -- (a + b)² ≤ (1+ε)a² + (1+1/ε) b²
    have key : (f ϑ + Λ * H ϑ) ^ 2 ≤ (1 + ε) * f ϑ ^ 2 + (1 + 1 / ε) * (Λ * H ϑ) ^ 2 := by
      have hsq2 : 0 ≤ (ε * f ϑ - Λ * H ϑ) ^ 2 / ε := div_nonneg (sq_nonneg _) hεpos.le
      have e : (1 + ε) * f ϑ ^ 2 + (1 + 1 / ε) * (Λ * H ϑ) ^ 2 - (f ϑ + Λ * H ϑ) ^ 2
          = (ε * f ϑ - Λ * H ϑ) ^ 2 / ε := by field_simp; ring
      linarith
    nlinarith
  -- (4) 积分
  have hHc : ContinuousOn H (uIcc 0 T) := contOn_H hT.le hG1
  have hint := intervalIntegral.integral_mono_on (a := 0) (b := T) hT.le
    ((huc.pow 2).intervalIntegrable (μ := volume) _ _)
    ((hG2.const_mul (1 + ε)).add ((hHc.pow 2).intervalIntegrable.const_mul ((1 + 1 / ε) * Λ ^ 2))) h4
  have hsplit : ∫ ϑ in (0:ℝ)..T, ((1 + ε) * f ϑ ^ 2 + (1 + 1 / ε) * Λ ^ 2 * H ϑ ^ 2)
      = (1 + ε) * (∫ ϑ in (0:ℝ)..T, f ϑ ^ 2) + (1 + 1 / ε) * Λ ^ 2 * ∫ ϑ in (0:ℝ)..T, H ϑ ^ 2 := by
    have i1 : IntervalIntegrable (fun ϑ => (1 + ε) * f ϑ ^ 2) volume 0 T := hG2.const_mul _
    have i2 : IntervalIntegrable (fun ϑ => (1 + 1 / ε) * Λ ^ 2 * H ϑ ^ 2) volume 0 T :=
      (hHc.pow 2).intervalIntegrable.const_mul _
    rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hHb := H_bound_L2 hΛ hT.le hG1 hG2
  have hF0 : 0 ≤ ∫ ϑ in (0:ℝ)..T, f ϑ ^ 2 := intervalIntegral.integral_nonneg hT.le (fun _ _ => sq_nonneg _)
  have hexp : Real.exp (2 * Λ * T) = (1 + ε) ^ 2 := by
    rw [hε, hc, mul_div_cancel₀ _ hΛ.ne', add_sub_cancel, ← Real.exp_natCast_mul]
    congr 1; push_cast; ring
  have hfin : (1 + ε) * (∫ ϑ in (0:ℝ)..T, f ϑ ^ 2) + (1 + 1 / ε) * Λ ^ 2 * ∫ ϑ in (0:ℝ)..T, H ϑ ^ 2
      ≤ (1 + ε) ^ 2 * ∫ ϑ in (0:ℝ)..T, f ϑ ^ 2 := by
    have hcoef : 0 ≤ (1 + 1 / ε) * Λ ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hHb hcoef
    have e : (1 + 1 / ε) * Λ ^ 2 * (c ^ 2 * ∫ ϑ in (0:ℝ)..T, f ϑ ^ 2)
        = (ε + ε ^ 2) * ∫ ϑ in (0:ℝ)..T, f ϑ ^ 2 := by
      rw [hε]; field_simp; ring
    nlinarith
  have hgoal : ∫ ϑ in (0:ℝ)..T, u ϑ ^ 2 ≤ (1 + ε) ^ 2 * ∫ ϑ in (0:ℝ)..T, f ϑ ^ 2 := by
    calc _ ≤ _ := hint
      _ = _ := hsplit
      _ ≤ _ := hfin
  rw [hexp]
  exact hgoal

end PaperVerify.RLM
