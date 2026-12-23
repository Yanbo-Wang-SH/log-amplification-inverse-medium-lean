/-
  论文：Sharp stability estimates and recursive linearization for the one-dimensional multi-frequency inverse medium problem
  Lemma `lem:fourier` 第二个结论：Volterra 算子 (I + 𝒦)g(ϑ) = g(ϑ) + ∫₀^ϑ g(τ)L(τ,ϑ)dτ，
  |L| ≤ Λ ⇒ ‖(I+𝒦)⁻¹‖_{L²(0,T)} ≤ e^{ΛT}（论文 T = 2T₁）。
  证明（不用 Neumann 级数）：|g| ≤ |G| + Λ∫₀^ϑ|g| ⇒ Gronwall ⇒ |g| ≤ |G| + ΛH，
  H(ϑ) = ∫₀^ϑ e^{Λ(ϑ-τ)}|G(τ)|dτ；加权 Cauchy–Schwarz 与三角形 Fubini 给出
  ‖H‖ ≤ ((e^{ΛT}-1)/Λ)‖G‖，再用 (a+b)² ≤ (1+ε)a² + (1+1/ε)b²。常数与论文一致。
-/
import PaperVerify.Haraux
import PaperVerify.Fractional.ModalGeneral

open MeasureTheory Set intervalIntegral

namespace PaperVerify.RLM

/-- 加权 Cauchy–Schwarz：`(∫ wφ)² ≤ (∫ w)(∫ wφ²)`（w ≥ 0）。 -/
lemma weighted_cs {w φ : ℝ → ℝ} (hw : Continuous w) (hφ : Continuous φ) {a b : ℝ} (hab : a ≤ b)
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
    · exact (hw.mul (hφ.pow 2)).intervalIntegrable _ _
    · exact (continuous_const.mul (hw.mul hφ)).intervalIntegrable _ _
    · exact ((hw.mul (hφ.pow 2)).sub (continuous_const.mul (hw.mul hφ))).intervalIntegrable _ _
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


theorem integral_triangle_swap_real {T : ℝ} (hT : 0 ≤ T) {k h : ℝ → ℝ}
    (hk : IntegrableOn k (Ioc 0 T)) (hh : IntegrableOn h (Ioc 0 T)) :
    ∫ s in (0:ℝ)..T, k s * ∫ r in (0:ℝ)..s, h r
      = ∫ r in (0:ℝ)..T, h r * ∫ s in r..T, k s := by
  set μ : Measure ℝ := volume.restrict (Ioc (0:ℝ) T) with hμ
  set S : Set (ℝ × ℝ) := {p | p.2 ≤ p.1} with hS
  have hSm : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  set F : ℝ × ℝ → ℝ := S.indicator (fun p => k p.1 * h p.2) with hF
  have hFint : Integrable F (μ.prod μ) := (Integrable.mul_prod hk hh).indicator hSm
  have hswap := integral_integral_swap (f := fun s r => F (s, r)) hFint
  have hL : ∀ s ∈ Ioc (0:ℝ) T, ∫ r, F (s, r) ∂μ = k s * ∫ r in (0:ℝ)..s, h r := by
    intro s hs
    have e : (fun r => F (s, r)) = fun r => (Iic s).indicator (fun r => k s * h r) r := by
      funext r
      simp only [hF, Set.indicator_apply, hS, Set.mem_setOf_eq, Set.mem_Iic]
    rw [e, intervalIntegral.integral_of_le hs.1.le, ← MeasureTheory.integral_const_mul, hμ,
      setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right hs.2]
  have hR : ∀ r ∈ Ioc (0:ℝ) T, ∫ s, F (s, r) ∂μ = h r * ∫ s in r..T, k s := by
    intro r hr
    have e : (fun s => F (s, r)) = fun s => (Ici r).indicator (fun s => k s * h r) s := by
      funext s
      simp only [hF, Set.indicator_apply, hS, Set.mem_setOf_eq, Set.mem_Ici]
    have hset : Ioc (0:ℝ) T ∩ Ici r = Icc r T := by
      ext x
      simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨lt_of_lt_of_le hr.1 h1, h2⟩, h1⟩
    rw [e, hμ, setIntegral_indicator measurableSet_Ici, hset, integral_Icc_eq_integral_Ioc,
      MeasureTheory.integral_mul_const, ← intervalIntegral.integral_of_le hr.2]
    ring
  calc ∫ s in (0:ℝ)..T, k s * ∫ r in (0:ℝ)..s, h r
      = ∫ s, ∫ r, F (s, r) ∂μ ∂μ := by
        rw [intervalIntegral.integral_of_le hT, hμ]
        exact setIntegral_congr_fun measurableSet_Ioc (fun s hs => (hL s hs).symm)
    _ = ∫ r, ∫ s, F (s, r) ∂μ ∂μ := hswap
    _ = ∫ r in (0:ℝ)..T, h r * ∫ s in r..T, k s := by
        rw [intervalIntegral.integral_of_le hT, hμ]
        exact setIntegral_congr_fun measurableSet_Ioc hR


/-- 前向 Gronwall：`u ≤ f + Λ∫₀^ϑ u` ⇒ `∫₀^ϑ u ≤ ∫₀^ϑ e^{Λ(ϑ-τ)} f(τ) dτ`。 -/
lemma gronwall_forward {u f : ℝ → ℝ} (hu : Continuous u) (hf : Continuous f) {Λ T : ℝ}
    (hle : ∀ ϑ ∈ Icc (0:ℝ) T, u ϑ ≤ f ϑ + Λ * ∫ τ in (0:ℝ)..ϑ, u τ) :
    ∀ ϑ ∈ Icc (0:ℝ) T, ∫ τ in (0:ℝ)..ϑ, u τ ≤ ∫ τ in (0:ℝ)..ϑ, Real.exp (Λ * (ϑ - τ)) * f τ := by
  set R : ℝ → ℝ := fun ϑ => ∫ τ in (0:ℝ)..ϑ, u τ with hR
  set P : ℝ → ℝ := fun ϑ => ∫ τ in (0:ℝ)..ϑ, Real.exp (-(Λ * τ)) * f τ with hP
  have hRd : ∀ ϑ, HasDerivAt R (u ϑ) ϑ := fun ϑ => (hu.integral_hasStrictDerivAt 0 ϑ).hasDerivAt
  have hPc : Continuous fun τ => Real.exp (-(Λ * τ)) * f τ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul hf
  have hPd : ∀ ϑ, HasDerivAt P (Real.exp (-(Λ * ϑ)) * f ϑ) ϑ :=
    fun ϑ => (hPc.integral_hasStrictDerivAt 0 ϑ).hasDerivAt
  set W : ℝ → ℝ := fun ϑ => Real.exp (-(Λ * ϑ)) * R ϑ - P ϑ with hW
  set W' : ℝ → ℝ := fun ϑ => Real.exp (-(Λ * ϑ)) * (u ϑ - Λ * R ϑ - f ϑ) with hW'
  have hWd : ∀ ϑ, HasDerivAt W (W' ϑ) ϑ := by
    intro ϑ
    have h1 : HasDerivAt (fun ϑ : ℝ => Real.exp (-(Λ * ϑ))) (Real.exp (-(Λ * ϑ)) * (-Λ)) ϑ := by
      have := ((hasDerivAt_id ϑ).const_mul Λ).neg.exp
      simpa using this
    exact ((h1.mul (hRd ϑ)).sub (hPd ϑ)).congr_deriv (by simp only [hW']; ring)
  have hRc : Continuous R := continuous_iff_continuousAt.mpr fun ϑ => (hRd ϑ).continuousAt
  have hW'c : Continuous W' :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
      ((hu.sub (continuous_const.mul hRc)).sub hf)
  intro ϑ hϑ
  have hW0 : W 0 = 0 := by simp [hW, hR, hP]
  have hWle : W ϑ ≤ 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := ϑ)
      (fun x _ => hWd x) (hW'c.intervalIntegrable (μ := volume) _ _)
    have hnp : ∫ x in (0:ℝ)..ϑ, W' x ≤ 0 := by
      have := intervalIntegral.integral_mono_on hϑ.1 (hW'c.intervalIntegrable (μ := volume) _ _)
        (intervalIntegrable_const (c := (0:ℝ))) (fun x hx => by
          simp only [hW']
          have h1 := hle x ⟨hx.1, hx.2.trans hϑ.2⟩
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by simp only [hR] at *; linarith))
      simpa using this
    linarith
  -- e^{-Λϑ} R(ϑ) ≤ P(ϑ) ⇒ R(ϑ) ≤ e^{Λϑ} P(ϑ)
  simp only [hW] at hWle
  have hexp : 0 < Real.exp (Λ * ϑ) := Real.exp_pos _
  have h2 : R ϑ ≤ Real.exp (Λ * ϑ) * P ϑ := by
    have : Real.exp (Λ * ϑ) * (Real.exp (-(Λ * ϑ)) * R ϑ) = R ϑ := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [← this]; exact mul_le_mul_of_nonneg_left (by linarith) hexp.le
  refine h2.trans (le_of_eq ?_)
  simp only [hP]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  show Real.exp (Λ * ϑ) * (Real.exp (-(Λ * τ)) * f τ) = Real.exp (Λ * (ϑ - τ)) * f τ
  rw [← mul_assoc, ← Real.exp_add]; congr 2; ring


lemma integral_exp_lin {Λ a b : ℝ} (hΛ : Λ ≠ 0) :
    ∫ u in a..b, Real.exp (Λ * u) = (Real.exp (Λ * b) - Real.exp (Λ * a)) / Λ := by
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun u => Real.exp (Λ * u) / Λ) (Real.exp (Λ * x)) x := by
    intro x _
    have := (((hasDerivAt_id x).const_mul Λ).exp).div_const Λ
    refine this.congr_deriv ?_
    simp only [id, mul_one]; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  ring

/-- `H(ϑ) = ∫₀^ϑ e^{Λ(ϑ-τ)} f(τ) dτ` 的 L² 估计：`∫₀ᵀ H² ≤ c² ∫₀ᵀ f²`，`c = (e^{ΛT}-1)/Λ`。 -/
lemma H_bound {f : ℝ → ℝ} (hf : Continuous f) {Λ T : ℝ} (hΛ : 0 < Λ) (hT : 0 ≤ T) :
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
    have h1 := weighted_cs (hw ϑ) hf hϑ.1 (fun τ _ => (Real.exp_pos _).le)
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
  -- 连续性
  have hh : Continuous fun τ => Real.exp (-(Λ * τ)) * f τ ^ 2 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul (hf.pow 2)
  have hk : Continuous fun ϑ => Real.exp (Λ * ϑ) := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hHc : Continuous fun ϑ => (∫ τ in (0:ℝ)..ϑ, Real.exp (Λ * (ϑ - τ)) * f τ) ^ 2 := by
    have e : (fun ϑ => ∫ τ in (0:ℝ)..ϑ, Real.exp (Λ * (ϑ - τ)) * f τ)
        = fun ϑ => Real.exp (Λ * ϑ) * ∫ τ in (0:ℝ)..ϑ, Real.exp (-(Λ * τ)) * f τ := by
      funext ϑ
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ _ => ?_
      show Real.exp (Λ * (ϑ - τ)) * f τ = Real.exp (Λ * ϑ) * (Real.exp (-(Λ * τ)) * f τ)
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hp : Continuous fun ϑ => ∫ τ in (0:ℝ)..ϑ, Real.exp (-(Λ * τ)) * f τ :=
      continuous_iff_continuousAt.mpr fun ϑ =>
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul hf).integral_hasStrictDerivAt 0 ϑ).hasDerivAt.continuousAt
    have hH1 : Continuous fun ϑ => ∫ τ in (0:ℝ)..ϑ, Real.exp (Λ * (ϑ - τ)) * f τ := by
      rw [e]; exact hk.mul hp
    exact hH1.pow 2
  have hpc : Continuous fun ϑ => ∫ τ in (0:ℝ)..ϑ, Real.exp (Λ * ϑ) * (Real.exp (-(Λ * τ)) * f τ ^ 2) := by
    have e : (fun ϑ => ∫ τ in (0:ℝ)..ϑ, Real.exp (Λ * ϑ) * (Real.exp (-(Λ * τ)) * f τ ^ 2))
        = fun ϑ => Real.exp (Λ * ϑ) * ∫ τ in (0:ℝ)..ϑ, Real.exp (-(Λ * τ)) * f τ ^ 2 := by
      funext ϑ; rw [intervalIntegral.integral_const_mul]
    rw [e]
    exact hk.mul (continuous_iff_continuousAt.mpr fun ϑ => (hh.integral_hasStrictDerivAt 0 ϑ).hasDerivAt.continuousAt)
  have step1 : ∫ ϑ in (0:ℝ)..T, (∫ τ in (0:ℝ)..ϑ, Real.exp (Λ * (ϑ - τ)) * f τ) ^ 2
      ≤ ∫ ϑ in (0:ℝ)..T, c * ∫ τ in (0:ℝ)..ϑ, Real.exp (Λ * ϑ) * (Real.exp (-(Λ * τ)) * f τ ^ 2) :=
    intervalIntegral.integral_mono_on hT (hHc.intervalIntegrable (μ := volume) _ _)
    ((continuous_const.mul hpc).intervalIntegrable (μ := volume) _ _) hpt
  rw [intervalIntegral.integral_const_mul] at step1
  -- 三角形 Fubini
  have hswap := integral_triangle_swap_real hT (k := fun ϑ => Real.exp (Λ * ϑ))
    (h := fun τ => Real.exp (-(Λ * τ)) * f τ ^ 2)
    (hk.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
    (hh.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
  have e3 : ∫ ϑ in (0:ℝ)..T, ∫ τ in (0:ℝ)..ϑ, Real.exp (Λ * ϑ) * (Real.exp (-(Λ * τ)) * f τ ^ 2)
      = ∫ ϑ in (0:ℝ)..T, Real.exp (Λ * ϑ) * ∫ τ in (0:ℝ)..ϑ, Real.exp (-(Λ * τ)) * f τ ^ 2 :=
    intervalIntegral.integral_congr fun ϑ _ => intervalIntegral.integral_const_mul _ _
  rw [e3, hswap] at step1
  have step2 : ∫ τ in (0:ℝ)..T, Real.exp (-(Λ * τ)) * f τ ^ 2 * ∫ ϑ in τ..T, Real.exp (Λ * ϑ)
      ≤ ∫ τ in (0:ℝ)..T, c * f τ ^ 2 := by
    show _ ≤ ∫ τ in (0:ℝ)..T, c * f τ ^ 2
    have hcont : Continuous fun τ => Real.exp (-(Λ * τ)) * f τ ^ 2 * ∫ ϑ in τ..T, Real.exp (Λ * ϑ) := by
      refine hh.mul ?_
      have e : (fun τ => ∫ ϑ in τ..T, Real.exp (Λ * ϑ)) = fun τ => (Real.exp (Λ * T) - Real.exp (Λ * τ)) / Λ := by
        funext τ; exact integral_exp_lin hΛ.ne'
      rw [e]; exact (continuous_const.sub hk).div_const _
    refine intervalIntegral.integral_mono_on hT (hcont.intervalIntegrable _ _)
      ((continuous_const.mul (hf.pow 2)).intervalIntegrable _ _) (fun τ hτ => ?_)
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


/-- **lem:fourier（逆算子的界）**：`G = (I + 𝒦) g`，`|L| ≤ Λ` ⇒ `‖g‖_{L²(0,T)}² ≤ e^{2ΛT} ‖G‖_{L²(0,T)}²`。 -/
theorem volterra_inverse_bound {T Λ : ℝ} (hT : 0 < T) (hΛ : 0 < Λ) {g G : ℝ → ℂ}
    (hg : Continuous g) (hG : Continuous G) {L : ℝ → ℝ → ℂ} (hL : ∀ τ ϑ, ‖L τ ϑ‖ ≤ Λ)
    (hLi : ∀ ϑ ∈ Icc (0:ℝ) T, IntervalIntegrable (fun τ => g τ * L τ ϑ) volume 0 ϑ)
    (heq : ∀ ϑ ∈ Icc (0:ℝ) T, G ϑ = g ϑ + ∫ τ in (0:ℝ)..ϑ, g τ * L τ ϑ) :
    ∫ ϑ in (0:ℝ)..T, ‖g ϑ‖ ^ 2 ≤ Real.exp (2 * Λ * T) * ∫ ϑ in (0:ℝ)..T, ‖G ϑ‖ ^ 2 := by
  set u : ℝ → ℝ := fun ϑ => ‖g ϑ‖ with hu
  set f : ℝ → ℝ := fun ϑ => ‖G ϑ‖ with hf
  have huc : Continuous u := hg.norm
  have hfc : Continuous f := hG.norm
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
  have h2 := gronwall_forward huc hfc h1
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
  have hHc : Continuous H := by
    have e : H = fun ϑ => Real.exp (Λ * ϑ) * ∫ τ in (0:ℝ)..ϑ, Real.exp (-(Λ * τ)) * f τ := by
      funext ϑ
      simp only [hH]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ _ => ?_
      show Real.exp (Λ * (ϑ - τ)) * f τ = Real.exp (Λ * ϑ) * (Real.exp (-(Λ * τ)) * f τ)
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [e]
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_iff_continuousAt.mpr fun ϑ =>
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul hfc).integral_hasStrictDerivAt 0 ϑ).hasDerivAt.continuousAt)
  have hint := intervalIntegral.integral_mono_on (a := 0) (b := T) hT.le
    ((huc.pow 2).intervalIntegrable (μ := volume) _ _)
    (((continuous_const.mul (hfc.pow 2)).add (continuous_const.mul (hHc.pow 2))).intervalIntegrable
      (μ := volume) _ _) h4
  have hsplit : ∫ ϑ in (0:ℝ)..T, ((1 + ε) * f ϑ ^ 2 + (1 + 1 / ε) * Λ ^ 2 * H ϑ ^ 2)
      = (1 + ε) * (∫ ϑ in (0:ℝ)..T, f ϑ ^ 2) + (1 + 1 / ε) * Λ ^ 2 * ∫ ϑ in (0:ℝ)..T, H ϑ ^ 2 := by
    have i1 : IntervalIntegrable (fun ϑ => (1 + ε) * f ϑ ^ 2) volume 0 T :=
      (continuous_const.mul (hfc.pow 2)).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun ϑ => (1 + 1 / ε) * Λ ^ 2 * H ϑ ^ 2) volume 0 T :=
      (continuous_const.mul (hHc.pow 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hHb := H_bound hfc hΛ hT.le (T := T)
  have hF0 : 0 ≤ ∫ ϑ in (0:ℝ)..T, f ϑ ^ 2 := intervalIntegral.integral_nonneg hT.le (fun _ _ => sq_nonneg _)
  have hexp : Real.exp (2 * Λ * T) = (1 + ε) ^ 2 := by
    rw [hε, hc, mul_div_cancel₀ _ hΛ.ne', add_sub_cancel, ← Real.exp_nat_mul]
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
