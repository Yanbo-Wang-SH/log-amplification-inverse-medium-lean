import PaperVerify.ChenObs15
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Existence for a linear Volterra equation of the second kind

`g(x) = f(x) + c(x) ∫₀ˣ ∫₀ˢ κ(s,t) g(t) dt ds` on `[0,1]` has a continuous solution
(Banach's fixed point theorem in `C([0,1])` with the weight `e^{-λx}`).
-/

open Set Filter Topology intervalIntegral MeasureTheory

namespace PaperVerify.Chen

lemma int_exp_mul {l : ℝ} (hl : 0 < l) (s : ℝ) :
    ∫ t in (0:ℝ)..s, Real.exp (l * t) = (Real.exp (l * s) - 1) / l := by
  rw [intervalIntegral.integral_comp_mul_left (fun t => Real.exp t) hl.ne', integral_exp, mul_zero,
    Real.exp_zero, smul_eq_mul]
  field_simp

/-- `|∫₀ˢ g| ≤ A e^{ls}/l` when `|g(t)| ≤ A e^{lt}` -/
lemma int_le_exp {g : ℝ → ℝ} {l A s : ℝ} (hl : 0 < l) (hA : 0 ≤ A) (hs : 0 ≤ s)
    (hg : ∀ t ∈ Icc 0 s, |g t| ≤ A * Real.exp (l * t)) :
    |∫ t in (0:ℝ)..s, g t| ≤ A * Real.exp (l * s) / l := by
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (g := fun t => A * Real.exp (l * t)) hs
    (Filter.Eventually.of_forall fun t ht => (Real.norm_eq_abs _).symm ▸ hg t ⟨ht.1.le, ht.2⟩)
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 s)
  have h2 : ∫ t in (0:ℝ)..s, A * Real.exp (l * t) = A * ((Real.exp (l * s) - 1) / l) := by
    rw [intervalIntegral.integral_const_mul, int_exp_mul hl]
  rw [h2, Real.norm_eq_abs] at h
  refine h.trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hl.le) hA

theorem volterra_exists {f c : ℝ → ℝ} {κ : ℝ → ℝ → ℝ} (hf : Continuous f) (hc : Continuous c)
    (hκ : Continuous (Function.uncurry κ)) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ x ∈ Icc (0:ℝ) 1,
      g x = f x + c x * ∫ s in (0:ℝ)..x, ∫ t in (0:ℝ)..s, κ s t * g t := by
  obtain ⟨Cc, hCc⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)).exists_bound_of_continuousOn hκ.continuousOn
  have hCc0 : 0 ≤ Cc := (norm_nonneg _).trans (hCc 0 ⟨le_rfl, zero_le_one⟩)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK (0, 0) ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩)
  set l : ℝ := Cc * K + 2 with hl_def
  have hl : 0 < l := by positivity
  have hl2 : Cc * K / l ^ 2 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set P : ℝ → Icc (0:ℝ) 1 := projIcc 0 1 zero_le_one
  have hP : Continuous P := continuous_projIcc
  -- the extension of `h ∈ C([0,1])`
  let ext : C(Icc (0:ℝ) 1, ℝ) → ℝ → ℝ := fun h t => h (P t)
  have hext : ∀ h, Continuous (ext h) := fun h => h.continuous.comp hP
  have hextI : ∀ h (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1), ext h t = h ⟨t, ht⟩ := fun h t ht => by
    simp only [ext, P, projIcc_of_mem zero_le_one ht]
  let inner : C(Icc (0:ℝ) 1, ℝ) → ℝ → ℝ := fun h s =>
    ∫ t in (0:ℝ)..s, κ s t * (Real.exp (l * t) * ext h t)
  have hinner : ∀ h, Continuous (inner h) := fun h =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun s t => κ s t * (Real.exp (l * t) * ext h t))
      (hκ.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul
        ((hext h).comp continuous_snd))) continuous_id
  have houter : ∀ h, Continuous fun y => ∫ s in (0:ℝ)..y, inner h s := fun h =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun _ s => inner h s) ((hinner h).comp continuous_snd) continuous_id
  let Ψf : C(Icc (0:ℝ) 1, ℝ) → Icc (0:ℝ) 1 → ℝ := fun h x =>
    Real.exp (-(l * x)) * (f x + c x * ∫ s in (0:ℝ)..x, inner h s)
  have hΨc : ∀ h, Continuous (Ψf h) := fun h =>
    (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val).neg).mul
      ((hf.comp continuous_subtype_val).add ((hc.comp continuous_subtype_val).mul
        ((houter h).comp continuous_subtype_val)))
  let Ψ : C(Icc (0:ℝ) 1, ℝ) → C(Icc (0:ℝ) 1, ℝ) := fun h => ⟨Ψf h, hΨc h⟩
  -- contraction
  have hcontr : ∀ h₁ h₂, dist (Ψ h₁) (Ψ h₂) ≤ (1 / 2) * dist h₁ h₂ := by
    intro h₁ h₂
    set D := dist h₁ h₂
    have hD : 0 ≤ D := dist_nonneg
    rw [ContinuousMap.dist_le (by positivity)]
    intro x
    have hx := x.2
    have hpt : ∀ t, |ext h₁ t - ext h₂ t| ≤ D := fun t => by
      rw [← Real.dist_eq]; exact ContinuousMap.dist_apply_le_dist _
    -- inner difference
    have hin : ∀ s ∈ Icc (0:ℝ) (x : ℝ), |inner h₁ s - inner h₂ s| ≤ K * D * Real.exp (l * s) / l := by
      intro s hs
      have e : inner h₁ s - inner h₂ s =
          ∫ t in (0:ℝ)..s, κ s t * (Real.exp (l * t) * (ext h₁ t - ext h₂ t)) := by
        simp only [inner]
        rw [← intervalIntegral.integral_sub]
        · congr 1; funext t; ring
        all_goals exact (Continuous.intervalIntegrable (by
          exact ((hκ.comp (continuous_const.prodMk continuous_id)).mul
            ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hext _)))) _ _)
      rw [e]
      refine int_le_exp hl (by positivity) hs.1 fun t ht => ?_
      have hs1 : s ∈ Icc (0:ℝ) 1 := ⟨hs.1, hs.2.trans hx.2⟩
      have ht1 : t ∈ Icc (0:ℝ) 1 := ⟨ht.1, ht.2.trans hs1.2⟩
      have hk := hK (s, t) ⟨hs1, ht1⟩
      rw [Real.norm_eq_abs] at hk
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |κ s t| * (Real.exp (l * t) * |ext h₁ t - ext h₂ t|)
          ≤ K * (Real.exp (l * t) * D) :=
            mul_le_mul hk (mul_le_mul_of_nonneg_left (hpt t) (Real.exp_pos _).le)
              (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) hK0
        _ = K * D * Real.exp (l * t) := by ring
    have hout : |(∫ s in (0:ℝ)..x, inner h₁ s) - ∫ s in (0:ℝ)..x, inner h₂ s| ≤
        K * D * Real.exp (l * x) / l / l := by
      rw [← intervalIntegral.integral_sub ((hinner h₁).intervalIntegrable _ _)
        ((hinner h₂).intervalIntegrable _ _)]
      have := int_le_exp (g := fun s => inner h₁ s - inner h₂ s) (A := K * D / l) hl
        (by positivity) hx.1 (fun s hs => by
          have := hin s hs; rwa [mul_div_right_comm] at this)
      refine this.trans (le_of_eq ?_); ring
    show dist (Ψf h₁ x) (Ψf h₂ x) ≤ 1 / 2 * D
    rw [Real.dist_eq]
    have e : Ψf h₁ x - Ψf h₂ x = Real.exp (-(l * x)) * (c x *
        ((∫ s in (0:ℝ)..x, inner h₁ s) - ∫ s in (0:ℝ)..x, inner h₂ s)) := by
      simp only [Ψf]; ring
    rw [e, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul]
    have hcx : |c x| ≤ Cc := by have := hCc x hx; rwa [Real.norm_eq_abs] at this
    calc Real.exp (-(l * x)) * (|c x| * |(∫ s in (0:ℝ)..x, inner h₁ s) - ∫ s in (0:ℝ)..x, inner h₂ s|)
        ≤ Real.exp (-(l * x)) * (Cc * (K * D * Real.exp (l * x) / l / l)) := by gcongr
      _ = Cc * K / l ^ 2 * D := by
          rw [Real.exp_neg]; field_simp
      _ ≤ 1 / 2 * D := mul_le_mul_of_nonneg_right hl2 hD
  have hC : ContractingWith (1 / 2 : NNReal) Ψ := by
    refine ⟨by norm_num, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun h₁ h₂ => ?_
    have := hcontr h₁ h₂
    simpa using this
  set h0 := ContractingWith.fixedPoint Ψ hC
  have hfix : Ψ h0 = h0 := ContractingWith.fixedPoint_isFixedPt hC
  refine ⟨fun x => Real.exp (l * x) * ext h0 x,
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hext h0), fun x hx => ?_⟩
  have h1 : h0 ⟨x, hx⟩ = Ψf h0 ⟨x, hx⟩ := by
    have := congrArg (fun h : C(Icc (0:ℝ) 1, ℝ) => h ⟨x, hx⟩) hfix
    exact this.symm
  show Real.exp (l * x) * ext h0 x =
    f x + c x * ∫ s in (0:ℝ)..x, ∫ t in (0:ℝ)..s, κ s t * (Real.exp (l * t) * ext h0 t)
  rw [hextI h0 x hx, h1]
  show Real.exp (l * x) * (Real.exp (-(l * x)) * (f x + c x * ∫ s in (0:ℝ)..x, inner h0 s)) = _
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

end PaperVerify.Chen
