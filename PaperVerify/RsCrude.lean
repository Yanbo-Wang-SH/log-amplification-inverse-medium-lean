import PaperVerify.RsObs

/-!
# A crude bound for the errors `e±` of a Riccati pair (no integration by parts)
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory
open PaperVerify.RLM PaperVerify.Bao
open scoped ComplexConjugate Real

namespace PaperVerify.Chen

/-- continuous induction on `[0,1]` -/
theorem cont_induction {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) {η : ℝ} (h0 : f 0 < η)
    (step : ∀ X ∈ Icc (0:ℝ) 1, (∀ t ∈ Icc 0 X, f t ≤ η) → f X < η) :
    ∀ x ∈ Icc (0:ℝ) 1, f x < η := by
  by_contra hne
  push_neg at hne
  obtain ⟨t0, ht0, ht0B⟩ := hne
  set S := Icc (0:ℝ) 1 ∩ f ⁻¹' Ici η
  have hSc : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSne : S.Nonempty := ⟨t0, ht0, ht0B⟩
  have hbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  set t1 := sInf S
  have ht1S : t1 ∈ S := hSc.csInf_mem hSne hbdd
  have ht1I := ht1S.1
  have hlt : ∀ t ∈ Icc (0:ℝ) 1, t < t1 → f t < η := fun t ht htl => by
    by_contra hc; push_neg at hc
    exact absurd (csInf_le hbdd ⟨ht, hc⟩) (not_le.2 htl)
  have ht1p : 0 < t1 := lt_of_le_of_ne ht1I.1 (fun h => by
    have := ht1S.2; rw [← h] at this; simp only [mem_preimage, mem_Ici] at this; linarith)
  have P : ∀ t ∈ Icc 0 t1, f t ≤ η := by
    intro t ht
    have htI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1, ht.2.trans ht1I.2⟩
    have hcl : t ∈ closure (Ico 0 t1) := by rw [closure_Ico ht1p.ne]; exact ht
    have hsub : Ico 0 t1 ⊆ Icc (0:ℝ) 1 := fun y hy => ⟨hy.1, hy.2.le.trans ht1I.2⟩
    exact ContinuousWithinAt.closure_le hcl ((hf t htI).mono hsub) continuousWithinAt_const
      fun y hy => (hlt y (hsub hy) hy.2).le
  have := step t1 ht1I P
  have h2 := ht1S.2; simp only [mem_preimage, mem_Ici] at h2
  linarith

namespace RObs

variable {a : ℝ} (T : RS a) {M : Med} {μ Q : ℝ} (hZ : M.InZ μ Q)
include hZ

/-- crude bound for `e₊`: `|e₊| ≤ 2c₁aH` -/
theorem ep_crude {H : ℝ} (hHp : 0 < H) (hH : ∀ t ∈ Icc (0:ℝ) 1, |hh T M t| ≤ H)
    (hsmall : Med.Ebar μ Q ^ 2 / μ * a * (2 * (Med.Ebar μ Q ^ 2 / μ) * a * H) ≤ 1 / 4)
    (ha0 : 0 < a) {k : ℝ} (hk : |k| ≤ a) (hd : T.d k = pz M.q k 0) :
    ∀ x ∈ Icc (0:ℝ) 1, ‖ep T M x k‖ ≤ 2 * (Med.Ebar μ Q ^ 2 / μ) * a * H := by
  set c1 := Med.Ebar μ Q ^ 2 / μ
  have hc1 : 0 < c1 := div_pos (pow_pos (Obs.Ebar_pos (M := M) hZ) 2) hZ.hμ
  have ha : 0 ≤ a := (abs_nonneg k).trans hk
  set η := 2 * c1 * a * H
  have hη : 0 < η := by positivity
  -- strict version with `η + ε`
  suffices h : ∀ ε > 0, ε ≤ η → ∀ x ∈ Icc (0:ℝ) 1, ‖ep T M x k‖ < η + ε by
    intro x hx
    by_contra hc; push_neg at hc
    have := h (min ((‖ep T M x k‖ - η) / 2) η) (lt_min (by linarith) hη) (min_le_right _ _) x hx
    have := min_le_left ((‖ep T M x k‖ - η) / 2) η
    linarith
  intro ε hε hεη
  refine fun x hx => lt_of_lt_of_le (cont_induction (f := fun x => ‖ep T M x k‖)
    (continuous_norm.comp_continuousOn (cont_ep T M hZ k)) (η := η + ε) ?_ ?_ x hx) le_rfl
  · simp [ep_zero T M hd]; linarith
  · intro X hX P
    rw [ep_rep T hZ hd hX]
    have hC : ∀ t ∈ Set.uIoc (0:ℝ) X,
        ‖Φp M k t X * (I * k * hh T M t - I * k * ep T M t k ^ 2)‖ ≤ c1 * (a * H + a * (η + ε) ^ 2) := by
      intro t ht
      rw [uIoc_of_le hX.1] at ht
      have ht1 : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.trans hX.2⟩
      have h1 : ‖Φp M k t X‖ ≤ c1 := by
        rw [← ΦpE_eq hZ ht1 hX]; exact norm_ΦpE hZ ht1 hX
      have h2 : ‖ep T M t k‖ ≤ η + ε := P t ⟨ht.1.le, ht.2⟩
      have h3 : ‖I * k * hh T M t - I * k * ep T M t k ^ 2‖ ≤ a * H + a * (η + ε) ^ 2 := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs]
          exact mul_le_mul hk (hH t ht1) (abs_nonneg _) ha
        · rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, norm_pow]
          exact mul_le_mul hk (pow_le_pow_left₀ (norm_nonneg _) h2 2) (by positivity) ha
      rw [norm_mul]
      exact mul_le_mul h1 h3 (norm_nonneg _) hc1.le
    have := norm_integral_le_of_norm_le_const hC
    rw [sub_zero, abs_of_nonneg hX.1] at this
    refine lt_of_le_of_lt (this.trans (mul_le_of_le_one_right (by positivity) hX.2)) ?_
    -- `c₁aH + c₁a(η+ε)² < η + ε` for small `ε`
    have e1 : c1 * (a * H) = η / 2 := by simp only [η]; ring
    have e2 : c1 * a * (η + ε) ≤ 1 / 2 := by
      have : c1 * a * η ≤ 1 / 4 := by simpa [η, mul_assoc] using hsmall
      nlinarith [mul_le_mul_of_nonneg_left hεη (by positivity : 0 ≤ c1 * a)]
    have e3 : c1 * (a * (η + ε) ^ 2) ≤ (η + ε) / 2 := by
      have := mul_le_mul_of_nonneg_right e2 (by linarith : 0 ≤ η + ε)
      nlinarith
    nlinarith

/-- crude bound for `e₋` -/
theorem em_crude {H : ℝ} (hHp : 0 < H) (hH : ∀ t ∈ Icc (0:ℝ) 1, |hh T M t| ≤ H)
    (hsmall : Med.Ebar μ Q ^ 2 / μ * a * (2 * (Med.Ebar μ Q ^ 2 / μ) * a * H) ≤ 1 / 4)
    (ha0 : 0 < a) {k : ℝ} (hk : |k| ≤ a) :
    ∀ x ∈ Icc (0:ℝ) 1, ‖em T M x k‖ ≤ 2 * (Med.Ebar μ Q ^ 2 / μ) * a * H := by
  set c1 := Med.Ebar μ Q ^ 2 / μ
  have hc1 : 0 < c1 := div_pos (pow_pos (Obs.Ebar_pos (M := M) hZ) 2) hZ.hμ
  have ha : 0 ≤ a := (abs_nonneg k).trans hk
  set η := 2 * c1 * a * H
  have hη : 0 < η := by positivity
  -- strict version with `η + ε`
  suffices h : ∀ ε > 0, ε ≤ η → ∀ x ∈ Icc (0:ℝ) 1, ‖em T M x k‖ < η + ε by
    intro x hx
    by_contra hc; push_neg at hc
    have := h (min ((‖em T M x k‖ - η) / 2) η) (lt_min (by linarith) hη) (min_le_right _ _) x hx
    have := min_le_left ((‖em T M x k‖ - η) / 2) η
    linarith
  intro ε hε hεη
  refine fun x hx => lt_of_lt_of_le (cont_induction (f := fun x => ‖em T M x k‖)
    (continuous_norm.comp_continuousOn (cont_em T M hZ k)) (η := η + ε) ?_ ?_ x hx) le_rfl
  · simp [em_zero T M k]; linarith
  · intro X hX P
    rw [em_rep T hZ k hX]
    have hC : ∀ t ∈ Set.uIoc (0:ℝ) X,
        ‖Φm M k t X * (-(I * k * hh T M t) + I * k * em T M t k ^ 2)‖ ≤ c1 * (a * H + a * (η + ε) ^ 2) := by
      intro t ht
      rw [uIoc_of_le hX.1] at ht
      have ht1 : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.trans hX.2⟩
      have h1 : ‖Φm M k t X‖ ≤ c1 := by
        rw [← ΦmE_eq hZ ht1 hX]; exact norm_ΦmE hZ ht1 hX
      have h2 : ‖em T M t k‖ ≤ η + ε := P t ⟨ht.1.le, ht.2⟩
      have h3 : ‖-(I * k * hh T M t) + I * k * em T M t k ^ 2‖ ≤ a * H + a * (η + ε) ^ 2 := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_neg, norm_mul, norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs]
          exact mul_le_mul hk (hH t ht1) (abs_nonneg _) ha
        · rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, norm_pow]
          exact mul_le_mul hk (pow_le_pow_left₀ (norm_nonneg _) h2 2) (by positivity) ha
      rw [norm_mul]
      exact mul_le_mul h1 h3 (norm_nonneg _) hc1.le
    have := norm_integral_le_of_norm_le_const hC
    rw [sub_zero, abs_of_nonneg hX.1] at this
    refine lt_of_le_of_lt (this.trans (mul_le_of_le_one_right (by positivity) hX.2)) ?_
    -- `c₁aH + c₁a(η+ε)² < η + ε` for small `ε`
    have e1 : c1 * (a * H) = η / 2 := by simp only [η]; ring
    have e2 : c1 * a * (η + ε) ≤ 1 / 2 := by
      have : c1 * a * η ≤ 1 / 4 := by simpa [η, mul_assoc] using hsmall
      nlinarith [mul_le_mul_of_nonneg_left hεη (by positivity : 0 ≤ c1 * a)]
    have e3 : c1 * (a * (η + ε) ^ 2) ≤ (η + ε) / 2 := by
      have := mul_le_mul_of_nonneg_right e2 (by linarith : 0 ≤ η + ε)
      nlinarith
    nlinarith

end RObs

end PaperVerify.Chen
