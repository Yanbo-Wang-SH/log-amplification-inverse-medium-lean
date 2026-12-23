import PaperVerify.FixPt

/-!
# The Volterra fixed point theorem with invariance only on a "good" subset

As `fixed_point_tube`, but the invariance `|Ψ ℓ| ≤ φ` is only required for `ℓ` in a set `G` which
contains `0` and is mapped into itself by `ℓ ↦ Ψ ℓ ∘ proj_{[0,1]}`.  The fixed point is the limit
of the Picard iterates; the invariance passes to it by the Lipschitz estimate.
-/

open Set Filter Topology intervalIntegral MeasureTheory

namespace PaperVerify.Chen

theorem fixed_point_tube_good {φ : ℝ → ℝ} (hφc : Continuous φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hφP : ∀ t, φ (projIcc (0:ℝ) 1 zero_le_one t) = φ t)
    (Ψ : (ℝ → ℝ) → ℝ → ℝ)
    (hcont : ∀ ℓ, Continuous ℓ → (∀ x, |ℓ x| ≤ φ x) → ContinuousOn (Ψ ℓ) (Icc 0 1))
    (G : (ℝ → ℝ) → Prop) (hG0 : G 0)
    (hGinv : ∀ ℓ, G ℓ → ∀ x ∈ Icc (0:ℝ) 1, |Ψ ℓ x| ≤ φ x)
    (hGstep : ∀ ℓ, G ℓ → G (fun t => Ψ ℓ (projIcc (0:ℝ) 1 zero_le_one t)))
    {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ ℓ₁ ℓ₂, Continuous ℓ₁ → (∀ x, |ℓ₁ x| ≤ φ x) → Continuous ℓ₂ → (∀ x, |ℓ₂ x| ≤ φ x) →
      ∀ x ∈ Icc (0:ℝ) 1, |Ψ ℓ₁ x - Ψ ℓ₂ x| ≤ L * ∫ t in (0:ℝ)..x, |ℓ₁ t - ℓ₂ t|) :
    ∃ ℓ, Continuous ℓ ∧ (∀ x, |ℓ x| ≤ φ x) ∧ ∀ x ∈ Icc (0:ℝ) 1, ℓ x = Ψ ℓ x := by
  set l : ℝ := 2 * L + 1 with hl_def
  have hl : 0 < l := by positivity
  set P : ℝ → Icc (0:ℝ) 1 := projIcc 0 1 zero_le_one
  have hP : Continuous P := continuous_projIcc
  let lh : C(Icc (0:ℝ) 1, ℝ) → ℝ → ℝ := fun h t =>
    clampc (φ t) (Real.exp (l * (P t : ℝ)) * h (P t))
  have hlh_c : ∀ h, Continuous (lh h) := fun h =>
    (hφc.neg).max (hφc.min ((Real.continuous_exp.comp (continuous_const.mul
      (continuous_subtype_val.comp hP))).mul (h.continuous.comp hP)))
  have hlh_b : ∀ h t, |lh h t| ≤ φ t := fun h t => clampc_le (hφ0 t)
  let Θf : C(Icc (0:ℝ) 1, ℝ) → Icc (0:ℝ) 1 → ℝ := fun h x =>
    Real.exp (-(l * x)) * Ψ (lh h) x
  have hΘc : ∀ h, Continuous (Θf h) := fun h => by
    have := (hcont (lh h) (hlh_c h) (hlh_b h)).restrict
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val).neg).mul this
  let Θ : C(Icc (0:ℝ) 1, ℝ) → C(Icc (0:ℝ) 1, ℝ) := fun h => ⟨Θf h, hΘc h⟩
  -- the basic Lipschitz estimate
  have hbasic : ∀ h₁ h₂ (x : ℝ), x ∈ Icc (0:ℝ) 1 →
      |Ψ (lh h₁) x - Ψ (lh h₂) x| ≤ L * (dist h₁ h₂ * Real.exp (l * x) / l) := by
    intro h₁ h₂ x hx
    set D := dist h₁ h₂
    have hD : 0 ≤ D := dist_nonneg
    have hpt : ∀ t ∈ Icc (0:ℝ) x, |lh h₁ t - lh h₂ t| ≤ D * Real.exp (l * t) := by
      intro t ht
      have ht1 : t ∈ Icc (0:ℝ) 1 := ⟨ht.1, ht.2.trans hx.2⟩
      have hPt : (P t : ℝ) = t := by simp [P, projIcc_of_mem zero_le_one ht1]
      refine (clampc_lip _ _ _).trans ?_
      rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), hPt, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [← Real.dist_eq]; exact ContinuousMap.dist_apply_le_dist _
    have hint : ∫ t in (0:ℝ)..x, |lh h₁ t - lh h₂ t| ≤ D * Real.exp (l * x) / l := by
      have := int_le_exp (g := fun t => |lh h₁ t - lh h₂ t|) hl hD hx.1
        (fun t ht => by rw [abs_abs]; exact hpt t ht)
      exact (le_abs_self _).trans this
    exact (hlip _ _ (hlh_c h₁) (hlh_b h₁) (hlh_c h₂) (hlh_b h₂) x hx).trans
      (mul_le_mul_of_nonneg_left hint hL)
  have hcontr : ∀ h₁ h₂, dist (Θ h₁) (Θ h₂) ≤ (1 / 2) * dist h₁ h₂ := by
    intro h₁ h₂
    set D := dist h₁ h₂
    have hD : 0 ≤ D := dist_nonneg
    rw [ContinuousMap.dist_le (by positivity)]
    intro x
    have hx := x.2
    show dist (Θf h₁ x) (Θf h₂ x) ≤ 1 / 2 * D
    rw [Real.dist_eq]
    have e : Θf h₁ x - Θf h₂ x = Real.exp (-(l * x)) * (Ψ (lh h₁) x - Ψ (lh h₂) x) := by
      simp only [Θf]; ring
    rw [e, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-(l * x)) * |Ψ (lh h₁) x - Ψ (lh h₂) x|
        ≤ Real.exp (-(l * x)) * (L * (D * Real.exp (l * x) / l)) := by
          gcongr; exact hbasic h₁ h₂ x hx
      _ = L / l * D := by rw [Real.exp_neg]; field_simp
      _ ≤ 1 / 2 * D := by
          apply mul_le_mul_of_nonneg_right _ hD
          rw [div_le_iff₀ hl]; linarith
  have hC : ContractingWith (1 / 2 : NNReal) Θ := by
    refine ⟨by norm_num, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun h₁ h₂ => ?_
    have := hcontr h₁ h₂
    simpa using this
  set h0 := ContractingWith.fixedPoint Θ hC
  have hfix : Θ h0 = h0 := ContractingWith.fixedPoint_isFixedPt hC
  -- the Picard iterates stay good
  have hstep : ∀ h, G (lh h) → lh (Θ h) = fun t => Ψ (lh h) (projIcc (0:ℝ) 1 zero_le_one t) := by
    intro h hG
    funext t
    show clampc (φ t) (Real.exp (l * (P t : ℝ)) * Θf h (P t)) = _
    have e : Real.exp (l * (P t : ℝ)) * Θf h (P t) = Ψ (lh h) (P t) := by
      show Real.exp (l * (P t : ℝ)) * (Real.exp (-(l * (P t : ℝ))) * Ψ (lh h) (P t)) = _
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [e, clampc_of]
    rw [← hφP t]
    exact hGinv _ hG _ (P t).2
  have hgood : ∀ n, G (lh (Θ^[n] 0)) := by
    intro n
    induction n with
    | zero =>
      have : lh 0 = 0 := by
        funext t
        show clampc (φ t) (Real.exp (l * (P t : ℝ)) * (0 : C(Icc (0:ℝ) 1, ℝ)) (P t)) = 0
        simp only [ContinuousMap.zero_apply, mul_zero]
        exact clampc_of (by simpa using hφ0 t)
      simpa [this] using hG0
    | succ n ih =>
      rw [Function.iterate_succ_apply', hstep _ ih]
      exact hGstep _ ih
  -- invariance for the fixed point by passing to the limit
  have htend := ContractingWith.tendsto_iterate_fixedPoint hC 0
  have hdist : Tendsto (fun n => dist (Θ^[n] 0) h0) atTop (𝓝 0) :=
    (tendsto_iff_dist_tendsto_zero).1 htend
  have hinv0 : ∀ x ∈ Icc (0:ℝ) 1, |Ψ (lh h0) x| ≤ φ x := by
    intro x hx
    have hb : ∀ n, |Ψ (lh h0) x| ≤ φ x + L * (dist (Θ^[n] 0) h0 * Real.exp (l * x) / l) := by
      intro n
      have h1 := hGinv _ (hgood n) x hx
      have h2 := hbasic (Θ^[n] 0) h0 x hx
      have := abs_sub_abs_le_abs_sub (Ψ (lh h0) x) (Ψ (lh (Θ^[n] 0)) x)
      rw [abs_sub_comm (Ψ (lh h0) x)] at this
      linarith
    have hlim : Tendsto (fun n => φ x + L * (dist (Θ^[n] 0) h0 * Real.exp (l * x) / l)) atTop
        (𝓝 (φ x + L * (0 * Real.exp (l * x) / l))) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul ((hdist.mul tendsto_const_nhds).div_const _))
    rw [zero_mul, zero_div, mul_zero, add_zero] at hlim
    exact ge_of_tendsto' hlim hb
  refine ⟨lh h0, hlh_c h0, hlh_b h0, fun x hx => ?_⟩
  have h1 : h0 ⟨x, hx⟩ = Θf h0 ⟨x, hx⟩ := by
    have := congrArg (fun h : C(Icc (0:ℝ) 1, ℝ) => h ⟨x, hx⟩) hfix
    exact this.symm
  have hPx : P x = ⟨x, hx⟩ := by simp [P, projIcc_of_mem zero_le_one hx]
  have e : Real.exp (l * (P x : ℝ)) * h0 (P x) = Ψ (lh h0) x := by
    rw [hPx, h1]
    show Real.exp (l * x) * (Real.exp (-(l * x)) * Ψ (lh h0) x) = _
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  show clampc (φ x) (Real.exp (l * (P x : ℝ)) * h0 (P x)) = _
  rw [e, clampc_of (hinv0 x hx)]

end PaperVerify.Chen
