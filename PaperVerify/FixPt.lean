import PaperVerify.RsLip

/-!
# A fixed point theorem for Volterra-type maps on a closed tube

If `Ψ` maps the tube `{ℓ : |ℓ| ≤ φ on [0,1]}` into itself and is Lipschitz in the Volterra sense
`|Ψℓ₁(x) - Ψℓ₂(x)| ≤ L ∫₀ˣ |ℓ₁ - ℓ₂|`, then `Ψ` has a fixed point in the tube.
-/

open Set Filter Topology intervalIntegral MeasureTheory

namespace PaperVerify.Chen

/-- clamp `y` to `[-c, c]` -/
noncomputable def clampc (c y : ℝ) : ℝ := max (-c) (min c y)

lemma clampc_le {c y : ℝ} (hc : 0 ≤ c) : |clampc c y| ≤ c := by
  unfold clampc; rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

lemma clampc_of {c y : ℝ} (h : |y| ≤ c) : clampc c y = y := by
  unfold clampc; rw [abs_le] at h
  rw [min_eq_right h.2, max_eq_right h.1]

lemma clampc_lip (c y z : ℝ) : |clampc c y - clampc c z| ≤ |y - z| := by
  unfold clampc
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  exact max_le (abs_nonneg _) le_rfl

theorem fixed_point_tube {φ : ℝ → ℝ} (hφc : Continuous φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (Ψ : (ℝ → ℝ) → ℝ → ℝ)
    (hcont : ∀ ℓ, Continuous ℓ → (∀ x, |ℓ x| ≤ φ x) → ContinuousOn (Ψ ℓ) (Icc 0 1))
    (hinv : ∀ ℓ, Continuous ℓ → (∀ x, |ℓ x| ≤ φ x) → ∀ x ∈ Icc (0:ℝ) 1, |Ψ ℓ x| ≤ φ x)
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
  have hcontr : ∀ h₁ h₂, dist (Θ h₁) (Θ h₂) ≤ (1 / 2) * dist h₁ h₂ := by
    intro h₁ h₂
    set D := dist h₁ h₂
    have hD : 0 ≤ D := dist_nonneg
    rw [ContinuousMap.dist_le (by positivity)]
    intro x
    have hx := x.2
    have hpt : ∀ t ∈ Icc (0:ℝ) (x : ℝ), |lh h₁ t - lh h₂ t| ≤ D * Real.exp (l * t) := by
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
    show dist (Θf h₁ x) (Θf h₂ x) ≤ 1 / 2 * D
    rw [Real.dist_eq]
    have e : Θf h₁ x - Θf h₂ x = Real.exp (-(l * x)) * (Ψ (lh h₁) x - Ψ (lh h₂) x) := by
      simp only [Θf]; ring
    rw [e, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := hlip _ _ (hlh_c h₁) (hlh_b h₁) (hlh_c h₂) (hlh_b h₂) x hx
    calc Real.exp (-(l * x)) * |Ψ (lh h₁) x - Ψ (lh h₂) x|
        ≤ Real.exp (-(l * x)) * (L * (D * Real.exp (l * x) / l)) := by
          gcongr; exact h1.trans (mul_le_mul_of_nonneg_left hint hL)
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
  rw [e, clampc_of (hinv _ (hlh_c h0) (hlh_b h0) x hx)]

end PaperVerify.Chen
