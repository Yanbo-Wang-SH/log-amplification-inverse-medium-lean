import PaperVerify.ChenObs5
import Mathlib.Analysis.ODE.Gronwall

/-!
# Proposition 2.4: an integral Gronwall lemma on `[0,X]`
-/

open Set Filter Topology intervalIntegral MeasureTheory

namespace PaperVerify.Chen

/-- If `f(0)=0` and `|f'(x)| ≤ A ∫₀ˣ|f| + B` on `[0,X]`, then `|f| ≤ B e^{A}` on `[0,X]`. -/
theorem gronwall_int {f f' : ℝ → ℝ} {X A B : ℝ} (hX : X ≤ 1) (hA : 0 < A) (hB : 0 ≤ B)
    (hfc : ContinuousOn f (Icc 0 1)) (hfd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f (f' x) x)
    (hf'c : Continuous f') (hf0 : f 0 = 0)
    (hb : ∀ x ∈ Icc 0 X, |f' x| ≤ A * (∫ t in (0:ℝ)..x, |f t|) + B) :
    ∀ x ∈ Icc 0 X, |f x| ≤ B * Real.exp A := by
  set g : ℝ → ℝ := fun x => |f (projIcc 0 1 zero_le_one x)| with hg
  have hgc : Continuous g := continuous_abs.comp
    (hfc.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun x => (projIcc 0 1 zero_le_one x).2)
  have hg0 : ∀ x, 0 ≤ g x := fun x => abs_nonneg _
  have hgeq : ∀ x ∈ Icc (0:ℝ) 1, g x = |f x| := fun x hx => by
    simp only [hg, projIcc_of_mem zero_le_one hx]
  set u : ℝ → ℝ := fun x => ∫ t in (0:ℝ)..x, g t with hu
  have hueq : ∀ x ∈ Icc (0:ℝ) 1, u x = ∫ t in (0:ℝ)..x, |f t| := fun x hx => by
    refine integral_congr fun t ht => ?_
    rw [uIcc_of_le hx.1] at ht
    exact hgeq t ⟨ht.1, ht.2.trans hx.2⟩
  have hmono : ∀ s x, s ≤ x → u s ≤ u x := fun s x hsx => by
    have h := integral_interval_sub_left (hgc.intervalIntegrable (μ := volume) 0 x)
      (hgc.intervalIntegrable 0 s)
    have : 0 ≤ ∫ t in s..x, g t := integral_nonneg hsx fun t _ => hg0 t
    simp only [hu]; linarith
  -- step 1: `|f x| ≤ B + A u x`
  have step1 : ∀ x ∈ Icc 0 X, |f x| ≤ B + A * u x := by
    intro x hx
    have hx1 : x ∈ Icc (0:ℝ) 1 := ⟨hx.1, hx.2.trans hX⟩
    have hFTC := integral_eq_sub_of_hasDerivAt_of_le hx.1 (hfc.mono (Icc_subset_Icc le_rfl hx1.2))
      (fun t ht => hfd t ⟨ht.1, ht.2.trans_le hx1.2⟩) (hf'c.intervalIntegrable 0 x)
    rw [hf0, sub_zero] at hFTC
    rw [← hFTC]
    have hC : ∀ t ∈ Set.uIoc (0:ℝ) x, ‖f' t‖ ≤ B + A * u x := by
      intro t ht
      rw [uIoc_of_le hx.1] at ht
      have htX : t ∈ Icc 0 X := ⟨ht.1.le, ht.2.trans hx.2⟩
      have ht1 : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.trans hx1.2⟩
      rw [Real.norm_eq_abs]
      calc |f' t| ≤ A * (∫ s in (0:ℝ)..t, |f s|) + B := hb t htX
        _ = A * u t + B := by rw [hueq t ht1]
        _ ≤ B + A * u x := by nlinarith [hmono t x ht.2]
    have := norm_integral_le_of_norm_le_const hC
    rw [Real.norm_eq_abs] at this
    have hu0 : 0 ≤ u x := by simpa [hu] using hmono 0 x hx.1
    have hBA : 0 ≤ B + A * u x := by positivity
    calc _ ≤ (B + A * u x) * |x - 0| := this
      _ ≤ (B + A * u x) * 1 := by
          apply mul_le_mul_of_nonneg_left _ hBA
          rw [sub_zero, abs_of_nonneg hx.1]; exact hx1.2
      _ = B + A * u x := mul_one _
  -- step 2: Gronwall for `u`
  have hud : ∀ x, HasDerivAt u (g x) x := fun x =>
    (hgc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le (f := u) (f' := g) (δ := 0) (K := A)
    (ε := B) (a := 0) (b := X)
    (fun x _ => (hud x).continuousAt.continuousWithinAt)
    (fun x _ => (hud x).hasDerivWithinAt) (by simp [hu])
    (fun x hx => by
      have hx' : x ∈ Icc 0 X := Ico_subset_Icc_self hx
      have hx1 : x ∈ Icc (0:ℝ) 1 := ⟨hx'.1, hx'.2.trans hX⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x), hgeq x hx1, Real.norm_eq_abs]
      have := step1 x hx'
      have : u x ≤ |u x| := le_abs_self _
      nlinarith)
  intro x hx
  have h1 := step1 x hx
  have h2 := hG x hx
  simp only [gronwallBound_of_K_ne_0 hA.ne', zero_mul, zero_add, sub_zero, Real.norm_eq_abs] at h2
  have h3 : A * u x ≤ B * (Real.exp (A * x) - 1) := by
    have := mul_le_mul_of_nonneg_left ((le_abs_self (u x)).trans h2) hA.le
    refine this.trans (le_of_eq ?_)
    field_simp
  have h4 : Real.exp (A * x) ≤ Real.exp A := Real.exp_le_exp.2 (by nlinarith [hx.2, hX])
  nlinarith
