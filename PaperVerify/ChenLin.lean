import PaperVerify.ChenCoef

/-!
# Linear first-order ODE estimates on `[0,1]` with complex coefficients

* `lin_back`: `e' = A e + g`, `e(1) = 0`, `Re A ≥ -β` ⟹ `|e| ≤ e^β sup|g|`;
* `lin_fwd`: `δ' = B δ`, `Re B ≤ β` ⟹ `|δ(x)| ≤ e^β |δ(0)|`.
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory

namespace PaperVerify.Chen

/-- continuous extension of a function continuous on `[0,1]` -/
noncomputable def ext01 (A : ℝ → ℂ) (x : ℝ) : ℂ := A (projIcc 0 1 zero_le_one x)

lemma ext01_cont {A : ℝ → ℂ} (hA : ContinuousOn A (Icc 0 1)) : Continuous (ext01 A) :=
  hA.comp_continuous continuous_projIcc.subtype_val fun y => (projIcc 0 1 zero_le_one y).2

lemma ext01_eq {A : ℝ → ℂ} {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : ext01 A x = A x := by
  simp [ext01, projIcc_of_mem zero_le_one hx]

/-- the integrating factor `Φ(y) = exp(-∫₀ʸ A)` -/
noncomputable def Phi (A : ℝ → ℂ) (y : ℝ) : ℂ := cexp (-∫ t in (0:ℝ)..y, ext01 A t)

lemma hasDerivAt_Phi {A : ℝ → ℂ} (hA : ContinuousOn A (Icc 0 1)) (y : ℝ) :
    HasDerivAt (Phi A) (-(ext01 A y) * Phi A y) y := by
  have hc := ext01_cont hA
  have h := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 y)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).neg.cexp
  convert h using 1 <;> first | rfl | (simp only [Phi, Pi.neg_apply]; ring)

lemma continuous_Phi {A : ℝ → ℂ} (hA : ContinuousOn A (Icc 0 1)) : Continuous (Phi A) :=
  continuous_iff_continuousAt.2 fun y => (hasDerivAt_Phi hA y).continuousAt

lemma Phi_ne (A : ℝ → ℂ) (y : ℝ) : Phi A y ≠ 0 := Complex.exp_ne_zero _

/-- `|Φ(t)/Φ(x)| = exp(-∫ₓᵗ Re A)` -/
lemma norm_Phi_ratio {A : ℝ → ℂ} (hA : ContinuousOn A (Icc 0 1)) {β : ℝ} {x t : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hxt : x ≤ t)
    (hre : ∀ y ∈ Icc (0:ℝ) 1, -β ≤ (A y).re) : ‖Phi A t / Phi A x‖ ≤ Real.exp (β * (t - x)) := by
  have hc := ext01_cont hA
  rw [Phi, Phi, ← Complex.exp_sub, Complex.norm_exp, Real.exp_le_exp]
  rw [show -(∫ s in (0:ℝ)..t, ext01 A s) - -(∫ s in (0:ℝ)..x, ext01 A s) = -∫ s in x..t, ext01 A s by
    rw [← intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 0 t) (hc.intervalIntegrable 0 x)]
    ring]
  rw [Complex.neg_re, ← Complex.reCLM_apply, ← (Complex.reCLM).intervalIntegral_comp_comm
    (hc.intervalIntegrable x t)]
  simp only [Complex.reCLM_apply]
  have : ∫ s in x..t, -β ≤ ∫ s in x..t, (ext01 A s).re :=
    intervalIntegral.integral_mono_on hxt intervalIntegrable_const
      ((Complex.continuous_re.comp hc).intervalIntegrable _ _) fun s hs => by
        rw [ext01_eq ⟨hx.1.trans hs.1, hs.2.trans ht.2⟩]; exact hre s ⟨hx.1.trans hs.1, hs.2.trans ht.2⟩
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  linarith

/-- **backward linear estimate** -/
theorem lin_back {e A g : ℝ → ℂ} (he : ContinuousOn e (Icc 0 1)) (hA : ContinuousOn A (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt e (A x * e x + g x) x)
    (h1 : e 1 = 0) {β G : ℝ} (hβ : 0 ≤ β) (hre : ∀ x ∈ Icc (0:ℝ) 1, -β ≤ (A x).re)
    (hG : ∀ x ∈ Icc (0:ℝ) 1, ‖g x‖ ≤ G) : ∀ x ∈ Icc (0:ℝ) 1, ‖e x‖ ≤ Real.exp β * G := by
  intro x hx
  have hsub : Icc x 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hx.1 le_rfl
  have hPc := continuous_Phi hA
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le hx.2 ((hPc.continuousOn.mul he).mono hsub)
    (fun t ht => by
      have htI : t ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_lt hx.1 ht.1, ht.2⟩
      have := (hasDerivAt_Phi hA t).mul (hd t htI)
      rw [ext01_eq (Ioo_subset_Icc_self htI)] at this
      exact this.congr_deriv (show _ = Phi A t * g t by ring))
    (((hPc.continuousOn.mul hg).mono hsub).intervalIntegrable_of_Icc hx.2)
  simp only [Pi.mul_apply] at hFTC
  rw [h1, mul_zero, zero_sub] at hFTC
  have hex : e x = -(∫ t in x..1, Phi A t / Phi A x * g t) := by
    rw [show (∫ t in x..1, Phi A t / Phi A x * g t) = (∫ t in x..1, Phi A t * g t) / Phi A x by
      rw [← intervalIntegral.integral_div]; congr 1; funext t; ring, hFTC]
    field_simp [Phi_ne A x]
  rw [hex, norm_neg]
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG x hx)
  refine (intervalIntegral.norm_integral_le_integral_norm hx.2).trans ?_
  refine (intervalIntegral.integral_mono_on (g := fun _ => Real.exp β * G) hx.2 ?_ intervalIntegrable_const
    fun t ht => ?_).trans ?_
  · exact ((((hPc.continuousOn.div continuousOn_const fun _ _ => Phi_ne A x).mul hg).norm).mono hsub
      ).intervalIntegrable_of_Icc hx.2
  · rw [norm_mul]
    have h1 := norm_Phi_ratio hA hx (hsub ht) ht.1 hre
    have h2 : Real.exp (β * (t - x)) ≤ Real.exp β := Real.exp_le_exp.2 (by nlinarith [ht.2, hx.1])
    exact mul_le_mul (h1.trans h2) (hG t (hsub ht)) (norm_nonneg _) (Real.exp_pos _).le
  · rw [intervalIntegral.integral_const, smul_eq_mul]
    have : 0 ≤ Real.exp β * G := mul_nonneg (Real.exp_pos _).le hG0
    nlinarith [hx.1]

/-- **forward homogeneous estimate** -/
theorem lin_fwd {δ B : ℝ → ℂ} (hδ : ContinuousOn δ (Icc 0 1)) (hB : ContinuousOn B (Icc 0 1))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt δ (B x * δ x) x) {β : ℝ} (hβ : 0 ≤ β)
    (hre : ∀ x ∈ Icc (0:ℝ) 1, (B x).re ≤ β) : ∀ x ∈ Icc (0:ℝ) 1, ‖δ x‖ ≤ Real.exp β * ‖δ 0‖ := by
  intro x hx
  have hsub : Icc 0 x ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hx.2
  have hPc := continuous_Phi hB
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le hx.1 ((hPc.continuousOn.mul hδ).mono hsub)
    (fun t ht => by
      have htI : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1, lt_of_lt_of_le ht.2 hx.2⟩
      have := (hasDerivAt_Phi hB t).mul (hd t htI)
      rw [ext01_eq (Ioo_subset_Icc_self htI)] at this
      exact this.congr_deriv (show _ = (0:ℂ) by ring))
    (intervalIntegrable_const (c := (0:ℂ)))
  simp only [intervalIntegral.integral_zero, Pi.mul_apply] at hFTC
  have hP0 : Phi B 0 = 1 := by simp [Phi]
  rw [hP0, one_mul] at hFTC
  have heq : δ x = δ 0 * (Phi B 0 / Phi B x) := by
    rw [hP0]; field_simp [Phi_ne B x]; linear_combination -hFTC
  rw [heq, norm_mul]
  have hratio : ‖Phi B 0 / Phi B x‖ ≤ Real.exp β := by
    rw [Phi, Phi, ← Complex.exp_sub, Complex.norm_exp]
    have hc := ext01_cont hB
    simp only [intervalIntegral.integral_same, neg_zero, zero_sub, neg_neg]
    rw [← Complex.reCLM_apply, ← (Complex.reCLM).intervalIntegral_comp_comm (hc.intervalIntegrable 0 x)]
    simp only [Complex.reCLM_apply]
    have : ∫ s in (0:ℝ)..x, (ext01 B s).re ≤ ∫ s in (0:ℝ)..x, β :=
      intervalIntegral.integral_mono_on hx.1 ((Complex.continuous_re.comp hc).intervalIntegrable _ _)
        intervalIntegrable_const fun s hs => by
          rw [ext01_eq (hsub hs)]; exact hre s (hsub hs)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    exact Real.exp_le_exp.2 (by nlinarith [hx.2])
  calc ‖δ 0‖ * ‖Phi B 0 / Phi B x‖ ≤ ‖δ 0‖ * Real.exp β := mul_le_mul_of_nonneg_left hratio (norm_nonneg _)
    _ = _ := mul_comm _ _

end PaperVerify.Chen
