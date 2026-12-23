import PaperVerify.RLMTOKform
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # paper2, cor:sq — squaring the transformation-operator representation

For an integrable kernel `g` (in the application `g = K(τ,·)·1_{[τ,2T-τ]}`),
`(e^{ikτ} + ∫ g(σ)e^{ikσ}dσ)² = e^{2ikτ} + ∫ L(ϑ) e^{2ikϑ} dϑ` with
`L(ϑ) = 4 g(2ϑ-τ) + 2 ∫ g(σ) g(2ϑ-σ) dσ`. -/

open MeasureTheory Set

namespace PaperVerify.TransOp

/-- Cross term: translation. -/
lemma sq_cross (g : ℝ → ℝ) (k τ : ℝ) :
    Complex.exp (Complex.I * k * τ) * ∫ σ, (g σ : ℂ) * Complex.exp (Complex.I * k * σ) =
      ∫ x, (g (x - τ) : ℂ) * Complex.exp (Complex.I * k * x) := by
  rw [← integral_const_mul,
    ← integral_sub_right_eq_self (fun y : ℝ => Complex.exp (Complex.I * k * τ) *
      ((g y : ℂ) * Complex.exp (Complex.I * k * y))) τ]
  congr 1; funext x
  have e : Complex.I * (k : ℂ) * (x : ℂ) = Complex.I * k * τ + Complex.I * k * ((x - τ : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, Complex.exp_add]; ring

lemma int_mul_exp {f : ℝ → ℝ} (hf : Integrable f) (k : ℝ) :
    Integrable fun x : ℝ => (f x : ℂ) * Complex.exp (Complex.I * k * x) := by
  refine hf.norm.mono' ((hf.ofReal (𝕜 := ℂ)).aestronglyMeasurable.mul
    (Continuous.aestronglyMeasurable (by fun_prop))) (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_real]
  have : ‖Complex.exp (Complex.I * k * x)‖ = 1 := by rw [Complex.norm_exp]; simp
  rw [this, mul_one]

/-- Quadratic term: convolution. -/
lemma sq_quad {g : ℝ → ℝ} (hgm : Measurable g) (hg : Integrable g) (k : ℝ) :
    (∫ σ, (g σ : ℂ) * Complex.exp (Complex.I * k * σ)) ^ 2 =
      ∫ x, ((∫ σ, g σ * g (x - σ) : ℝ) : ℂ) * Complex.exp (Complex.I * k * x) := by
  obtain ⟨F, hF⟩ : ∃ F : ℂ, F = ∫ σ, (g σ : ℂ) * Complex.exp (Complex.I * k * σ) := ⟨_, rfl⟩
  rw [← hF, sq]
  have h1 : F * F = ∫ σ, ∫ x, (g σ : ℂ) * (g (x - σ) : ℂ) * Complex.exp (Complex.I * k * x) := by
    conv_lhs => rw [hF]
    rw [← integral_mul_const]
    congr 1; funext σ
    rw [← integral_const_mul,
      ← integral_sub_right_eq_self (fun y : ℝ => (g σ : ℂ) * Complex.exp (Complex.I * k * σ) *
        ((g y : ℂ) * Complex.exp (Complex.I * k * y))) σ]
    congr 1; funext x
    have e : Complex.I * (k : ℂ) * (x : ℂ) =
        Complex.I * k * σ + Complex.I * k * ((x - σ : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.exp_add]; ring
  rw [h1]
  have hconv : Integrable (fun p : ℝ × ℝ => g p.2 * g (p.1 - p.2)) (volume.prod volume) :=
    hg.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hg
  have hint : Integrable (Function.uncurry fun (σ x : ℝ) =>
      (g σ : ℂ) * (g (x - σ) : ℂ) * Complex.exp (Complex.I * k * x)) (volume.prod volume) := by
    have hs := hconv.swap
    refine hs.norm.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · apply Measurable.aestronglyMeasurable
      apply Measurable.mul
      · exact (Complex.measurable_ofReal.comp (hgm.comp measurable_fst)).mul
          (Complex.measurable_ofReal.comp (hgm.comp (measurable_snd.sub measurable_fst)))
      · fun_prop
    · simp only [Function.uncurry, Prod.fst_swap, Prod.snd_swap, Function.comp, Prod.swap]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_mul]
      have : ‖Complex.exp (Complex.I * k * p.2)‖ = 1 := by
        rw [Complex.norm_exp]; simp
      rw [this, mul_one]
  rw [integral_integral_swap hint]
  congr 1; funext x
  rw [integral_mul_const]
  congr 1
  rw [← integral_complex_ofReal]
  congr 1; funext σ; push_cast; ring

/-- **cor:sq** (abstract form). -/
theorem sq_rep {g : ℝ → ℝ} (hgm : Measurable g) (hg : Integrable g) (k τ : ℝ) :
    (Complex.exp (Complex.I * k * τ) + ∫ σ, (g σ : ℂ) * Complex.exp (Complex.I * k * σ)) ^ 2 =
      Complex.exp (2 * Complex.I * k * τ) + ∫ θ, ((4 * g (2 * θ - τ) +
        2 * ∫ σ, g σ * g (2 * θ - σ) : ℝ) : ℂ) * Complex.exp (2 * Complex.I * k * θ) := by
  obtain ⟨F, hF⟩ : ∃ F : ℂ, F = ∫ σ, (g σ : ℂ) * Complex.exp (Complex.I * k * σ) := ⟨_, rfl⟩
  have hc := sq_cross g k τ
  have hq := sq_quad hgm hg k
  rw [← hF] at hc hq ⊢
  have hsplit : (Complex.exp (Complex.I * k * τ) + F) ^ 2 = Complex.exp (2 * Complex.I * k * τ) +
      (2 * (Complex.exp (Complex.I * k * τ) * F) + F ^ 2) := by
    rw [show 2 * Complex.I * k * τ = Complex.I * k * τ + Complex.I * k * τ by ring, Complex.exp_add]
    ring
  rw [hsplit, hc, hq]
  refine congrArg (Complex.exp (2 * Complex.I * k * τ) + ·) ?_
  have hconv : Integrable (fun p : ℝ × ℝ => g p.2 * g (p.1 - p.2)) (volume.prod volume) :=
    hg.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hg
  have hconvx : Integrable (fun x => ∫ σ, g σ * g (x - σ)) := hconv.integral_prod_left
  have hR : ∫ θ : ℝ, ((4 * g (2 * θ - τ) + 2 * ∫ σ, g σ * g (2 * θ - σ) : ℝ) : ℂ) *
      Complex.exp (2 * Complex.I * k * θ) = (1 / 2 : ℝ) • ∫ x : ℝ,
      ((4 * g (x - τ) + 2 * ∫ σ, g σ * g (x - σ) : ℝ) : ℂ) * Complex.exp (Complex.I * k * x) := by
    rw [← (by norm_num : |(2:ℝ)⁻¹| = 1 / 2), ← Measure.integral_comp_mul_left]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    have e : (2 : ℂ) * Complex.I * k * θ = Complex.I * k * ((2 * θ : ℝ) : ℂ) := by push_cast; ring
    simp only
    rw [e]
  have hsp : (fun x : ℝ => ((4 * g (x - τ) + 2 * ∫ σ, g σ * g (x - σ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * k * x)) = fun x => ((4 * g (x - τ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * k * x) + ((2 * ∫ σ, g σ * g (x - σ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * k * x) := by
    funext x; push_cast; ring
  rw [hR, hsp, integral_add (int_mul_exp ((hg.comp_sub_right τ).const_mul 4) k)
    (int_mul_exp (hconvx.const_mul 2) k)]
  have e1 : ∫ x : ℝ, ((4 * g (x - τ) : ℝ) : ℂ) * Complex.exp (Complex.I * k * x) =
      4 * ∫ x : ℝ, (g (x - τ) : ℂ) * Complex.exp (Complex.I * k * x) := by
    rw [← integral_const_mul]; congr 1; funext x; push_cast; ring
  have e2 : ∫ x : ℝ, ((2 * ∫ σ, g σ * g (x - σ) : ℝ) : ℂ) * Complex.exp (Complex.I * k * x) =
      2 * ∫ x : ℝ, ((∫ σ, g σ * g (x - σ) : ℝ) : ℂ) * Complex.exp (Complex.I * k * x) := by
    rw [← integral_const_mul]; congr 1; funext x; push_cast; ring
  rw [e1, e2, Complex.real_smul]; push_cast; ring

/-- The function `L(τ,ϑ)` of cor:sq built from a kernel `g`. -/
noncomputable def Lfun (g : ℝ → ℝ) (τ θ : ℝ) : ℝ := 4 * g (2 * θ - τ) + 2 * ∫ σ, g σ * g (2 * θ - σ)

lemma Lfun_zero {g : ℝ → ℝ} {τ b : ℝ} (hτb : τ ≤ b) (hsupp : ∀ σ, σ ∉ Ioc τ b → g σ = 0)
    {θ : ℝ} (h : θ ≤ τ ∨ b < θ) : Lfun g τ θ = 0 := by
  have h1 : g (2 * θ - τ) = 0 := hsupp _ fun hm => by
    rcases h with h | h
    · linarith [hm.1]
    · linarith [hm.2]
  have h2 : ∀ σ, g σ * g (2 * θ - σ) = 0 := fun σ => by
    by_cases hσ : σ ∈ Ioc τ b
    · rw [hsupp (2 * θ - σ) fun hm => by
        rcases h with h | h
        · linarith [hm.1, hσ.2, hσ.1]
        · linarith [hm.2, hσ.2]]
      ring
    · rw [hsupp σ hσ]; ring
  simp only [Lfun, h1, h2, integral_zero]; ring

lemma abs_Lfun_le {g : ℝ → ℝ} {τ b Θ : ℝ} (hτb : τ ≤ b) (hsupp : ∀ σ, σ ∉ Ioc τ b → g σ = 0)
    (hb : ∀ σ, |g σ| ≤ Θ) (θ : ℝ) : |Lfun g τ θ| ≤ 4 * Θ + 2 * (Θ ^ 2 * (b - τ)) := by
  have hΘ : 0 ≤ Θ := (abs_nonneg _).trans (hb 0)
  have hint : ‖∫ σ, g σ * g (2 * θ - σ)‖ ≤ ∫ σ, (Ioc τ b).indicator (fun _ => Θ ^ 2) σ := by
    refine norm_integral_le_of_norm_le ?_ (Filter.Eventually.of_forall fun σ => ?_)
    · exact (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)
    · by_cases hσ : σ ∈ Ioc τ b
      · rw [indicator_of_mem hσ, Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul (hb _) (hb _) (abs_nonneg _) hΘ
      · rw [indicator_of_notMem hσ, hsupp σ hσ]; simp
  rw [integral_indicator measurableSet_Ioc, setIntegral_const, Real.volume_real_Ioc,
    max_eq_left (by linarith), smul_eq_mul, Real.norm_eq_abs] at hint
  unfold Lfun
  calc |4 * g (2 * θ - τ) + 2 * ∫ σ, g σ * g (2 * θ - σ)|
      ≤ |4 * g (2 * θ - τ)| + |2 * ∫ σ, g σ * g (2 * θ - σ)| := abs_add_le _ _
    _ ≤ 4 * Θ + 2 * (Θ ^ 2 * (b - τ)) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4), abs_of_pos (by norm_num : (0:ℝ) < 2)]
      gcongr
      · exact hb _
      · linarith

section concrete

variable {V : ℝ → ℝ} {T A : ℝ}

/-- `K(τ,·)` cut off to its support `(τ, 2T-τ]`. -/
noncomputable def gK (V : ℝ → ℝ) (T τ : ℝ) : ℝ → ℝ := (Ioc τ (2 * T - τ)).indicator (Kker V T τ)

lemma measurable_Kker (hA0 : 0 ≤ A) (hV : Measurable V) (hA : ∀ t, |V t| ≤ A) (τ : ℝ) :
    Measurable (Kker V T τ) :=
  ((measurable_Bfun (T := T) hA0 hV hA).comp
    (measurable_const.prodMk (by fun_prop : Measurable fun σ : ℝ => (σ - τ) / 2))).div_const 2

lemma abs_Kker_le (hA0 : 0 ≤ A) (hV : Measurable V) (hA : ∀ t, |V t| ≤ A) {τ σ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ T) (hσ : τ < σ) :
    |Kker V T τ σ| ≤ A * T * Real.exp (A * T ^ 2) / 2 := by
  unfold Kker
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  gcongr
  exact abs_Bfun_le hA0 hV hA (by linarith) (by linarith) (by linarith)

lemma abs_gK_le (hA0 : 0 ≤ A) (hV : Measurable V) (hA : ∀ t, |V t| ≤ A) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ T) (σ : ℝ) :
    |gK V T τ σ| ≤ A * T * Real.exp (A * T ^ 2) / 2 := by
  unfold gK
  by_cases h : σ ∈ Ioc τ (2 * T - τ)
  · rw [indicator_of_mem h]; exact abs_Kker_le hA0 hV hA hτ0 hτ h.1
  · rw [indicator_of_notMem h, abs_zero]
    have : 0 ≤ T := by linarith
    positivity

lemma integrable_gK (hA0 : 0 ≤ A) (hV : Measurable V) (hA : ∀ t, |V t| ≤ A) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ T) : Integrable (gK V T τ) :=
  (integrable_indicator_iff measurableSet_Ioc).2
    (Measure.integrableOn_of_bounded (M := A * T * Real.exp (A * T ^ 2) / 2)
      measure_Ioc_lt_top.ne (measurable_Kker hA0 hV hA τ).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun σ hσ => by
        rw [Real.norm_eq_abs]; exact abs_Kker_le hA0 hV hA hτ0 hτ hσ.1))

/-- **cor:sq**: `ψ(τ,k)² = e^{2ikτ} + ∫_τ^{2T} L(τ,ϑ) e^{2ikϑ} dϑ` with `|L| ≤ Λ := 4Θ + 4TΘ²`,
`Θ = A T e^{AT²}/2` a bound for the kernel `K` (here `ψ = e^{ikτ} m̃`). -/
theorem cor_sq (hA0 : 0 ≤ A) (hV : Measurable V) (hA : ∀ t, |V t| ≤ A) (k : ℝ) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ T) :
    (Complex.exp (Complex.I * k * τ) * mt V T k τ) ^ 2 = Complex.exp (2 * Complex.I * k * τ) +
      ∫ θ in Ioc τ (2 * T), (Lfun (gK V T τ) τ θ : ℂ) * Complex.exp (2 * Complex.I * k * θ) := by
  have hI : ∫ σ in Ioc τ (2 * T - τ), (Kker V T τ σ : ℂ) * Complex.exp (Complex.I * k * σ) =
      ∫ σ, (gK V T τ σ : ℂ) * Complex.exp (Complex.I * k * σ) := by
    rw [← integral_indicator measurableSet_Ioc]
    congr 1; funext σ
    by_cases h : σ ∈ Ioc τ (2 * T - τ) <;> simp [gK, h]
  have hs := sq_rep (g := gK V T τ) ((measurable_Kker hA0 hV hA τ).indicator measurableSet_Ioc)
    (integrable_gK hA0 hV hA hτ0 hτ) k τ
  rw [psi_K k hτ, hI, hs]
  refine congrArg (Complex.exp (2 * Complex.I * k * τ) + ·) ?_
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rfl
  · intro θ hθ
    have hsupp : ∀ σ, σ ∉ Ioc τ (2 * T - τ) → gK V T τ σ = 0 := fun σ h => by
      simp [gK, indicator_of_notMem h]
    have h0 := Lfun_zero (g := gK V T τ) (by linarith) hsupp (θ := θ) (by
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hθ
      rcases hθ with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith))
    rw [h0]; simp

theorem abs_L_le (hA0 : 0 ≤ A) (hV : Measurable V) (hA : ∀ t, |V t| ≤ A) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ T) (θ : ℝ) :
    |Lfun (gK V T τ) τ θ| ≤ 4 * (A * T * Real.exp (A * T ^ 2) / 2) +
      4 * T * (A * T * Real.exp (A * T ^ 2) / 2) ^ 2 := by
  have hsupp : ∀ σ, σ ∉ Ioc τ (2 * T - τ) → gK V T τ σ = 0 := fun σ h => by
    simp [gK, indicator_of_notMem h]
  refine (abs_Lfun_le (by linarith) hsupp (abs_gK_le hA0 hV hA hτ0 hτ) θ).trans ?_
  have : 0 ≤ (A * T * Real.exp (A * T ^ 2) / 2) ^ 2 := sq_nonneg _
  nlinarith

end concrete

end PaperVerify.TransOp
