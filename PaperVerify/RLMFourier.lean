import PaperVerify.RLMTOSq

/-! # paper2, lem:fourier — first identity

If `ψ(τ)² = e^{2ikτ} + ∫_τ^{2T} L(τ,ϑ)e^{2ikϑ}dϑ` for `τ ∈ (0,T]` with `L` bounded measurable, then
for `g ∈ L¹(0,T)`,
`∫_0^T g(τ) ψ(τ)² dτ = ∫_0^{2T} G(ϑ) e^{2ikϑ} dϑ`, `G = g 1_{(0,T]} + 𝒦g`,
`(𝒦g)(ϑ) = ∫_{0<τ≤T, τ<ϑ} g(τ)L(τ,ϑ)dτ`. -/

open MeasureTheory Set

namespace PaperVerify.TransOp

/-- The triangle `0 < τ ≤ T, τ < ϑ ≤ 2T`. -/
def Sfour (T : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1} ∩ ({p | p.1 ≤ T} ∩ ({p | p.1 < p.2} ∩ {p | p.2 ≤ 2 * T}))

noncomputable def ffour (g : ℝ → ℝ) (L : ℝ → ℝ → ℝ) (k : ℝ) (p : ℝ × ℝ) : ℂ :=
  ((g p.1 * L p.1 p.2 : ℝ) : ℂ) * Complex.exp (2 * Complex.I * k * p.2)

/-- `G = g 1_{(0,T]} + 𝒦g`. -/
noncomputable def Gfun (g : ℝ → ℝ) (L : ℝ → ℝ → ℝ) (T θ : ℝ) : ℝ :=
  (Ioc 0 T).indicator g θ + ∫ τ in Ioc 0 T ∩ Iio θ, g τ * L τ θ

lemma measurableSet_Sfour (T : ℝ) : MeasurableSet (Sfour T) :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)))

lemma norm_exp2 (k x : ℝ) : ‖Complex.exp (2 * Complex.I * k * x)‖ = 1 := by
  rw [Complex.norm_exp]; simp

theorem fourier_rep {g : ℝ → ℝ} {L : ℝ → ℝ → ℝ} {ψ2 : ℝ → ℂ} {T Λ k : ℝ} (hT : 0 ≤ T)
    (hgm : Measurable g) (hg : IntegrableOn g (Ioc 0 T)) (hL : Measurable (Function.uncurry L))
    (hΛ : 0 ≤ Λ) (hLb : ∀ τ ∈ Ioc 0 T, ∀ θ, |L τ θ| ≤ Λ)
    (hsq : ∀ τ ∈ Ioc 0 T, ψ2 τ = Complex.exp (2 * Complex.I * k * τ) +
      ∫ θ in Ioc τ (2 * T), (L τ θ : ℂ) * Complex.exp (2 * Complex.I * k * θ)) :
    ∫ τ in Ioc 0 T, (g τ : ℂ) * ψ2 τ =
      ∫ θ in Ioc 0 (2 * T), (Gfun g L T θ : ℂ) * Complex.exp (2 * Complex.I * k * θ) := by
  have hS := measurableSet_Sfour T
  obtain ⟨H, hHdef⟩ : ∃ H : ℝ × ℝ → ℂ, H = (Sfour T).indicator (ffour g L k) := ⟨_, rfl⟩
  have hfm : Measurable (ffour g L k) :=
    (Complex.measurable_ofReal.comp ((hgm.comp measurable_fst).mul hL)).mul (by fun_prop)
  have hgi : Integrable ((Ioc 0 T).indicator g) := (integrable_indicator_iff measurableSet_Ioc).2 hg
  have hHint : Integrable H (volume.prod volume) := by
    have hb : Integrable (fun p : ℝ × ℝ => (Λ * |(Ioc 0 T).indicator g p.1|) *
        (Ioc 0 (2 * T)).indicator (fun _ => (1:ℝ)) p.2) (volume.prod volume) :=
      Integrable.mul_prod (hgi.abs.const_mul Λ)
        ((integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne))
    refine hb.mono' (hHdef ▸ (hfm.indicator hS).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => ?_)
    rw [hHdef]
    by_cases hp : p ∈ Sfour T
    · obtain ⟨h1, h2, h3, h4⟩ := id hp
      rw [indicator_of_mem hp, indicator_of_mem (show p.1 ∈ Ioc 0 T from ⟨h1, h2⟩),
        indicator_of_mem (show p.2 ∈ Ioc 0 (2 * T) from ⟨lt_trans h1 h3, h4⟩), mul_one, ffour,
        norm_mul, norm_exp2, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hLb _ ⟨h1, h2⟩ _) (abs_nonneg _)
    · rw [indicator_of_notMem hp, norm_zero]
      exact mul_nonneg (mul_nonneg hΛ (abs_nonneg _)) (by
        by_cases h : p.2 ∈ Ioc 0 (2 * T) <;> simp [h])
  -- slices
  have hsliceτ : ∀ τ ∈ Ioc 0 T, ∫ θ, H (τ, θ) = (g τ : ℂ) *
      ∫ θ in Ioc τ (2 * T), (L τ θ : ℂ) * Complex.exp (2 * Complex.I * k * θ) := by
    intro τ hτ
    rw [← integral_const_mul, ← integral_indicator measurableSet_Ioc]
    congr 1; funext θ
    rw [hHdef]
    by_cases hθ : θ ∈ Ioc τ (2 * T)
    · rw [indicator_of_mem (show (τ, θ) ∈ Sfour T from ⟨hτ.1, hτ.2, hθ.1, hθ.2⟩),
        indicator_of_mem hθ, ffour]
      push_cast; ring
    · rw [indicator_of_notMem hθ, indicator_of_notMem (fun (h : (τ, θ) ∈ Sfour T) => hθ ⟨h.2.2.1, h.2.2.2⟩)]
  have hsliceτ0 : ∀ τ, τ ∉ Ioc 0 T → ∫ θ, H (τ, θ) = 0 := by
    intro τ hτ
    rw [← integral_zero ℝ ℂ]; congr 1; funext θ
    rw [hHdef, indicator_of_notMem (fun (h : (τ, θ) ∈ Sfour T) => hτ ⟨h.1, h.2.1⟩)]
  have hsliceθ : ∀ θ ∈ Ioc 0 (2 * T), ∫ τ, H (τ, θ) =
      ((∫ τ in Ioc 0 T ∩ Iio θ, g τ * L τ θ : ℝ) : ℂ) * Complex.exp (2 * Complex.I * k * θ) := by
    intro θ hθ
    rw [← integral_complex_ofReal, ← integral_mul_const,
      ← integral_indicator (measurableSet_Ioc.inter measurableSet_Iio)]
    congr 1; funext τ
    rw [hHdef]
    by_cases hτ : τ ∈ Ioc 0 T ∩ Iio θ
    · rw [indicator_of_mem (show (τ, θ) ∈ Sfour T from ⟨hτ.1.1, hτ.1.2, hτ.2, hθ.2⟩),
        indicator_of_mem hτ, ffour]
    · rw [indicator_of_notMem hτ, indicator_of_notMem (fun (h : (τ, θ) ∈ Sfour T) => hτ ⟨⟨h.1, h.2.1⟩, h.2.2.1⟩)]
  have hsliceθ0 : ∀ θ, θ ∉ Ioc 0 (2 * T) → ∫ τ, H (τ, θ) = 0 := by
    intro θ hθ
    rw [← integral_zero ℝ ℂ]; congr 1; funext τ
    rw [hHdef, indicator_of_notMem (fun (h : (τ, θ) ∈ Sfour T) => hθ ⟨lt_trans h.1 h.2.2.1, h.2.2.2⟩)]
  have he : ∀ (f : ℝ → ℝ), Integrable f → Integrable fun x : ℝ =>
      (f x : ℂ) * Complex.exp (2 * Complex.I * k * x) := fun f hf =>
    hf.norm.mono' ((hf.ofReal (𝕜 := ℂ)).aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by fun_prop))) (Filter.Eventually.of_forall fun x => by
        rw [norm_mul, norm_exp2, mul_one, Complex.norm_real])
  -- LHS
  have hL1 : ∫ τ in Ioc 0 T, (g τ : ℂ) * ψ2 τ =
      ∫ τ in Ioc 0 T, ((g τ : ℂ) * Complex.exp (2 * Complex.I * k * τ) + ∫ θ, H (τ, θ)) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
    rw [hsq τ hτ, hsliceτ τ hτ, mul_add]
  have hge : IntegrableOn (fun τ : ℝ => (g τ : ℂ) * Complex.exp (2 * Complex.I * k * τ)) (Ioc 0 T) := by
    have := he _ hgi
    refine (this.integrableOn (s := Ioc 0 T)).congr_fun (fun τ hτ => ?_) measurableSet_Ioc
    simp only [indicator_of_mem hτ]
  rw [hL1, integral_add hge hHint.integral_prod_left.integrableOn,
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc 0 T) hsliceτ0,
    integral_integral_swap (f := fun τ θ => H (τ, θ)) hHint]
  -- RHS
  have hR1 : ∫ θ in Ioc 0 (2 * T), (Gfun g L T θ : ℂ) * Complex.exp (2 * Complex.I * k * θ) =
      ∫ θ in Ioc 0 (2 * T), (((Ioc 0 T).indicator g θ : ℝ) : ℂ) *
        Complex.exp (2 * Complex.I * k * θ) + ∫ τ, H (τ, θ) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
    rw [hsliceθ θ hθ, Gfun]; push_cast; ring
  rw [hR1, integral_add (he _ hgi).integrableOn hHint.integral_prod_right.integrableOn,
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc 0 (2 * T)) hsliceθ0]
  congr 1
  have hind : (fun θ : ℝ => (((Ioc 0 T).indicator g θ : ℝ) : ℂ) * Complex.exp (2 * Complex.I * k * θ))
      = (Ioc 0 T).indicator (fun θ => (g θ : ℂ) * Complex.exp (2 * Complex.I * k * θ)) := by
    funext θ
    by_cases h : θ ∈ Ioc 0 T
    · rw [indicator_of_mem h, indicator_of_mem h]
    · rw [indicator_of_notMem h, indicator_of_notMem h]; simp
  rw [hind, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.2 (Ioc_subset_Ioc_right (by linarith))]

section concrete

variable {V : ℝ → ℝ} {T A : ℝ}

lemma measurable_gK2 (hA0 : 0 ≤ A) (hV : Measurable V) (hA : ∀ t, |V t| ≤ A) :
    Measurable fun p : ℝ × ℝ => gK V T p.1 p.2 := by
  have hF : Measurable fun p : ℝ × ℝ => Bfun V T p.1 ((p.2 - p.1) / 2) / 2 :=
    ((measurable_Bfun (T := T) hA0 hV hA).comp
      (measurable_fst.prodMk (by fun_prop : Measurable fun p : ℝ × ℝ => (p.2 - p.1) / 2))).div_const 2
  have hS : MeasurableSet ({p : ℝ × ℝ | p.1 < p.2} ∩ {p | p.2 ≤ 2 * T - p.1}) :=
    (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd (by fun_prop))
  have := hF.indicator hS
  convert this using 1
  funext p
  unfold gK
  by_cases h : p.2 ∈ Ioc p.1 (2 * T - p.1)
  · rw [indicator_of_mem h, indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.1 < p.2} ∩
      {p | p.2 ≤ 2 * T - p.1} from ⟨h.1, h.2⟩), Kker]
  · rw [indicator_of_notMem h, indicator_of_notMem (fun (h' : p ∈ {p : ℝ × ℝ | p.1 < p.2} ∩
      {p | p.2 ≤ 2 * T - p.1}) => h ⟨h'.1, h'.2⟩)]

/-- `L(τ,ϑ)` of cor:sq as a function of two variables. -/
noncomputable def Lsq (V : ℝ → ℝ) (T τ θ : ℝ) : ℝ := Lfun (gK V T τ) τ θ

lemma measurable_Lsq (hA0 : 0 ≤ A) (hV : Measurable V) (hA : ∀ t, |V t| ≤ A) :
    Measurable (Function.uncurry (Lsq V T)) := by
  have hG := measurable_gK2 (T := T) hA0 hV hA
  have h1 : Measurable fun p : ℝ × ℝ => gK V T p.1 (2 * p.2 - p.1) :=
    hG.comp (measurable_fst.prodMk (by fun_prop : Measurable fun p : ℝ × ℝ => 2 * p.2 - p.1))
  have h2 : Measurable fun q : (ℝ × ℝ) × ℝ => gK V T q.1.1 q.2 * gK V T q.1.1 (2 * q.1.2 - q.2) :=
    (hG.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hG.comp ((measurable_fst.comp measurable_fst).prodMk
        (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ => 2 * q.1.2 - q.2)))
  have h3 : Measurable fun p : ℝ × ℝ => ∫ σ, gK V T p.1 σ * gK V T p.1 (2 * p.2 - σ) :=
    (h2.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  exact ((h1.const_mul 4).add (h3.const_mul 2))

/-- **lem:fourier** (first identity), concrete form: with `ψ = e^{ikτ} m̃` and `L` from cor:sq,
`∫_0^T g ψ² = ∫_0^{2T} G e^{2ikϑ}`, `G = (I + 𝒦)g`. -/
theorem lem_fourier (hA0 : 0 ≤ A) (hV : Measurable V) (hA : ∀ t, |V t| ≤ A) (hT : 0 ≤ T)
    {g : ℝ → ℝ} (hgm : Measurable g) (hg : IntegrableOn g (Ioc 0 T)) (k : ℝ) :
    ∫ τ in Ioc 0 T, (g τ : ℂ) * (Complex.exp (Complex.I * k * τ) * mt V T k τ) ^ 2 =
      ∫ θ in Ioc 0 (2 * T), (Gfun g (Lsq V T) T θ : ℂ) * Complex.exp (2 * Complex.I * k * θ) := by
  have hΘ : 0 ≤ A * T * Real.exp (A * T ^ 2) / 2 := by positivity
  refine fourier_rep hT hgm hg (measurable_Lsq hA0 hV hA) (by positivity)
    (fun τ hτ θ => abs_L_le hA0 hV hA hτ.1.le hτ.2 θ) (fun τ hτ => ?_)
  exact cor_sq hA0 hV hA k hτ.1.le hτ.2

end concrete

end PaperVerify.TransOp
