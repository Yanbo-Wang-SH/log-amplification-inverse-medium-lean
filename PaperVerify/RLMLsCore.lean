import PaperVerify.ConcLambda
import PaperVerify.RLMFourier
import PaperVerify.RLMVolterraL2

/-! # paper2, thm:ls — the core estimate in the travel-time variable

For `g` continuous, supported in `[0,T₁]`, a bounded measurable kernel `L` (`|L| ≤ Λ`) and
`ψ²` with the representation (eq:sq), the data `D(k) = ∫₀^{T₁} g ψ(·,k)²` satisfy
`(1-λ₀) π ‖g‖² ≤ e^{4ΛT₁} ∫_{|k|≥1} |D(k)|²`, with `λ₀ = λ₀(2T₁) < 1` depending only on `T₁`.
This assembles lem:fourier (`fourier_rep`), lem:conc (`lambda0_lt_one`, `conc_plancherel`)
and the Volterra inverse bound (`volterra_inverse_bound_L2`) as in the proof of thm:ls. -/

open MeasureTheory Set Filter FourierTransform
open scoped Real

namespace PaperVerify.RLM

open PaperVerify.TransOp (Gfun fourier_rep)

/-- `∫|Ĝ|²` is finite -/
lemma integrable_normF_sq {T : ℝ} (hT : 0 ≤ T) {G : ℝ → ℂ}
    (hG : IntervalIntegrable G volume 0 T) (hG2 : MemLp ((Ioc 0 T).indicator G) 2) :
    Integrable fun k : ℝ => ‖ConcUnique.F T G k‖ ^ 2 := by
  have hint : Integrable ((Ioc 0 T).indicator G) := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 hG
  have hF : MemLp (𝓕 ((Ioc 0 T).indicator G)) 2 :=
    (Lp.memLp _).ae_eq (Plancherel.fourier_toLp_ae_eq hint hG2)
  have h2 : Integrable fun ξ => ‖𝓕 ((Ioc 0 T).indicator G) ξ‖ ^ 2 :=
    hF.integrable_norm_pow two_ne_zero
  have h3 := h2.comp_mul_left' (show (-π⁻¹ : ℝ) ≠ 0 by simp [Real.pi_ne_zero])
  refine h3.congr (Eventually.of_forall fun k => ?_)
  simp only
  rw [ConcUnique.fourier_indicator_eq hT]
  congr 3
  push_cast
  field_simp

/-- **thm:ls, core estimate** (travel-time variable). -/
theorem ls_core {T1 Λ : ℝ} (hT1 : 0 < T1) (hΛ : 0 < Λ) :
    ∃ l0 : ℝ, 0 ≤ l0 ∧ l0 < 1 ∧ ∀ (g : ℝ → ℝ) (L : ℝ → ℝ → ℝ) (ψ2 : ℝ → ℝ → ℂ),
      Continuous g → (∀ τ, τ ∉ Ioo 0 T1 → g τ = 0) → Measurable (Function.uncurry L) →
      (∀ τ θ, |L τ θ| ≤ Λ) →
      (∀ k, ∀ τ ∈ Ioc 0 T1, ψ2 k τ = Complex.exp (2 * Complex.I * k * τ) +
        ∫ θ in Ioc τ (2 * T1), (L τ θ : ℂ) * Complex.exp (2 * Complex.I * k * θ)) →
      Integrable (fun k : ℝ => ‖∫ τ in Ioc 0 T1, (g τ : ℂ) * ψ2 k τ‖ ^ 2) ∧
      (1 - l0) * π * ∫ τ in (0:ℝ)..T1, g τ ^ 2 ≤
        Real.exp (4 * Λ * T1) * ∫ k in (Ioo (-1:ℝ) 1)ᶜ, ‖∫ τ in Ioc 0 T1, (g τ : ℂ) * ψ2 k τ‖ ^ 2 := by
  have h2T : 0 < 2 * T1 := by positivity
  obtain ⟨l0, hl0, hl1, hl⟩ := ConcLambda.lambda0_lt_one h2T
  refine ⟨l0, hl0, hl1, fun g L ψ2 hgc hgz hLm hLb hsq => ?_⟩
  -- bounds
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T1)).exists_bound_of_continuousOn hgc.continuousOn
  set M := max C 0
  have hM : ∀ x, |g x| ≤ M := by
    intro x
    by_cases hx : x ∈ Icc 0 T1
    · exact (Real.norm_eq_abs _ ▸ hC x hx).trans (le_max_left _ _)
    · rw [hgz x (fun h => hx (Ioo_subset_Icc_self h)), abs_zero]; exact le_max_right _ _
  have hM0 : 0 ≤ M := le_max_right _ _
  have hgm : Measurable g := hgc.measurable
  have hLθ : ∀ θ, Measurable fun τ => L τ θ := fun θ =>
    hLm.comp (measurable_id.prodMk measurable_const)
  set Gr : ℝ → ℝ := fun θ => Gfun g L T1 θ
  set GC : ℝ → ℂ := fun θ => (Gr θ : ℂ)
  -- measurability and boundedness of `G`
  have hGm : Measurable Gr := by
    have h1 : Measurable fun p : ℝ × ℝ =>
        ({q : ℝ × ℝ | q.2 ∈ Ioc 0 T1 ∧ q.2 < q.1}).indicator (fun q => g q.2 * L q.2 q.1) p := by
      refine Measurable.indicator ((hgm.comp measurable_snd).mul
        (hLm.comp (measurable_snd.prodMk measurable_fst))) ?_
      exact ((measurableSet_Ioc.preimage measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst))
    have h2 : Measurable fun θ => ∫ τ, ({q : ℝ × ℝ | q.2 ∈ Ioc 0 T1 ∧ q.2 < q.1}).indicator
        (fun q => g q.2 * L q.2 q.1) (θ, τ) :=
      (h1.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    have e : Gr = fun θ => (Ioc 0 T1).indicator g θ + ∫ τ, ({q : ℝ × ℝ | q.2 ∈ Ioc 0 T1 ∧ q.2 < q.1}).indicator
        (fun q => g q.2 * L q.2 q.1) (θ, τ) := by
      funext θ
      simp only [Gr, Gfun]
      congr 1
      rw [← integral_indicator (measurableSet_Ioc.inter measurableSet_Iio)]
      rfl
    rw [e]; exact (hgm.indicator measurableSet_Ioc).add h2
  have hgi : ∀ a b : ℝ, IntegrableOn g (Ioc a b) := fun a b =>
    hgc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  -- `G` is bounded
  set B := M + M * Λ * T1
  have hGb : ∀ θ, ‖GC θ‖ ≤ B := by
    intro θ
    simp only [GC, Complex.norm_real, Real.norm_eq_abs, Gr, Gfun]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · by_cases h : θ ∈ Ioc 0 T1
      · rw [indicator_of_mem h]; exact hM θ
      · rw [indicator_of_notMem h, abs_zero]; exact hM0
    · have hs : (Ioc 0 T1 ∩ Iio θ) ⊆ Ioc 0 T1 := inter_subset_left
      calc |∫ τ in Ioc 0 T1 ∩ Iio θ, g τ * L τ θ|
          ≤ ∫ τ in Ioc 0 T1 ∩ Iio θ, |g τ * L τ θ| := by
            rw [← Real.norm_eq_abs]
            exact (norm_integral_le_integral_norm _).trans_eq (by simp only [Real.norm_eq_abs])
        _ ≤ ∫ τ in Ioc 0 T1, M * Λ := by
            refine (setIntegral_mono_set ?_ (Eventually.of_forall fun _ => abs_nonneg _)
              (Eventually.of_forall hs)).trans ?_
            · exact (Measure.integrableOn_of_bounded (M := M * Λ) measure_Ioc_lt_top.ne
                ((continuous_abs.measurable.comp (hgm.mul (hLθ θ))).aestronglyMeasurable)
                (Eventually.of_forall fun τ => by
                  rw [Real.norm_eq_abs, abs_abs, abs_mul]
                  exact mul_le_mul (hM τ) (hLb τ θ) (abs_nonneg _) hM0))
            · refine setIntegral_mono_on ?_ (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
                fun τ _ => ?_
              · exact (Measure.integrableOn_of_bounded (M := M * Λ) measure_Ioc_lt_top.ne
                  ((continuous_abs.measurable.comp (hgm.mul (hLθ θ))).aestronglyMeasurable)
                  (Eventually.of_forall fun τ => by
                    rw [Real.norm_eq_abs, abs_abs, abs_mul]
                    exact mul_le_mul (hM τ) (hLb τ θ) (abs_nonneg _) hM0))
              · rw [abs_mul]; exact mul_le_mul (hM τ) (hLb τ θ) (abs_nonneg _) hM0
        _ = M * Λ * T1 := by
            rw [setIntegral_const, Real.volume_real_Ioc_of_le hT1.le, smul_eq_mul, sub_zero, mul_comm]
  have hGCm : Measurable GC := Complex.measurable_ofReal.comp hGm
  have hGon : ∀ a b : ℝ, IntegrableOn GC (Ioc a b) := fun a b =>
    Measure.integrableOn_of_bounded (M := B) measure_Ioc_lt_top.ne hGCm.aestronglyMeasurable
      (Eventually.of_forall hGb)
  have hGi : IntervalIntegrable GC volume 0 (2 * T1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h2T.le).2 (hGon _ _)
  have hGmem' : MemLp GC 2 (volume.restrict (Ioc 0 (2 * T1))) :=
    MemLp.of_bound hGCm.aestronglyMeasurable B (Eventually.of_forall hGb)
  have hGmem : MemLp ((Ioc 0 (2 * T1)).indicator GC) 2 :=
    (memLp_indicator_iff_restrict (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) (2 * T1))).nullMeasurableSet).2 hGmem'
  -- lem:fourier
  have hFD : ∀ k : ℝ, ∫ τ in Ioc 0 T1, (g τ : ℂ) * ψ2 k τ = ConcUnique.F (2 * T1) GC k := by
    intro k
    rw [fourier_rep hT1.le hgm (hgi 0 T1) hLm hΛ.le (fun τ _ θ => hLb τ θ) (hsq k),
      ConcUnique.F, intervalIntegral.integral_of_le h2T.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
    simp only [GC, Gr]; ring
  -- lem:conc
  have hPl := ConcUnique.conc_plancherel h2T.le hGi hGmem
  have hint := integrable_normF_sq h2T.le hGi hGmem
  have hsplit := integral_add_compl (measurableSet_Ioo (a := (-1:ℝ)) (b := 1)) hint
  have hlam := hl GC hGmem'
  set X := ∫ θ in Ioc 0 (2 * T1), ‖GC θ‖ ^ 2
  have hcompl : (1 - l0) * (π * X) ≤ ∫ k in (Ioo (-1:ℝ) 1)ᶜ, ‖ConcUnique.F (2 * T1) GC k‖ ^ 2 := by
    rw [hPl] at hlam hsplit; nlinarith
  -- the Volterra equation `G = (I + 𝒦) g` on `[0, 2T₁]`
  have heqR : ∀ θ ∈ Icc (0:ℝ) (2 * T1), Gr θ = g θ + ∫ τ in (0:ℝ)..θ, g τ * L τ θ := by
    intro θ hθ
    simp only [Gr, Gfun]
    congr 1
    · by_cases h : θ ∈ Ioc 0 T1
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h, hgz θ (fun h' => h (Ioo_subset_Ioc_self h'))]
    · rw [intervalIntegral.integral_of_le hθ.1, integral_Ioc_eq_integral_Ioo]
      symm
      refine setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioo
        (fun τ hτ => ⟨hτ.1.1, hτ.2⟩) fun τ hτ => ?_
      have : τ ∉ Ioo 0 T1 := by
        intro h'
        exact hτ.2 ⟨⟨h'.1, h'.2.le⟩, hτ.1.2⟩
      rw [hgz τ this, zero_mul]
  have heq : ∀ θ ∈ Icc (0:ℝ) (2 * T1), GC θ =
      (g θ : ℂ) + ∫ τ in (0:ℝ)..θ, (g τ : ℂ) * (L τ θ : ℂ) := by
    intro θ hθ
    simp only [GC]
    rw [heqR θ hθ, Complex.ofReal_add, ← intervalIntegral.integral_ofReal]
    push_cast; rfl
  have hLi : ∀ θ ∈ Icc (0:ℝ) (2 * T1),
      IntervalIntegrable (fun τ => (g τ : ℂ) * (L τ θ : ℂ)) volume 0 θ := by
    intro θ hθ
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hθ.1).2 ?_
    refine Measure.integrableOn_of_bounded (M := M * Λ) measure_Ioc_lt_top.ne
      ((Complex.measurable_ofReal.comp hgm).mul
        (Complex.measurable_ofReal.comp (hLθ θ))).aestronglyMeasurable
      (Eventually.of_forall fun τ => ?_)
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (hM τ) (hLb τ θ) (abs_nonneg _) hM0
  have hG1 : IntervalIntegrable (fun θ => ‖GC θ‖) volume 0 (2 * T1) := hGi.norm
  have hG2 : IntervalIntegrable (fun θ => ‖GC θ‖ ^ 2) volume 0 (2 * T1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h2T.le).2
      (hGmem'.integrable_norm_pow two_ne_zero)
  have hV := volterra_inverse_bound_L2 h2T hΛ (g := fun τ => (g τ : ℂ)) (G := GC)
    (Complex.continuous_ofReal.comp hgc) hG1 hG2 (L := fun τ θ => (L τ θ : ℂ))
    (fun τ θ => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hLb τ θ) hLi heq
  -- `‖g‖_{L²(0,2T₁)} = ‖g‖_{L²(0,T₁)}`
  have hg2 : ∫ ϑ in (0:ℝ)..2 * T1, ‖(g ϑ : ℂ)‖ ^ 2 = ∫ τ in (0:ℝ)..T1, g τ ^ 2 := by
    have hc : Continuous fun ϑ => ‖(g ϑ : ℂ)‖ ^ 2 := (Complex.continuous_ofReal.comp hgc).norm.pow 2
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := T1) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
    have h0 : ∫ ϑ in T1..2 * T1, ‖(g ϑ : ℂ)‖ ^ 2 = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun ϑ hϑ => ?_)]
      · simp
      · rw [uIcc_of_le (by linarith)] at hϑ
        simp only
        rw [hgz ϑ (fun h => by linarith [h.2, hϑ.1]), Complex.ofReal_zero, norm_zero]
        norm_num
    rw [h0, add_zero]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hg2] at hV
  have hX : X = ∫ θ in (0:ℝ)..2 * T1, ‖GC θ‖ ^ 2 := (intervalIntegral.integral_of_le h2T.le).symm
  rw [← hX, show 2 * Λ * (2 * T1) = 4 * Λ * T1 by ring] at hV
  have hl0' : 0 ≤ 1 - l0 := by linarith
  have hE := Real.exp_pos (4 * Λ * T1)
  simp_rw [hFD]
  refine ⟨hint, ?_⟩
  calc (1 - l0) * π * ∫ τ in (0:ℝ)..T1, g τ ^ 2
      ≤ (1 - l0) * π * (Real.exp (4 * Λ * T1) * X) :=
        mul_le_mul_of_nonneg_left hV (by positivity)
    _ = Real.exp (4 * Λ * T1) * ((1 - l0) * (π * X)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcompl hE.le

/-- **thm:ls in the travel-time variable**: with the band `[1, k_n]` and a tail bound
`|D(k)| ≤ C_t k^{-2}` for `k ≥ k_n` (lem:tail),
`(1-λ₀) π ‖g‖² ≤ 2 e^{4ΛT₁} (∫_1^{k_n} |D|² + C_t² k_n^{-3}/3)`.
The symmetry `D(-k) = conj D(k)` (`L` real) halves `∫_{|k|≥1}`. -/
theorem ls_transformed {T1 Λ : ℝ} (hT1 : 0 < T1) (hΛ : 0 < Λ) :
    ∃ l0 : ℝ, 0 ≤ l0 ∧ l0 < 1 ∧ ∀ (g : ℝ → ℝ) (L : ℝ → ℝ → ℝ) (ψ2 : ℝ → ℝ → ℂ),
      Continuous g → (∀ τ, τ ∉ Ioo 0 T1 → g τ = 0) → Measurable (Function.uncurry L) →
      (∀ τ θ, |L τ θ| ≤ Λ) →
      (∀ k, ∀ τ ∈ Ioc 0 T1, ψ2 k τ = Complex.exp (2 * Complex.I * k * τ) +
        ∫ θ in Ioc τ (2 * T1), (L τ θ : ℂ) * Complex.exp (2 * Complex.I * k * θ)) →
      ∀ kn Ct : ℝ, 1 ≤ kn →
      (∀ k, kn ≤ k → ‖∫ τ in Ioc 0 T1, (g τ : ℂ) * ψ2 k τ‖ ≤ Ct * k ^ (-2 : ℝ)) →
      (1 - l0) * π * ∫ τ in (0:ℝ)..T1, g τ ^ 2 ≤
        2 * Real.exp (4 * Λ * T1) * ((∫ k in (1:ℝ)..kn, ‖∫ τ in Ioc 0 T1, (g τ : ℂ) * ψ2 k τ‖ ^ 2)
          + Ct ^ 2 * kn ^ (-3 : ℝ) / 3) := by
  obtain ⟨l0, hl0, hl1, hcore⟩ := ls_core hT1 hΛ
  refine ⟨l0, hl0, hl1, fun g L ψ2 hgc hgz hLm hLb hsq kn Ct hkn htail => ?_⟩
  obtain ⟨hint, hmain⟩ := hcore g L ψ2 hgc hgz hLm hLb hsq
  set D : ℝ → ℂ := fun k => ∫ τ in Ioc 0 T1, (g τ : ℂ) * ψ2 k τ
  set f : ℝ → ℝ := fun k => ‖D k‖ ^ 2
  -- symmetry
  have hψ : ∀ k, ∀ τ ∈ Ioc 0 T1, ψ2 (-k) τ = (starRingEnd ℂ) (ψ2 k τ) := by
    intro k τ hτ
    have e1 : (starRingEnd ℂ) (Complex.exp (2 * Complex.I * (k : ℂ) * (τ : ℂ))) =
        Complex.exp (2 * Complex.I * ((-k : ℝ) : ℂ) * (τ : ℂ)) := by
      rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal, map_ofNat]
    have e2 : ∀ θ : ℝ, (starRingEnd ℂ) ((L τ θ : ℂ) * Complex.exp (2 * Complex.I * (k : ℂ) * (θ : ℂ))) =
        (L τ θ : ℂ) * Complex.exp (2 * Complex.I * ((-k : ℝ) : ℂ) * (θ : ℂ)) := by
      intro θ
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; congr 2; simp [Complex.conj_ofReal, map_ofNat]
    rw [hsq (-k) τ hτ, hsq k τ hτ, map_add, ← integral_conj, e1]
    exact congrArg (HAdd.hAdd _) (integral_congr_ae (Eventually.of_forall fun θ => (e2 θ).symm))
  have hsym : ∀ k, f (-k) = f k := by
    intro k
    have : D (-k) = (starRingEnd ℂ) (D k) := by
      simp only [D]
      rw [← integral_conj]
      refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
      simp only [hψ k τ hτ, map_mul, Complex.conj_ofReal]
    simp only [f, this, Complex.norm_conj]
  -- `∫_{|k| ≥ 1} f = 2 ∫_{k ≥ 1} f`
  have hset : (Ioo (-1:ℝ) 1)ᶜ = Iic (-1) ∪ Ici 1 := by
    ext k; simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt, mem_union, mem_Iic, mem_Ici]
  have hdisj : Disjoint (Iic (-1:ℝ)) (Ici 1) := by
    rw [Set.disjoint_left]; intro k h1 h2; simp only [mem_Iic, mem_Ici] at h1 h2; linarith
  have hneg : ∫ k in Iic (-1:ℝ), f k = ∫ k in Ici (1:ℝ), f k := by
    have := integral_comp_neg_Iic (-1) f
    rw [neg_neg, ← integral_Ici_eq_integral_Ioi] at this
    rw [← this]
    exact integral_congr_ae (Eventually.of_forall fun k => (hsym k).symm)
  have h2 : ∫ k in (Ioo (-1:ℝ) 1)ᶜ, f k = 2 * ∫ k in Ici (1:ℝ), f k := by
    rw [hset, setIntegral_union hdisj measurableSet_Ici hint.integrableOn hint.integrableOn, hneg]
    ring
  -- split at `k_n`
  have hsplit : ∫ k in Ici (1:ℝ), f k = (∫ k in (1:ℝ)..kn, f k) + ∫ k in Ici kn, f k := by
    rw [← Ico_union_Ici_eq_Ici hkn, setIntegral_union (Set.disjoint_left.2 fun k h1 h2 =>
      by simp only [mem_Ico, mem_Ici] at h1 h2; linarith) measurableSet_Ici hint.integrableOn
      hint.integrableOn, intervalIntegral.integral_of_le hkn, integral_Ico_eq_integral_Ioc]
  have hkn0 : 0 < kn := by linarith
  have htail' : ∫ k in Ici kn, f k ≤ Ct ^ 2 * kn ^ (-3 : ℝ) / 3 := by
    rw [integral_Ici_eq_integral_Ioi]
    have hb : IntegrableOn (fun k : ℝ => Ct ^ 2 * k ^ (-4 : ℝ)) (Ioi kn) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hkn0).const_mul _
    calc ∫ k in Ioi kn, f k ≤ ∫ k in Ioi kn, Ct ^ 2 * k ^ (-4 : ℝ) := by
          refine setIntegral_mono_on hint.integrableOn hb measurableSet_Ioi fun k hk => ?_
          have hk0 : 0 < k := hkn0.trans hk
          have h1 := htail k hk.le
          have h0 : 0 ≤ ‖D k‖ := norm_nonneg _
          have hsq' : ‖D k‖ ^ 2 ≤ (Ct * k ^ (-2 : ℝ)) ^ 2 := pow_le_pow_left₀ h0 h1 2
          have e : (Ct * k ^ (-2 : ℝ)) ^ 2 = Ct ^ 2 * k ^ (-4 : ℝ) := by
            rw [mul_pow, ← Real.rpow_natCast (k ^ (-2 : ℝ)), ← Real.rpow_mul hk0.le]; norm_num
          show ‖D k‖ ^ 2 ≤ _
          rw [← e]; exact hsq'
      _ = Ct ^ 2 * kn ^ (-3 : ℝ) / 3 := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hkn0]; norm_num; ring
  have hE := Real.exp_pos (4 * Λ * T1)
  calc (1 - l0) * π * ∫ τ in (0:ℝ)..T1, g τ ^ 2
      ≤ Real.exp (4 * Λ * T1) * ∫ k in (Ioo (-1:ℝ) 1)ᶜ, f k := hmain
    _ = 2 * Real.exp (4 * Λ * T1) * ((∫ k in (1:ℝ)..kn, f k) + ∫ k in Ici kn, f k) := by
        rw [h2, hsplit]; ring
    _ ≤ _ := by gcongr

end PaperVerify.RLM
