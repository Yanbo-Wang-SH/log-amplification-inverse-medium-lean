import PaperVerify.RLMTOSum
import PaperVerify.RLMTOSwap

/-! # paper2, prop:to — the representation identity, first term -/

open MeasureTheory Set

namespace PaperVerify.TransOp

variable {V : ℝ → ℝ} {T A : ℝ}

/-- First Fubini identity: `∫_τ^T (∫_0^{σ-τ} E) V(σ) dσ = ∫_0^{T-τ} E(u) B₀(τ,u) du`. -/
lemma claim1 (hV : Measurable V) (hA : ∀ t, |V t| ≤ A) {τ : ℝ} (hτ : τ ≤ T) {E : ℝ → ℂ}
    (hE : Measurable E) (hEb : ∀ u, ‖E u‖ ≤ 1) :
    ∫ σ in Ioc τ T, (∫ u in Ioc 0 (σ - τ), E u) * (V σ : ℂ) =
      ∫ u in Ioc 0 (T - τ), E u * ((Bj V T 0 τ u : ℝ) : ℂ) := by
  set S : Set (ℝ × ℝ) := {p | p.1 ∈ Ioc τ T ∧ p.2 ∈ Ioc 0 (p.1 - τ)}
  have hS : MeasurableSet S := by
    simp only [S, mem_Ioc, setOf_and]
    refine ((measurableSet_lt ?_ ?_).inter (measurableSet_le ?_ ?_)).inter
      ((measurableSet_lt ?_ ?_).inter (measurableSet_le ?_ ?_)) <;> fun_prop
  have hSbox : S ⊆ Icc τ T ×ˢ Icc 0 (T - τ) := by
    rintro ⟨σ, u⟩ ⟨h1, h2⟩
    exact ⟨⟨h1.1.le, h1.2⟩, ⟨h2.1.le, by linarith [h2.2, h1.2]⟩⟩
  set f : ℝ → ℝ → ℂ := fun σ u => E u * (V σ : ℂ)
  have hf : Measurable (Function.uncurry f) :=
    (hE.comp measurable_snd).mul (Complex.measurable_ofReal.comp (hV.comp measurable_fst))
  have hM : ∀ σ u, ‖f σ u‖ ≤ 1 * A := fun σ u => by
    simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hEb u) (hA σ) (abs_nonneg _) zero_le_one
  have hsw := swap_box hf hM hS hSbox
  -- left side
  have hL : ∫ σ in Ioc τ T, (∫ u in Ioc 0 (σ - τ), E u) * (V σ : ℂ) =
      ∫ σ, ∫ u, S.indicator (Function.uncurry f) (σ, u) := by
    rw [← integral_indicator measurableSet_Ioc]
    congr 1; funext σ
    by_cases hσ : σ ∈ Ioc τ T
    · rw [indicator_of_mem hσ, ← integral_mul_const, ← integral_indicator measurableSet_Ioc]
      congr 1; funext u
      by_cases hu : u ∈ Ioc 0 (σ - τ)
      · rw [indicator_of_mem hu, indicator_of_mem (show (σ, u) ∈ S from ⟨hσ, hu⟩)]; rfl
      · rw [indicator_of_notMem hu, indicator_of_notMem (show (σ, u) ∉ S from fun h => hu h.2)]
    · rw [indicator_of_notMem hσ]
      symm
      apply integral_eq_zero_of_ae
      exact Filter.Eventually.of_forall fun u =>
        indicator_of_notMem (show (σ, u) ∉ S from fun h => hσ h.1) _
  -- right side
  have hR : ∫ u in Ioc 0 (T - τ), E u * ((Bj V T 0 τ u : ℝ) : ℂ) =
      ∫ u, ∫ σ, S.indicator (Function.uncurry f) (σ, u) := by
    rw [← integral_indicator measurableSet_Ioc]
    congr 1; funext u
    by_cases hu : u ∈ Ioc 0 (T - τ)
    · rw [indicator_of_mem hu]
      simp only [Bj]
      rw [← integral_complex_ofReal, ← integral_Icc_eq_integral_Ioc, ← integral_const_mul,
        ← integral_indicator measurableSet_Icc]
      congr 1; funext σ
      by_cases hσ : σ ∈ Icc (τ + u) T
      · rw [indicator_of_mem hσ, indicator_of_mem (show (σ, u) ∈ S from
          ⟨⟨by linarith [hσ.1, hu.1], hσ.2⟩, ⟨hu.1, by linarith [hσ.1]⟩⟩)]; rfl
      · rw [indicator_of_notMem hσ, indicator_of_notMem (show (σ, u) ∉ S from fun h =>
          hσ ⟨by linarith [h.2.2], h.1.2⟩)]
    · rw [indicator_of_notMem hu]
      symm
      apply integral_eq_zero_of_ae
      refine Filter.Eventually.of_forall fun σ => indicator_of_notMem ?_ _
      intro h
      exact hu ⟨h.2.1, by linarith [h.2.2, h.1.2]⟩
  rw [hL, hR, hsw]

/-- Convolution step for fixed `σ`: with `E(u) = e^{cu}`, `a, b ≥ 0`, `g` bounded measurable and
`g = 0` on `[b, ∞)`,
`(∫_0^a E)(∫_0^b g E) = ∫_0^{a+b} E(w) ∫_{max(0,w-a)}^{w} g`. -/
lemma claim2a {c : ℂ} (hEb : ∀ u : ℝ, ‖Complex.exp (c * u)‖ ≤ 1) {a b G : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) {g : ℝ → ℝ} (hg : Measurable g) (hG : ∀ y, 0 ≤ y → |g y| ≤ G)
    (hg0 : ∀ y, b ≤ y → g y = 0) :
    (∫ u in Ioc 0 a, Complex.exp (c * u)) * ∫ y in Ioc 0 b, (g y : ℂ) * Complex.exp (c * y) =
      ∫ w in Ioc 0 (a + b), Complex.exp (c * w) *
        ((∫ y in Ioc (max 0 (w - a)) w, g y : ℝ) : ℂ) := by
  set E : ℝ → ℂ := fun u => Complex.exp (c * u)
  have hE : Measurable E := by fun_prop
  -- step 1: pull the u-integral inside and translate
  have h1 : (∫ u in Ioc 0 a, E u) * ∫ y in Ioc 0 b, (g y : ℂ) * E y =
      ∫ y in Ioc 0 b, (g y : ℂ) * ∫ w in Ioc y (y + a), E w := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
    have htr : ∫ w in Ioc y (y + a), E w = ∫ u in Ioc 0 a, E u * E y := by
      rw [← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le ha]
      have := intervalIntegral.integral_comp_add_right (fun w => E w) (a := 0) (b := a) y
      simp only [zero_add] at this
      rw [show y + a = a + y by ring, ← this]
      congr 1; funext u
      simp only [E]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [htr, integral_mul_const]; ring
  -- step 2: swap
  set S : Set (ℝ × ℝ) := {p | p.1 ∈ Ioc 0 b ∧ p.2 ∈ Ioc p.1 (p.1 + a)}
  have hS : MeasurableSet S := by
    simp only [S, mem_Ioc, setOf_and]
    refine ((measurableSet_lt ?_ ?_).inter (measurableSet_le ?_ ?_)).inter
      ((measurableSet_lt ?_ ?_).inter (measurableSet_le ?_ ?_)) <;> fun_prop
  have hSbox : S ⊆ Icc 0 b ×ˢ Icc 0 (a + b) := by
    rintro ⟨y, w⟩ ⟨h1, h2⟩
    exact ⟨⟨h1.1.le, h1.2⟩, ⟨by linarith [h1.1, h2.1], by linarith [h2.2, h1.2]⟩⟩
  set f : ℝ → ℝ → ℂ := fun y w => (g y : ℂ) * E w
  have hf : Measurable (Function.uncurry f) :=
    (Complex.measurable_ofReal.comp (hg.comp measurable_fst)).mul (hE.comp measurable_snd)
  have hM : ∀ p ∈ S, ‖Function.uncurry f p‖ ≤ G * 1 := fun p hp => by
    have hy : 0 ≤ p.1 := hp.1.1.le
    simp only [f, Function.uncurry, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hG p.1 hy) (hEb p.2) (norm_nonneg _) ((abs_nonneg _).trans (hG p.1 hy))
  have hsw := swap_box' hf hS hM hSbox
  have hL : ∫ y in Ioc 0 b, (g y : ℂ) * ∫ w in Ioc y (y + a), E w =
      ∫ y, ∫ w, S.indicator (Function.uncurry f) (y, w) := by
    rw [← integral_indicator measurableSet_Ioc]
    congr 1; funext y
    by_cases hy : y ∈ Ioc 0 b
    · rw [indicator_of_mem hy, ← integral_const_mul, ← integral_indicator measurableSet_Ioc]
      congr 1; funext w
      by_cases hw : w ∈ Ioc y (y + a)
      · rw [indicator_of_mem hw, indicator_of_mem (show (y, w) ∈ S from ⟨hy, hw⟩)]; rfl
      · rw [indicator_of_notMem hw, indicator_of_notMem (show (y, w) ∉ S from fun h => hw h.2)]
    · rw [indicator_of_notMem hy]
      symm
      apply integral_eq_zero_of_ae
      exact Filter.Eventually.of_forall fun w =>
        indicator_of_notMem (show (y, w) ∉ S from fun h => hy h.1) _
  have hR : ∫ w in Ioc 0 (a + b), E w * ((∫ y in Ioc (max 0 (w - a)) w, g y : ℝ) : ℂ) =
      ∫ w, ∫ y, S.indicator (Function.uncurry f) (y, w) := by
    rw [← integral_indicator measurableSet_Ioc]
    congr 1; funext w
    by_cases hw : w ∈ Ioc 0 (a + b)
    · rw [indicator_of_mem hw, ← integral_complex_ofReal, ← integral_const_mul,
        ← integral_indicator measurableSet_Ioc]
      -- the two y-sets differ only at y ∈ {w - a, w} (and where g = 0)
      apply integral_congr_ae
      have hnull : (volume : Measure ℝ) ({w - a, w} : Set ℝ) = 0 :=
        (Set.toFinite _).measure_zero _
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun y hy => ?_) hnull
      simp only [mem_setOf_eq] at hy
      by_contra hyn
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hyn
      apply hy
      by_cases hgy : b ≤ y
      · -- g y = 0
        have : g y = 0 := hg0 y hgy
        simp only [indicator, mem_Ioc, mem_setOf_eq, f, Function.uncurry, S, this,
          Complex.ofReal_zero, mul_zero, zero_mul]
        split_ifs <;> rfl
      · push Not at hgy
        by_cases hin : y ∈ Ioc (max 0 (w - a)) w
        · have hS' : (y, w) ∈ S := by
            refine ⟨⟨lt_of_le_of_lt (le_max_left _ _) hin.1, hgy.le⟩, ?_, ?_⟩
            · exact lt_of_le_of_ne hin.2 hyn.2
            · have := lt_of_le_of_lt (le_max_right _ _) hin.1; linarith
          rw [indicator_of_mem hin, indicator_of_mem hS']
          show E w * (g y : ℂ) = (g y : ℂ) * E w
          ring
        · have hS' : (y, w) ∉ S := by
            rintro ⟨h1, h2⟩
            apply hin
            refine ⟨max_lt h1.1 ?_, h2.1.le⟩
            rcases lt_or_eq_of_le (show w - a ≤ y by linarith [h2.2]) with h | h
            · exact h
            · exact absurd h.symm hyn.1
          rw [indicator_of_notMem hin, indicator_of_notMem hS']
    · rw [indicator_of_notMem hw]
      symm
      apply integral_eq_zero_of_ae
      refine Filter.Eventually.of_forall fun y => indicator_of_notMem ?_ _
      rintro ⟨h1, h2⟩
      exact hw ⟨by linarith [h1.1, h2.1], by linarith [h2.2, h1.2]⟩
  rw [h1, hL, hR, hsw]

/-- Second Fubini identity:
`∫_τ^T (∫_0^{σ-τ}E) V(σ) (∫_0^{T-σ} B(σ,y)E(y)dy) dσ = ∫_0^{T-τ} E(w) (Kop B)(τ,w) dw`. -/
lemma claim2 (hV : Measurable V) (hA : ∀ t, |V t| ≤ A) {τ : ℝ} (hτ : τ ≤ T) {c : ℂ}
    (hEb : ∀ u : ℝ, ‖Complex.exp (c * u)‖ ≤ 1) {B : ℝ → ℝ → ℝ}
    (hB : Measurable (Function.uncurry B)) {Θ : ℝ}
    (hBb : ∀ σ y, τ ≤ σ → 0 ≤ y → |B σ y| ≤ Θ) (hB0 : ∀ σ y, T ≤ σ + y → B σ y = 0) :
    ∫ σ in Ioc τ T, (∫ u in Ioc 0 (σ - τ), Complex.exp (c * u)) * (V σ : ℂ) *
        ∫ y in Ioc 0 (T - σ), (B σ y : ℂ) * Complex.exp (c * y) =
      ∫ w in Ioc 0 (T - τ), Complex.exp (c * w) * ((Kop V T B τ w : ℝ) : ℂ) := by
  have hΘ : 0 ≤ Θ := (abs_nonneg _).trans (hBb τ 0 le_rfl le_rfl)
  set G : ℝ → ℝ → ℝ := fun σ w => ∫ y in Ioc (max 0 (w - (σ - τ))) w, B σ y
  -- pointwise in σ
  have hpt : ∀ σ ∈ Ioc τ T, (∫ u in Ioc 0 (σ - τ), Complex.exp (c * u)) * (V σ : ℂ) *
      ∫ y in Ioc 0 (T - σ), (B σ y : ℂ) * Complex.exp (c * y) =
      (V σ : ℂ) * ∫ w in Ioc 0 (T - τ), Complex.exp (c * w) * ((G σ w : ℝ) : ℂ) := by
    intro σ hσ
    have h := claim2a hEb (a := σ - τ) (b := T - σ) (G := Θ) (by linarith [hσ.1])
      (by linarith [hσ.2]) (g := B σ) (hB.comp (f := fun y : ℝ => (σ, y)) (by fun_prop))
      (fun y hy => hBb σ y hσ.1.le hy)
      (fun y hy => hB0 σ y (by linarith))
    rw [show σ - τ + (T - σ) = T - τ by ring] at h
    rw [mul_comm _ (V σ : ℂ), mul_assoc, h]
  rw [setIntegral_congr_fun measurableSet_Ioc hpt]
  set S : Set (ℝ × ℝ) := {p | p.1 ∈ Ioc τ T ∧ p.2 ∈ Ioc 0 (T - τ)}
  have hS : MeasurableSet S := by
    simp only [S, mem_Ioc, setOf_and]
    refine ((measurableSet_lt ?_ ?_).inter (measurableSet_le ?_ ?_)).inter
      ((measurableSet_lt ?_ ?_).inter (measurableSet_le ?_ ?_)) <;> fun_prop
  have hSbox : S ⊆ Icc τ T ×ˢ Icc 0 (T - τ) := by
    rintro ⟨σ, w⟩ ⟨h1, h2⟩
    exact ⟨⟨h1.1.le, h1.2⟩, ⟨h2.1.le, h2.2⟩⟩
  set f : ℝ → ℝ → ℂ := fun σ w => (V σ : ℂ) * (Complex.exp (c * w) * ((G σ w : ℝ) : ℂ))
  have hGm : Measurable (Function.uncurry G) :=
    (measurable_inner hB).comp (f := fun p : ℝ × ℝ => (p.1, τ, p.2)) (by fun_prop)
  have hf : Measurable (Function.uncurry f) := by
    have h1 : Measurable fun p : ℝ × ℝ => (V p.1 : ℂ) :=
      Complex.measurable_ofReal.comp (hV.comp measurable_fst)
    have h2 : Measurable fun p : ℝ × ℝ => Complex.exp (c * p.2) := by fun_prop
    have h3 : Measurable fun p : ℝ × ℝ => ((G p.1 p.2 : ℝ) : ℂ) :=
      Complex.measurable_ofReal.comp hGm
    exact h1.mul (h2.mul h3)
  have hM : ∀ p ∈ S, ‖Function.uncurry f p‖ ≤ A * (1 * ((T - τ) * Θ)) := by
    rintro ⟨σ, w⟩ ⟨h1, h2⟩
    simp only [f, Function.uncurry, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hGb : |G σ w| ≤ (T - τ) * Θ := by
      have h := norm_setIntegral_le_of_norm_le_const (μ := volume)
        (s := Ioc (max 0 (w - (σ - τ))) w) (C := Θ) measure_Ioc_lt_top (fun y hy => by
          rw [Real.norm_eq_abs]
          exact hBb σ y h1.1.le (le_trans (le_max_left _ _) hy.1.le))
      rw [Real.norm_eq_abs] at h
      refine h.trans ?_
      rw [mul_comm]
      gcongr
      exact (vol_S_le h1.1).trans (by linarith [h1.2])
    have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA σ)
    gcongr
    · exact hA σ
    · exact hEb w
  have hsw := swap_box' hf hS hM hSbox
  have hL : ∫ σ in Ioc τ T, (V σ : ℂ) * ∫ w in Ioc 0 (T - τ), Complex.exp (c * w) *
      ((G σ w : ℝ) : ℂ) = ∫ σ, ∫ w, S.indicator (Function.uncurry f) (σ, w) := by
    rw [← integral_indicator measurableSet_Ioc]
    congr 1; funext σ
    by_cases hσ : σ ∈ Ioc τ T
    · rw [indicator_of_mem hσ, ← integral_const_mul, ← integral_indicator measurableSet_Ioc]
      congr 1; funext w
      by_cases hw : w ∈ Ioc 0 (T - τ)
      · rw [indicator_of_mem hw, indicator_of_mem (show (σ, w) ∈ S from ⟨hσ, hw⟩)]; rfl
      · rw [indicator_of_notMem hw, indicator_of_notMem (show (σ, w) ∉ S from fun h => hw h.2)]
    · rw [indicator_of_notMem hσ]
      symm
      apply integral_eq_zero_of_ae
      exact Filter.Eventually.of_forall fun w =>
        indicator_of_notMem (show (σ, w) ∉ S from fun h => hσ h.1) _
  have hR : ∫ w in Ioc 0 (T - τ), Complex.exp (c * w) * ((Kop V T B τ w : ℝ) : ℂ) =
      ∫ w, ∫ σ, S.indicator (Function.uncurry f) (σ, w) := by
    rw [← integral_indicator measurableSet_Ioc]
    congr 1; funext w
    by_cases hw : w ∈ Ioc 0 (T - τ)
    · rw [indicator_of_mem hw]
      simp only [Kop]
      rw [← integral_complex_ofReal, ← integral_const_mul, ← integral_indicator measurableSet_Ioc]
      congr 1; funext σ
      by_cases hσ : σ ∈ Ioc τ T
      · rw [indicator_of_mem hσ, indicator_of_mem (show (σ, w) ∈ S from ⟨hσ, hw⟩)]
        simp only [f, Function.uncurry, G]; push_cast; ring
      · rw [indicator_of_notMem hσ, indicator_of_notMem (show (σ, w) ∉ S from fun h => hσ h.1)]
    · rw [indicator_of_notMem hw]
      symm
      apply integral_eq_zero_of_ae
      exact Filter.Eventually.of_forall fun σ =>
        indicator_of_notMem (show (σ, w) ∉ S from fun h => hw h.2) _
  rw [hL, hR, hsw]

lemma measurable_partialFourier {B : ℝ → ℝ → ℝ} (hB : Measurable (Function.uncurry B)) (c : ℂ) :
    Measurable (fun σ : ℝ => ∫ y in Ioc 0 (T - σ), (B σ y : ℂ) * Complex.exp (c * y)) := by
  have hset : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioc 0 (T - p.1)} := by
    simp only [mem_Ioc, setOf_and]
    exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (by fun_prop) (by fun_prop))
  have hf : StronglyMeasurable (fun p : ℝ × ℝ =>
      {p : ℝ × ℝ | p.2 ∈ Ioc 0 (T - p.1)}.indicator
        (fun p => (B p.1 p.2 : ℂ) * Complex.exp (c * p.2)) p) := by
    refine (Measurable.indicator ?_ hset).stronglyMeasurable
    exact (Complex.measurable_ofReal.comp hB).mul (by fun_prop)
  have := hf.integral_prod_right' (ν := volume)
  convert this.measurable using 1
  funext σ
  rw [← integral_indicator measurableSet_Ioc]
  congr 1

/-- The modified Jost function built from the kernel: `m̃(τ) = 1 + ∫_0^{T-τ} B(τ,y)e^{2iky}dy`. -/
noncomputable def mt (V : ℝ → ℝ) (T k τ : ℝ) : ℂ :=
  1 + ∫ y in Ioc 0 (T - τ), (Bfun V T τ y : ℂ) * Complex.exp (2 * Complex.I * k * y)

lemma norm_exp_I (k y : ℝ) : ‖Complex.exp (2 * Complex.I * k * y)‖ ≤ 1 := by
  rw [Complex.norm_exp]
  have : (2 * Complex.I * k * y).re = 0 := by simp
  rw [this, Real.exp_zero]

/-- **prop:to (representation).** For `k ≠ 0` and `τ ≤ T`, `m̃` solves the Volterra equation
(eq:jost): `m̃(τ) = 1 + ∫_τ^T (e^{2ik(σ-τ)}-1)/(2ik) V(σ) m̃(σ) dσ`. -/
theorem mt_jost (hA0 : 0 ≤ A) (hV : Measurable V) (hA : ∀ t, |V t| ≤ A) {k : ℝ} (hk : k ≠ 0)
    {τ : ℝ} (hτ : τ ≤ T) :
    mt V T k τ = 1 + ∫ σ in Ioc τ T,
      (Complex.exp (2 * Complex.I * k * (σ - τ)) - 1) / (2 * Complex.I * k) * (V σ : ℂ) *
        mt V T k σ := by
  set c : ℂ := 2 * Complex.I * k
  have hc : c ≠ 0 := by simp [c, hk]
  have hEb : ∀ u : ℝ, ‖Complex.exp (c * u)‖ ≤ 1 := fun u => norm_exp_I k u
  set L := T - τ
  have hL0 : 0 ≤ L := by simp only [L]; linarith
  set Θ := A * L * Real.exp (A * L ^ 2)
  have hBb : ∀ σ y, τ ≤ σ → 0 ≤ y → |Bfun V T σ y| ≤ Θ := fun σ y hσ hy =>
    abs_Bfun_le hA0 hV hA hy (by simp only [L]; linarith) hL0
  have hB0 : ∀ σ y, T ≤ σ + y → Bfun V T σ y = 0 := fun σ y h => Bfun_eq_zero hA0 h
  have hBm := measurable_Bfun (T := T) hA0 hV hA
  -- φ(σ - τ) as an integral
  have hφ : ∀ σ ∈ Ioc τ T, (Complex.exp (c * (σ - τ)) - 1) / c =
      ∫ u in Ioc 0 (σ - τ), Complex.exp (c * u) := by
    intro σ hσ
    rw [← intervalIntegral.integral_of_le (by linarith [hσ.1]), integral_exp_mul_complex hc]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    push_cast; ring_nf
  -- split the integrand
  have hsplit : ∀ σ ∈ Ioc τ T, (Complex.exp (c * (σ - τ)) - 1) / c * (V σ : ℂ) * mt V T k σ =
      (∫ u in Ioc 0 (σ - τ), Complex.exp (c * u)) * (V σ : ℂ)
      + (∫ u in Ioc 0 (σ - τ), Complex.exp (c * u)) * (V σ : ℂ) *
          ∫ y in Ioc 0 (T - σ), (Bfun V T σ y : ℂ) * Complex.exp (c * y) := by
    intro σ hσ
    rw [hφ σ hσ, mt]; ring
  have hφm : Measurable fun σ : ℝ => (Complex.exp (c * (σ - τ)) - 1) / c := by fun_prop
  have hφb : ∀ σ ∈ Ioc τ T, ‖(Complex.exp (c * (σ - τ)) - 1) / c‖ ≤ (T - τ) := by
    intro σ hσ
    rw [hφ σ hσ]
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc 0 (σ - τ)) (C := 1)
      measure_Ioc_lt_top (fun u _ => hEb u)
    refine h.trans ?_
    rw [Real.volume_real_Ioc, one_mul, max_le_iff]
    constructor <;> linarith [hσ.1, hσ.2]
  have hint1 : IntegrableOn (fun σ => (∫ u in Ioc 0 (σ - τ), Complex.exp (c * u)) * (V σ : ℂ))
      (Ioc τ T) := by
    have hVc := Complex.measurable_ofReal.comp hV
    have hm1 : Measurable (fun σ : ℝ => (Complex.exp (c * (σ - τ)) - 1) / c * (V σ : ℂ)) :=
      hφm.mul hVc
    refine (Measure.integrableOn_of_bounded (M := (T - τ) * A) measure_Ioc_lt_top.ne
      hm1.aestronglyMeasurable ?_).congr_fun
      (fun σ hσ => by beta_reduce; rw [hφ σ hσ]) measurableSet_Ioc
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
    show ‖(Complex.exp (c * (σ - τ)) - 1) / c * (V σ : ℂ)‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hφb σ hσ) (hA σ) (abs_nonneg _) (by linarith [hσ.1, hσ.2])
  have hint2 : IntegrableOn (fun σ => (∫ u in Ioc 0 (σ - τ), Complex.exp (c * u)) * (V σ : ℂ) *
      ∫ y in Ioc 0 (T - σ), (Bfun V T σ y : ℂ) * Complex.exp (c * y)) (Ioc τ T) := by
    have hVc := Complex.measurable_ofReal.comp hV
    have hm2 : Measurable (fun σ : ℝ => (Complex.exp (c * (σ - τ)) - 1) / c * (V σ : ℂ) *
        ∫ y in Ioc 0 (T - σ), (Bfun V T σ y : ℂ) * Complex.exp (c * y)) :=
      (hφm.mul hVc).mul (measurable_partialFourier hBm c)
    refine (Measure.integrableOn_of_bounded (M := (T - τ) * A * ((T - τ) * Θ))
      measure_Ioc_lt_top.ne hm2.aestronglyMeasurable ?_).congr_fun
      (fun σ hσ => by beta_reduce; rw [hφ σ hσ]) measurableSet_Ioc
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
    show ‖(Complex.exp (c * (σ - τ)) - 1) / c * (V σ : ℂ) *
        ∫ y in Ioc 0 (T - σ), (Bfun V T σ y : ℂ) * Complex.exp (c * y)‖ ≤ _
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hI : ‖∫ y in Ioc 0 (T - σ), (Bfun V T σ y : ℂ) * Complex.exp (c * y)‖ ≤ (T - τ) * Θ := by
      have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc 0 (T - σ)) (C := Θ)
        measure_Ioc_lt_top (fun y hy => by
          calc ‖(Bfun V T σ y : ℂ) * Complex.exp (c * y)‖
              = |Bfun V T σ y| * ‖Complex.exp (c * y)‖ := by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            _ ≤ Θ * 1 :=
                mul_le_mul (hBb σ y hσ.1.le hy.1.le) (hEb y) (norm_nonneg _)
                  ((abs_nonneg _).trans (hBb σ y hσ.1.le hy.1.le))
            _ = Θ := mul_one _)
      refine h.trans ?_
      rw [Real.volume_real_Ioc, mul_comm]
      have hΘ : 0 ≤ Θ := by positivity
      gcongr
      rw [max_le_iff]; constructor <;> linarith [hσ.1, hσ.2]
    have hΘ : 0 ≤ Θ := by positivity
    have := hφb σ hσ
    gcongr
    · exact hA σ
  rw [setIntegral_congr_fun measurableSet_Ioc hsplit, integral_add hint1 hint2,
    claim1 hV hA hτ (by fun_prop) hEb, claim2 hV hA hτ hEb hBm hBb hB0]
  -- combine with the kernel equation
  have hB0b : ∀ w : ℝ, 0 ≤ w → |Bj V T 0 τ w| ≤ A * (T - τ) := fun w hw => by
    have := abs_Bj_le hA0 hV hA 0 hτ hw; simpa using this
  have hiB0 : IntegrableOn (fun w : ℝ => Complex.exp (c * w) * ((Bj V T 0 τ w : ℝ) : ℂ))
      (Ioc 0 (T - τ)) := by
    refine Measure.integrableOn_of_bounded (M := 1 * (A * (T - τ))) measure_Ioc_lt_top.ne
      ((by fun_prop : Measurable fun w : ℝ => Complex.exp (c * w)).mul
        (Complex.measurable_ofReal.comp ((measurable_Bj hV 0).comp
          (f := fun w : ℝ => (τ, w)) (by fun_prop)))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
    show ‖Complex.exp (c * w) * ((Bj V T 0 τ w : ℝ) : ℂ)‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hEb w) (hB0b w hw.1.le) (abs_nonneg _) zero_le_one
  have hiK : IntegrableOn (fun w : ℝ => Complex.exp (c * w) * ((Kop V T (Bfun V T) τ w : ℝ) : ℂ))
      (Ioc 0 (T - τ)) := by
    refine Measure.integrableOn_of_bounded (M := 1 * (Θ + A * (T - τ))) measure_Ioc_lt_top.ne
      ((by fun_prop : Measurable fun w : ℝ => Complex.exp (c * w)).mul
        (Complex.measurable_ofReal.comp ((measurable_Kop hV hBm).comp
          (f := fun w : ℝ => (τ, w)) (by fun_prop)))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
    show ‖Complex.exp (c * w) * ((Kop V T (Bfun V T) τ w : ℝ) : ℂ)‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have e := Bfun_eq (T := T) hA0 hV hA (τ := τ) hw.1.le
    have hK : |Kop V T (Bfun V T) τ w| ≤ Θ + A * (T - τ) := by
      have h1 := hBb τ w le_rfl hw.1.le
      have h2 := hB0b w hw.1.le
      have : Kop V T (Bfun V T) τ w = Bfun V T τ w - Bj V T 0 τ w := by linarith
      rw [this]
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    exact mul_le_mul (hEb w) hK (abs_nonneg _) zero_le_one
  rw [← integral_add hiB0 hiK, mt, add_right_inj]
  refine setIntegral_congr_fun measurableSet_Ioc fun w hw => ?_
  rw [Bfun_eq (T := T) hA0 hV hA hw.1.le]
  push_cast; ring

end PaperVerify.TransOp
