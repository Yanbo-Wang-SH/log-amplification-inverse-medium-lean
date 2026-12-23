import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # paper2, prop:to — the kernel of the transformation operator (successive approximations)

Writing `m(τ,k) = 1 + ∫₀^∞ B(τ,y) e^{2iky} dy`, the Volterra equation (eq:jost) becomes
`B(τ,w) = ∫_{τ+w}^{T} V + ∫_τ^T V(σ) ∫_{max(0, w-(σ-τ))}^{w} B(σ,y) dy dσ`.
We solve it by successive approximations `B₀, B₁, …` and prove, for `|V| ≤ A`:
`B_j(τ,w) = 0` if `τ + w ≥ T`, and `|B_j(τ,w)| ≤ A^{j+1}(T-τ)^{2j+1}/(2j+1)!` for `τ ≤ T`.
(The paper uses `L¹`-type bounds `½Σ₀ e^{Σ₁}`; the sup-norm bound used here is what the later
lemmas need, namely a bound uniform over `Z`.) -/

open MeasureTheory Set

namespace PaperVerify.TransOp

variable (V : ℝ → ℝ) (T : ℝ)

/-- The integral operator of the kernel equation. -/
noncomputable def Kop (B : ℝ → ℝ → ℝ) (τ w : ℝ) : ℝ :=
  ∫ σ in Ioc τ T, V σ * ∫ y in Ioc (max 0 (w - (σ - τ))) w, B σ y

/-- Successive approximations. -/
noncomputable def Bj : ℕ → ℝ → ℝ → ℝ
  | 0 => fun τ w => ∫ t in Ioc (τ + w) T, V t
  | j + 1 => Kop V T (Bj j)

variable {V T}

lemma measurable_inner {B : ℝ → ℝ → ℝ} (hB : Measurable (Function.uncurry B)) :
    Measurable (fun q : ℝ × ℝ × ℝ =>
      ∫ y in Ioc (max 0 (q.2.2 - (q.1 - q.2.1))) q.2.2, B q.1 y) := by
  have hset : MeasurableSet {p : (ℝ × ℝ × ℝ) × ℝ |
      p.2 ∈ Ioc (max 0 (p.1.2.2 - (p.1.1 - p.1.2.1))) p.1.2.2} := by
    simp only [mem_Ioc, setOf_and]
    exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (by fun_prop) (by fun_prop))
  have hf : StronglyMeasurable (fun p : (ℝ × ℝ × ℝ) × ℝ =>
      {p : (ℝ × ℝ × ℝ) × ℝ | p.2 ∈ Ioc (max 0 (p.1.2.2 - (p.1.1 - p.1.2.1))) p.1.2.2}.indicator
        (fun p => B p.1.1 p.2) p) := by
    refine (Measurable.indicator ?_ hset).stronglyMeasurable
    exact hB.comp (f := fun p : (ℝ × ℝ × ℝ) × ℝ => (p.1.1, p.2)) (by fun_prop)
  have := hf.integral_prod_right' (ν := volume)
  convert this.measurable using 1
  funext q
  rw [← integral_indicator measurableSet_Ioc]
  congr 1

lemma measurable_Kop {B : ℝ → ℝ → ℝ} (hV : Measurable V) (hB : Measurable (Function.uncurry B)) :
    Measurable (Function.uncurry (Kop V T B)) := by
  have hI := measurable_inner hB
  have hset : MeasurableSet {p : (ℝ × ℝ) × ℝ | p.2 ∈ Ioc p.1.1 T} := by
    simp only [mem_Ioc, setOf_and]
    exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (by fun_prop) (by fun_prop))
  have hf : StronglyMeasurable (fun p : (ℝ × ℝ) × ℝ =>
      {p : (ℝ × ℝ) × ℝ | p.2 ∈ Ioc p.1.1 T}.indicator
        (fun p => V p.2 * ∫ y in Ioc (max 0 (p.1.2 - (p.2 - p.1.1))) p.1.2, B p.2 y) p) := by
    refine (Measurable.indicator ?_ hset).stronglyMeasurable
    refine (hV.comp measurable_snd).mul ?_
    exact hI.comp (f := fun p : (ℝ × ℝ) × ℝ => (p.2, p.1.1, p.1.2)) (by fun_prop)
  have := hf.integral_prod_right' (ν := volume)
  convert this.measurable using 1
  funext p
  simp only [Function.uncurry, Kop]
  rw [← integral_indicator measurableSet_Ioc]
  congr 1

lemma measurable_B0 (hV : Measurable V) : Measurable (Function.uncurry (Bj V T 0)) := by
  have hset : MeasurableSet {p : (ℝ × ℝ) × ℝ | p.2 ∈ Ioc (p.1.1 + p.1.2) T} := by
    simp only [mem_Ioc, setOf_and]
    exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (by fun_prop) (by fun_prop))
  have hf : StronglyMeasurable (fun p : (ℝ × ℝ) × ℝ =>
      {p : (ℝ × ℝ) × ℝ | p.2 ∈ Ioc (p.1.1 + p.1.2) T}.indicator (fun p => V p.2) p) :=
    ((hV.comp measurable_snd).indicator hset).stronglyMeasurable
  have := hf.integral_prod_right' (ν := volume)
  convert this.measurable using 1
  funext p
  simp only [Function.uncurry, Bj]
  rw [← integral_indicator measurableSet_Ioc]
  congr 1

lemma measurable_Bj (hV : Measurable V) : ∀ j, Measurable (Function.uncurry (Bj V T j))
  | 0 => measurable_B0 hV
  | j + 1 => measurable_Kop hV (measurable_Bj hV j)

/-- **Support**: `B_j(τ,w) = 0` when `τ + w ≥ T`. -/
lemma Bj_eq_zero : ∀ (j : ℕ) {τ w : ℝ}, T ≤ τ + w → Bj V T j τ w = 0
  | 0, τ, w, h => by
    simp only [Bj]
    rw [Ioc_eq_empty (not_lt.2 h), Measure.restrict_empty, integral_zero_measure]
  | j + 1, τ, w, h => by
    simp only [Bj, Kop]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro σ hσ
    have : ∫ y in Ioc (max 0 (w - (σ - τ))) w, Bj V T j σ y = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro y hy
      apply Bj_eq_zero j
      have := lt_of_le_of_lt (le_max_right _ _) hy.1
      linarith
    rw [this, mul_zero]

/-- `∫_τ^T (σ-τ)(T-σ)^n dσ = (T-τ)^{n+2}/((n+1)(n+2))`. -/
lemma integral_poly {τ : ℝ} (hτ : τ ≤ T) (n : ℕ) :
    ∫ σ in Ioc τ T, (σ - τ) * (T - σ) ^ n = (T - τ) ^ (n + 2) / ((n + 1) * (n + 2)) := by
  rw [← intervalIntegral.integral_of_le hτ]
  have hF : ∀ σ ∈ uIcc τ T, HasDerivAt (fun σ => -((σ - τ) * (T - σ) ^ (n + 1) / (n + 1))
      - (T - σ) ^ (n + 2) / ((n + 1) * (n + 2))) ((σ - τ) * (T - σ) ^ n) σ := by
    intro σ _
    have h1 : HasDerivAt (fun σ : ℝ => T - σ) (-1) σ := by
      simpa using (hasDerivAt_id σ).const_sub T
    have h2 := (h1.pow (n + 1))
    have h3 := (h1.pow (n + 2))
    have h4 : HasDerivAt (fun σ : ℝ => σ - τ) 1 σ := by simpa using (hasDerivAt_id σ).sub_const τ
    have := (((h4.mul h2).div_const ((n:ℝ) + 1)).neg).sub (h3.div_const (((n:ℝ) + 1) * (n + 2)))
    convert this using 1
    have hn1 : ((n:ℝ) + 1) ≠ 0 := by positivity
    have hn2 : ((n:ℝ) + 2) ≠ 0 := by positivity
    simp only [Pi.pow_apply]
    push_cast
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun σ : ℝ => (σ - τ) * (T - σ) ^ n).intervalIntegrable _ _)]
  simp only [sub_self, zero_mul, zero_div, neg_zero, zero_pow (by omega : n + 2 ≠ 0)]
  ring

/-- **Bound** `|B_j(τ,w)| ≤ A^{j+1}(T-τ)^{2j+1}/(2j+1)!` for `τ ≤ T`, `w ≥ 0`. -/
lemma abs_Bj_le {A : ℝ} (hA0 : 0 ≤ A) (hV : Measurable V) (hA : ∀ t, |V t| ≤ A) :
    ∀ (j : ℕ) {τ w : ℝ}, τ ≤ T → 0 ≤ w →
      |Bj V T j τ w| ≤ A ^ (j + 1) * (T - τ) ^ (2 * j + 1) / (2 * j + 1).factorial
  | 0, τ, w, hτ, hw => by
    simp only [Bj, zero_add, pow_one, mul_zero, Nat.factorial_one, Nat.cast_one, div_one]
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (τ + w) T) (C := A)
      measure_Ioc_lt_top (fun t _ => by rw [Real.norm_eq_abs]; exact hA t)
    rw [Real.norm_eq_abs, Real.volume_real_Ioc] at h
    refine h.trans ?_
    gcongr
    rw [max_le_iff]; constructor <;> linarith
  | j + 1, τ, w, hτ, hw => by
    set C := A ^ (j + 1) / (2 * j + 1).factorial
    have hC : 0 ≤ C := by positivity
    have hinner : ∀ σ ∈ Ioc τ T, |∫ y in Ioc (max 0 (w - (σ - τ))) w, Bj V T j σ y| ≤
        (σ - τ) * (C * (T - σ) ^ (2 * j + 1)) := by
      intro σ hσ
      have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (max 0 (w - (σ - τ))) w)
        (C := C * (T - σ) ^ (2 * j + 1)) measure_Ioc_lt_top (fun y hy => by
          rw [Real.norm_eq_abs]
          have hy0 : 0 ≤ y := le_trans (le_max_left _ _) hy.1.le
          have := abs_Bj_le hA0 hV hA j hσ.2 hy0
          calc |Bj V T j σ y| ≤ A ^ (j + 1) * (T - σ) ^ (2 * j + 1) / (2 * j + 1).factorial := this
            _ = C * (T - σ) ^ (2 * j + 1) := by simp only [C]; ring)
      rw [Real.norm_eq_abs, Real.volume_real_Ioc] at h
      refine h.trans ?_
      have hTσ : 0 ≤ T - σ := by linarith [hσ.2]
      have hst : 0 ≤ σ - τ := by linarith [hσ.1]
      have hmx := le_max_right 0 (w - (σ - τ))
      have hm : max (w - max 0 (w - (σ - τ))) 0 ≤ σ - τ := by
        rw [max_le_iff]; constructor <;> linarith
      calc C * (T - σ) ^ (2 * j + 1) * max (w - max 0 (w - (σ - τ))) 0
          ≤ C * (T - σ) ^ (2 * j + 1) * (σ - τ) := by gcongr
        _ = (σ - τ) * (C * (T - σ) ^ (2 * j + 1)) := by ring
    simp only [Bj, Kop]
    have hg : IntegrableOn (fun σ => A * ((σ - τ) * (C * (T - σ) ^ (2 * j + 1)))) (Ioc τ T) :=
      (by fun_prop : Continuous fun σ : ℝ => A * ((σ - τ) * (C * (T - σ) ^ (2 * j + 1))))
        |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h := norm_integral_le_of_norm_le hg (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hA σ) (hinner σ hσ) (abs_nonneg _) hA0)
    rw [Real.norm_eq_abs] at h
    refine h.trans (le_of_eq ?_)
    have e : ∫ σ in Ioc τ T, A * ((σ - τ) * (C * (T - σ) ^ (2 * j + 1)))
        = A * C * ∫ σ in Ioc τ T, (σ - τ) * (T - σ) ^ (2 * j + 1) := by
      rw [← integral_const_mul]; congr 1; funext σ; ring
    rw [e, integral_poly hτ]
    simp only [C]
    have hf : ((2 * (j + 1) + 1).factorial : ℝ) =
        (2 * j + 1).factorial * ((2 * j + 1 : ℕ) + 1) * ((2 * j + 1 : ℕ) + 2) := by
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by ring, Nat.factorial_succ,
        Nat.factorial_succ]
      push_cast; ring
    rw [hf]
    have h1 : ((2 * j + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring

end PaperVerify.TransOp
