import PaperVerify.RLMTORep
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # paper2, prop:to — uniqueness and the representation of the Jost solution

Any bounded measurable solution `m` of (eq:jost) on `[a,T]` coincides with `m̃`, the function
built from the kernel. Hence the Jost solution has the transformation-operator representation
`m(τ,k) = 1 + ∫_0^{T-τ} B(τ,y) e^{2iky} dy` with `|B| ≤ A L e^{A L²}` and `B = 0` for `τ+y ≥ T`. -/

open MeasureTheory Set Filter Topology

namespace PaperVerify.TransOp

variable {V : ℝ → ℝ} {T A : ℝ}

/-- Iterated Volterra bound ⇒ zero. -/
lemma volterra_zero {d : ℝ → ℝ} {a M K : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hd0 : ∀ τ ∈ Icc a T, 0 ≤ d τ) (hbd : ∀ τ ∈ Icc a T, d τ ≤ M)
    (hint : IntegrableOn d (Ioc a T))
    (hrec : ∀ τ ∈ Icc a T, d τ ≤ K * ∫ σ in Ioc τ T, d σ) :
    ∀ τ ∈ Icc a T, d τ = 0 := by
  have hn : ∀ n : ℕ, ∀ τ ∈ Icc a T, d τ ≤ M * K ^ n * (T - τ) ^ n / n.factorial := by
    intro n
    induction n with
    | zero => intro τ hτ; simpa using hbd τ hτ
    | succ n ih =>
      intro τ hτ
      refine (hrec τ hτ).trans ?_
      have hsub : Ioc τ T ⊆ Ioc a T := Ioc_subset_Ioc_left hτ.1
      have hmono : ∫ σ in Ioc τ T, d σ ≤ ∫ σ in Ioc τ T, M * K ^ n * (T - σ) ^ n / n.factorial := by
        refine setIntegral_mono_on (hint.mono_set hsub) ?_ measurableSet_Ioc fun σ hσ =>
          ih σ ⟨by linarith [hτ.1, hσ.1], hσ.2⟩
        exact ((by fun_prop : Continuous fun σ : ℝ => M * K ^ n * (T - σ) ^ n / n.factorial)
          |>.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      have hval : ∫ σ in Ioc τ T, M * K ^ n * (T - σ) ^ n / n.factorial =
          M * K ^ n * (T - τ) ^ (n + 1) / (n + 1).factorial := by
        rw [← intervalIntegral.integral_of_le hτ.2]
        have h1 : ∫ σ in τ..T, M * K ^ n * (T - σ) ^ n / n.factorial =
            M * K ^ n / n.factorial * ∫ σ in τ..T, (T - σ) ^ n := by
          rw [← intervalIntegral.integral_const_mul]; congr 1; funext σ; ring
        rw [h1, intervalIntegral.integral_comp_sub_left (fun x => x ^ n) T, integral_pow]
        simp only [sub_self, zero_pow (Nat.succ_ne_zero n), sub_zero]
        rw [Nat.factorial_succ]; push_cast
        have : (n.factorial : ℝ) ≠ 0 := by positivity
        field_simp
      calc K * ∫ σ in Ioc τ T, d σ
          ≤ K * ∫ σ in Ioc τ T, M * K ^ n * (T - σ) ^ n / n.factorial :=
            mul_le_mul_of_nonneg_left hmono hK
        _ = M * K ^ (n + 1) * (T - τ) ^ (n + 1) / (n + 1).factorial := by rw [hval]; ring
  intro τ hτ
  apply le_antisymm _ (hd0 τ hτ)
  have hlim : Tendsto (fun n : ℕ => M * ((K * (T - τ)) ^ n / n.factorial)) atTop (𝓝 0) := by
    have := (FloorSemiring.tendsto_pow_div_factorial_atTop (K * (T - τ))).const_mul M
    simpa using this
  refine ge_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  have := hn n τ hτ
  calc d τ ≤ M * K ^ n * (T - τ) ^ n / n.factorial := this
    _ = M * ((K * (T - τ)) ^ n / n.factorial) := by rw [mul_pow]; ring

lemma norm_phi_le {k : ℝ} (hk : k ≠ 0) (x : ℝ) :
    ‖(Complex.exp (2 * Complex.I * k * x) - 1) / (2 * Complex.I * k)‖ ≤ |x| := by
  have e : 2 * Complex.I * k * x = Complex.I * ((2 * k * x : ℝ) : ℂ) := by push_cast; ring
  rw [norm_div, e]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * k * x)
  have hc : ‖(2 * Complex.I * k : ℂ)‖ = 2 * |k| := by
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]; norm_num
  rw [hc, div_le_iff₀ (by positivity)]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  linarith

lemma norm_mt_le (hA0 : 0 ≤ A) (hV : Measurable V) (hA : ∀ t, |V t| ≤ A) (k : ℝ) {a τ : ℝ}
    (hτ : τ ∈ Icc a T) :
    ‖mt V T k τ‖ ≤ 1 + (T - a) * (A * (T - a) * Real.exp (A * (T - a) ^ 2)) := by
  have hL0 : 0 ≤ T - a := by linarith [hτ.1, hτ.2]
  unfold mt
  refine (norm_add_le _ _).trans ?_
  rw [norm_one]
  gcongr
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc 0 (T - τ))
    (f := fun y : ℝ => (Bfun V T τ y : ℂ) * Complex.exp (2 * Complex.I * k * y))
    (C := A * (T - a) * Real.exp (A * (T - a) ^ 2)) measure_Ioc_lt_top (fun (y : ℝ) hy => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hb := abs_Bfun_le (T := T) hA0 hV hA (τ := τ) hy.1.le (L := T - a) (by linarith [hτ.1])
        hL0
      have hE := norm_exp_I k y
      calc |Bfun V T τ y| * ‖Complex.exp (2 * Complex.I * k * y)‖
          ≤ (A * (T - a) * Real.exp (A * (T - a) ^ 2)) * 1 :=
            mul_le_mul hb hE (norm_nonneg _) ((abs_nonneg _).trans hb)
        _ = _ := mul_one _)
  refine h.trans ?_
  rw [Real.volume_real_Ioc, mul_comm]
  gcongr
  rw [max_le_iff]; constructor <;> linarith [hτ.1, hτ.2]

lemma measurable_mt (hA0 : 0 ≤ A) (hV : Measurable V) (hA : ∀ t, |V t| ≤ A) (k : ℝ) :
    Measurable (mt V T k) := by
  unfold mt
  have := measurable_partialFourier (T := T) (measurable_Bfun (T := T) hA0 hV hA)
    (2 * Complex.I * k)
  exact measurable_const.add this

/-- **prop:to, uniqueness**: every bounded measurable solution of (eq:jost) on `[a,T]` is `m̃`. -/
theorem jost_eq_mt (hA0 : 0 ≤ A) (hV : Measurable V) (hA : ∀ t, |V t| ≤ A) {k : ℝ} (hk : k ≠ 0)
    {a Mm : ℝ} (ha : a ≤ T) {m : ℝ → ℂ} (hm : Measurable m) (hmb : ∀ τ ∈ Icc a T, ‖m τ‖ ≤ Mm)
    (hjost : ∀ τ ∈ Icc a T, m τ = 1 + ∫ σ in Ioc τ T,
      (Complex.exp (2 * Complex.I * k * (σ - τ)) - 1) / (2 * Complex.I * k) * (V σ : ℂ) * m σ) :
    ∀ τ ∈ Icc a T, m τ = mt V T k τ := by
  set Θ := 1 + (T - a) * (A * (T - a) * Real.exp (A * (T - a) ^ 2))
  have hMm : 0 ≤ Mm := (norm_nonneg _).trans (hmb T ⟨ha, le_rfl⟩)
  set d : ℝ → ℝ := fun τ => ‖m τ - mt V T k τ‖
  have hdm : Measurable d := (hm.sub (measurable_mt hA0 hV hA k)).norm
  have hdb : ∀ τ ∈ Icc a T, d τ ≤ Mm + Θ := fun τ hτ =>
    (norm_sub_le _ _).trans (add_le_add (hmb τ hτ) (norm_mt_le hA0 hV hA k hτ))
  have hdi : IntegrableOn d (Ioc a T) :=
    Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hdm.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun τ hτ => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hdb τ ⟨hτ.1.le, hτ.2⟩)
  -- the integrands
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℝ → ℝ → ℂ, φ = fun (τ σ : ℝ) =>
      (Complex.exp (2 * Complex.I * k * (σ - τ)) - 1) / (2 * Complex.I * k) * (V σ : ℂ) :=
    ⟨_, rfl⟩
  have hVc : Measurable fun σ => (V σ : ℂ) := Complex.measurable_ofReal.comp hV
  have hφm : ∀ τ, Measurable (φ τ) := fun τ => by
    rw [hφdef]
    exact ((by fun_prop : Measurable fun σ : ℝ =>
      (Complex.exp (2 * Complex.I * k * (σ - τ)) - 1) / (2 * Complex.I * k))).mul hVc
  have hφb : ∀ τ σ, τ ≤ σ → ‖φ τ σ‖ ≤ |σ - τ| * A := fun τ σ _ => by
    rw [hφdef]; dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h := norm_phi_le hk (σ - τ)
    push_cast at h
    exact mul_le_mul h (hA σ) (abs_nonneg _) (abs_nonneg _)
  have hrec : ∀ τ ∈ Icc a T, d τ ≤ ((T - a) * A) * ∫ σ in Ioc τ T, d σ := by
    intro τ hτ
    have hsub : Ioc τ T ⊆ Ioc a T := Ioc_subset_Ioc_left hτ.1
    have hi1 : IntegrableOn (fun σ => φ τ σ * m σ) (Ioc τ T) :=
      Measure.integrableOn_of_bounded (M := (T - a) * A * Mm) measure_Ioc_lt_top.ne
        ((hφm τ).mul hm).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioc).mono fun σ hσ => by
          show ‖φ τ σ * m σ‖ ≤ _
          rw [norm_mul]
          have h1 := hφb τ σ hσ.1.le
          rw [abs_of_nonneg (by linarith [hσ.1])] at h1
          have hA0' : 0 ≤ A := hA0
          exact mul_le_mul (h1.trans (by gcongr <;> linarith [hσ.2, hτ.1]))
            (hmb σ ⟨by linarith [hσ.1, hτ.1], hσ.2⟩) (norm_nonneg _) (by positivity))
    have hi2 : IntegrableOn (fun σ => φ τ σ * mt V T k σ) (Ioc τ T) :=
      Measure.integrableOn_of_bounded (M := (T - a) * A * Θ) measure_Ioc_lt_top.ne
        ((hφm τ).mul (measurable_mt hA0 hV hA k)).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioc).mono fun σ hσ => by
          show ‖φ τ σ * mt V T k σ‖ ≤ _
          rw [norm_mul]
          have h1 := hφb τ σ hσ.1.le
          rw [abs_of_nonneg (by linarith [hσ.1])] at h1
          exact mul_le_mul (h1.trans (by gcongr <;> linarith [hσ.2, hτ.1]))
            (norm_mt_le hA0 hV hA k ⟨by linarith [hσ.1, hτ.1], hσ.2⟩) (norm_nonneg _)
            (by positivity))
    have hmt := mt_jost hA0 hV hA hk hτ.2
    have hdiff : m τ - mt V T k τ = ∫ σ in Ioc τ T, φ τ σ * (m σ - mt V T k σ) := by
      rw [hjost τ hτ, hmt, hφdef]
      rw [hφdef] at hi1 hi2
      rw [add_sub_add_left_eq_sub, ← integral_sub hi1 hi2]
      congr 1; funext σ; ring
    show ‖m τ - mt V T k τ‖ ≤ _
    rw [hdiff]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine setIntegral_mono_on (IntegrableOn.congr_fun (hi1.sub hi2).norm (fun σ _ => by
      simp only [Pi.sub_apply]; rw [mul_sub]) measurableSet_Ioc)
      ((hdi.mono_set hsub).const_mul _) measurableSet_Ioc fun σ hσ => ?_
    rw [norm_mul]
    have h1 := hφb τ σ hσ.1.le
    rw [abs_of_nonneg (by linarith [hσ.1])] at h1
    exact mul_le_mul_of_nonneg_right (h1.trans (by gcongr <;> linarith [hσ.2, hτ.1]))
      (norm_nonneg _)
  have hTa : 0 ≤ T - a := by linarith
  have hΘ : 0 ≤ Θ := by positivity
  have hz := volterra_zero (d := d) (a := a) (M := Mm + Θ) (K := (T - a) * A)
    (mul_nonneg hTa hA0) (by linarith)
    (fun τ _ => norm_nonneg _) hdb hdi hrec
  intro τ hτ
  have := hz τ hτ
  simp only [d, norm_eq_zero, sub_eq_zero] at this
  exact this

end PaperVerify.TransOp
