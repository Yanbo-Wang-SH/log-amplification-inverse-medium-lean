import PaperVerify.RLMTOKernel
import Mathlib.Analysis.SpecificLimits.Normed

/-! # paper2, prop:to — summing the successive approximations

`B = ∑ B_j` converges for `w ≥ 0`, `|B(τ,w)| ≤ A L e^{A L²}` whenever `0 ≤ T - τ ≤ L`,
`B(τ,w) = 0` for `τ + w ≥ T`, and `B` solves the kernel equation
`B(τ,w) = ∫_{τ+w}^T V + Kop B (τ,w)`. -/

open MeasureTheory Set Filter Topology

namespace PaperVerify.TransOp

variable {V : ℝ → ℝ} {T A : ℝ}

/-- Majorant `A L (A L²)^j / j!`. -/
noncomputable def β (A L : ℝ) (j : ℕ) : ℝ := A * L * ((A * L ^ 2) ^ j / j.factorial)

lemma summable_β (A L : ℝ) : Summable (β A L) :=
  (Real.summable_pow_div_factorial (A * L ^ 2)).mul_left (A * L)

lemma tsum_β (A L : ℝ) : ∑' j, β A L j = A * L * Real.exp (A * L ^ 2) := by
  unfold β; rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

lemma β_nonneg {A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (j : ℕ) : 0 ≤ β A L j := by
  unfold β; positivity

lemma abs_Bj_le_β (hA0 : 0 ≤ A) (hV : Measurable V) (hA : ∀ t, |V t| ≤ A) (j : ℕ) {τ w L : ℝ}
    (hw : 0 ≤ w) (hL : T - τ ≤ L) (hL0 : 0 ≤ L) : |Bj V T j τ w| ≤ β A L j := by
  rcases le_or_gt τ T with hτ | hτ
  · refine (abs_Bj_le hA0 hV hA j hτ hw).trans ?_
    unfold β
    have h1 : (T - τ) ^ (2 * j + 1) ≤ L ^ (2 * j + 1) := pow_le_pow_left₀ (by linarith) hL _
    have h2 : ((j.factorial : ℕ) : ℝ) ≤ ((2 * j + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have h3 : (0:ℝ) < j.factorial := by positivity
    calc A ^ (j + 1) * (T - τ) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)
        ≤ A ^ (j + 1) * L ^ (2 * j + 1) / (j.factorial : ℝ) := by
          apply div_le_div₀ (by positivity) (by gcongr) h3 h2
      _ = _ := by ring
  · rw [Bj_eq_zero j (by linarith), abs_zero]; exact β_nonneg hA0 hL0 j

/-- The kernel `B = ∑ B_j`. -/
noncomputable def Bfun (V : ℝ → ℝ) (T : ℝ) (τ w : ℝ) : ℝ := ∑' j, Bj V T j τ w

lemma hasSum_Bj (hA0 : 0 ≤ A) (hV : Measurable V) (hA : ∀ t, |V t| ≤ A) {τ w : ℝ} (hw : 0 ≤ w) :
    HasSum (fun j => Bj V T j τ w) (Bfun V T τ w) := by
  apply Summable.hasSum
  refine Summable.of_norm_bounded (summable_β A (max (T - τ) 0)) fun j => ?_
  rw [Real.norm_eq_abs]
  exact abs_Bj_le_β hA0 hV hA j hw (le_max_left _ _) (le_max_right _ _)

lemma abs_Bfun_le (hA0 : 0 ≤ A) (hV : Measurable V) (hA : ∀ t, |V t| ≤ A) {τ w L : ℝ}
    (hw : 0 ≤ w) (hL : T - τ ≤ L) (hL0 : 0 ≤ L) :
    |Bfun V T τ w| ≤ A * L * Real.exp (A * L ^ 2) := by
  rw [← tsum_β]
  have hb : ∀ j, ‖Bj V T j τ w‖ ≤ β A L j := fun j => by
    rw [Real.norm_eq_abs]; exact abs_Bj_le_β hA0 hV hA j hw hL hL0
  have hs : Summable (fun j => ‖Bj V T j τ w‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb (summable_β A L)
  have h1 := norm_tsum_le_tsum_norm hs
  have h2 := Summable.tsum_le_tsum hb hs (summable_β A L)
  rw [Real.norm_eq_abs] at h1
  unfold Bfun
  linarith

lemma Bfun_eq_zero (hA0 : 0 ≤ A) {τ w : ℝ} (h : T ≤ τ + w) : Bfun V T τ w = 0 := by
  unfold Bfun
  simp [Bj_eq_zero _ h]

lemma vol_S_le {τ w σ : ℝ} (hσ : τ < σ) :
    volume.real (Ioc (max 0 (w - (σ - τ))) w) ≤ σ - τ := by
  rw [Real.volume_real_Ioc, max_le_iff]
  have := le_max_right 0 (w - (σ - τ))
  constructor <;> linarith

/-- **The kernel equation** `B = B₀ + Kop B` (for `w ≥ 0`). -/
theorem Bfun_eq (hA0 : 0 ≤ A) (hV : Measurable V) (hA : ∀ t, |V t| ≤ A) {τ w : ℝ} (hw : 0 ≤ w) :
    Bfun V T τ w = Bj V T 0 τ w + Kop V T (Bfun V T) τ w := by
  set L := max (T - τ) 0
  have hL0 : 0 ≤ L := le_max_right _ _
  have hs := hasSum_Bj (T := T) hA0 hV hA (τ := τ) hw
  have hs1 : HasSum (fun j => Bj V T (j + 1) τ w) (Bfun V T τ w - Bj V T 0 τ w) := by
    have := (hasSum_nat_add_iff' 1).2 hs
    simpa using this
  -- inner sums
  have hinner : ∀ σ ∈ Ioc τ T, HasSum (fun j => ∫ y in Ioc (max 0 (w - (σ - τ))) w, Bj V T j σ y)
      (∫ y in Ioc (max 0 (w - (σ - τ))) w, Bfun V T σ y) := by
    intro σ hσ
    have hLσ : T - σ ≤ L := le_trans (by linarith [hσ.1]) (le_max_left _ _)
    refine hasSum_integral_of_dominated_convergence (fun j _ => β A L j)
      (fun j => ((measurable_Bj hV j).comp (f := fun y : ℝ => (σ, y)) (by fun_prop)).aestronglyMeasurable)
      (fun j => ?_) (Eventually.of_forall fun _ => summable_β A L) ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hy0 : 0 ≤ y := le_trans (le_max_left _ _) hy.1.le
      rw [Real.norm_eq_abs]; exact abs_Bj_le_β hA0 hV hA j hy0 hLσ hL0
    · exact integrableOn_const measure_Ioc_lt_top.ne
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact hasSum_Bj hA0 hV hA (le_trans (le_max_left _ _) hy.1.le)
  -- outer sums
  have hKop : HasSum (fun j => Kop V T (Bj V T j) τ w) (Kop V T (Bfun V T) τ w) := by
    unfold Kop
    refine hasSum_integral_of_dominated_convergence (fun j _ => A * (L * β A L j))
      (fun j => ?_) (fun j => ?_) (Eventually.of_forall fun _ => (summable_β A L).mul_left (A * L)
        |>.congr fun _ => by ring) ?_ ?_
    · exact ((hV.mul ((measurable_inner (measurable_Bj hV j)).comp
        (f := fun σ : ℝ => (σ, τ, w)) (by fun_prop)))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
      have hLσ : T - σ ≤ L := le_trans (by linarith [hσ.1]) (le_max_left _ _)
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul (hA σ) ?_ (abs_nonneg _) hA0
      have h := norm_setIntegral_le_of_norm_le_const (μ := volume)
        (s := Ioc (max 0 (w - (σ - τ))) w) (C := β A L j) measure_Ioc_lt_top (fun y hy => by
          rw [Real.norm_eq_abs]
          exact abs_Bj_le_β hA0 hV hA j (le_trans (le_max_left _ _) hy.1.le) hLσ hL0)
      rw [Real.norm_eq_abs] at h
      refine h.trans ?_
      rw [mul_comm]
      gcongr
      · exact β_nonneg hA0 hL0 j
      · exact (vol_S_le hσ.1).trans (le_trans (by linarith [hσ.2]) (le_max_left _ _))
    · exact integrableOn_const measure_Ioc_lt_top.ne
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
      exact (hinner σ hσ).mul_left (V σ)
  have hKop' : HasSum (fun j => Bj V T (j + 1) τ w) (Kop V T (Bfun V T) τ w) := hKop
  have := hs1.unique hKop'
  linarith

lemma Bj_succ_neg (j : ℕ) {τ w : ℝ} (hw : w < 0) : Bj V T (j + 1) τ w = 0 := by
  simp only [Bj, Kop]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro σ _
  rw [Ioc_eq_empty (not_lt.2 (le_trans hw.le (le_max_left _ _))), Measure.restrict_empty,
    integral_zero_measure, mul_zero]

lemma hasSum_Bj_all (hA0 : 0 ≤ A) (hV : Measurable V) (hA : ∀ t, |V t| ≤ A) (τ w : ℝ) :
    HasSum (fun j => Bj V T j τ w) (Bfun V T τ w) := by
  rcases le_or_gt 0 w with hw | hw
  · exact hasSum_Bj hA0 hV hA hw
  · have h : HasSum (fun j => Bj V T j τ w) (Bj V T 0 τ w) := by
      apply hasSum_single 0
      intro j hj
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      exact Bj_succ_neg k hw
    rw [Bfun, h.tsum_eq]; exact h

lemma measurable_Bfun (hA0 : 0 ≤ A) (hV : Measurable V) (hA : ∀ t, |V t| ≤ A) :
    Measurable (Function.uncurry (Bfun V T)) := by
  refine measurable_of_tendsto_metrizable (f := fun n p => ∑ j ∈ Finset.range n,
    Function.uncurry (Bj V T j) p) (fun n => ?_) ?_
  · exact Finset.measurable_sum _ fun j _ => measurable_Bj hV j
  · rw [tendsto_pi_nhds]
    intro p
    exact (hasSum_Bj_all hA0 hV hA p.1 p.2).tendsto_sum_nat

end PaperVerify.TransOp
