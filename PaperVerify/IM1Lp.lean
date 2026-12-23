import PaperVerify.IM1Step3b

/-!
# `W_p` 的范数：`eLpNorm` 与 `(∫₀¹|f|^p)^{1/p}`

`μ₀₁ = volume.restrict (Ioc 0 1)` 是概率测度。对连续函数：
* `eLpNorm_toReal_eq`：`‖f‖_{L^p(μ₀₁)} = (∫₀¹|f|^p)^{1/p}`（`1 ≤ p < ∞`）；
* `eLpNorm_le_sup`：`|f| ≤ C` 于 `[0,1]` ⇒ `‖f‖_{L^p} ≤ C`（含 `p = ∞`）；
* `eLpNorm_mono_exp`：`p ≤ q ⇒ ‖f‖_p ≤ ‖f‖_q`；
* `eLpNorm_sub_toReal`、`eLpNorm_telescope`：三角不等式与伸缩和。
-/

open MeasureTheory Set
open scoped ENNReal

namespace PaperVerify.IM1

/-- `volume` 限制在 `(0,1]` 上 -/
noncomputable abbrev μ01 : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)

instance : IsProbabilityMeasure μ01 := ⟨by simp [μ01]⟩

lemma memLp_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (p : ℝ≥0∞) : MemLp f p μ01 := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact ae_of_all _ fun x hx => hC x (Ioc_subset_Icc_self hx)

lemma eLpNorm_toReal_eq {f : ℝ → ℝ} (hf : Continuous f) {p : ℝ} (hp : 1 ≤ p) :
    (eLpNorm f (ENNReal.ofReal p) μ01).toReal = (∫ x in (0:ℝ)..1, |f x| ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  rw [(memLp_of_continuous hf _).eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 hp0).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le, intervalIntegral.integral_of_le zero_le_one,
    one_div]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)]
  simp only [Real.norm_eq_abs]

lemma eLpNorm_le_sup {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ C) (p : ℝ≥0∞) : (eLpNorm f p μ01).toReal ≤ C := by
  have h := eLpNorm_le_of_ae_bound (μ := μ01) (p := p) hf.aestronglyMeasurable (C := C) (by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ fun x hx => by rw [Real.norm_eq_abs]; exact hC x (Ioc_subset_Icc_self hx))
  rw [measure_univ, ENNReal.one_rpow, one_mul] at h
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_ofReal hC0] at this

lemma eLpNorm_mono_exp {f : ℝ → ℝ} (hf : Continuous f) {p q : ℝ≥0∞} (hpq : p ≤ q) :
    (eLpNorm f p μ01).toReal ≤ (eLpNorm f q μ01).toReal :=
  ENNReal.toReal_mono (memLp_of_continuous hf q).eLpNorm_lt_top.ne
    (eLpNorm_le_eLpNorm_of_exponent_le hpq)

lemma eLpNorm_sub_toReal {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    (eLpNorm (f - g) p μ01).toReal ≤ (eLpNorm f p μ01).toReal + (eLpNorm g p μ01).toReal := by
  rw [← ENNReal.toReal_add (memLp_of_continuous hf p).eLpNorm_lt_top.ne
    (memLp_of_continuous hg p).eLpNorm_lt_top.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨(memLp_of_continuous hf p).eLpNorm_lt_top.ne,
    (memLp_of_continuous hg p).eLpNorm_lt_top.ne⟩) (eLpNorm_sub_le hp)

/-- 反向三角不等式：`‖f‖ − ‖g‖ ≤ ‖f − g‖`（实数形式） -/
lemma eLpNorm_rev_tri {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    (eLpNorm f p μ01).toReal - (eLpNorm g p μ01).toReal ≤ (eLpNorm (f - g) p μ01).toReal := by
  have h := eLpNorm_sub_toReal (f := f - g) (g := -g) (hf.sub hg) hg.neg hp
  rw [show f - g - -g = f by funext x; simp, eLpNorm_neg] at h
  linarith

/-- 伸缩和：`‖g_n − g_0‖ ≤ Σ ‖g_{i+1} − g_i‖` -/
lemma eLpNorm_telescope {g : ℕ → ℝ → ℝ} (hg : ∀ i, Continuous (g i)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (n : ℕ) :
    (eLpNorm (g n - g 0) p μ01).toReal ≤
      ∑ i ∈ Finset.range n, (eLpNorm (g (i + 1) - g i) p μ01).toReal := by
  have hsum : g n - g 0 = ∑ i ∈ Finset.range n, (g (i + 1) - g i) := by
    rw [Finset.sum_range_sub (f := g)]
  rw [hsum, ← ENNReal.toReal_sum fun i _ =>
    (memLp_of_continuous ((hg (i + 1)).sub (hg i)) p).eLpNorm_lt_top.ne]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ =>
    (memLp_of_continuous ((hg (i + 1)).sub (hg i)) p).eLpNorm_lt_top.ne) (eLpNorm_sum_le hp)

/-- 鸽笼：总和 `≥ S` 的 `n` 项中有一项 `≥ S/n` -/
lemma exists_ge_avg {n : ℕ} (hn : 0 < n) {a : ℕ → ℝ} {S : ℝ}
    (h : S ≤ ∑ i ∈ Finset.range n, a i) : ∃ i < n, S / n ≤ a i := by
  have hne : (Finset.range n).Nonempty := Finset.nonempty_range_iff.2 hn.ne'
  have h2 : ∑ i ∈ Finset.range n, S / n ≤ ∑ i ∈ Finset.range n, a i := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : (n : ℝ) * (S / n) = S := by field_simp
    rw [this]; exact h
  obtain ⟨i, hi, hle⟩ := Finset.exists_le_of_sum_le hne h2
  exact ⟨i, Finset.mem_range.1 hi, hle⟩

end PaperVerify.IM1

#print axioms PaperVerify.IM1.eLpNorm_toReal_eq
#print axioms PaperVerify.IM1.eLpNorm_telescope
