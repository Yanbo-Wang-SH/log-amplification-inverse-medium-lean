import PaperVerify.IM1Lower5

/-!
# thm:small Step 3：入口段平坦的严格容许背景

论文用截断函数乘 `q₁`。这里改用伸缩平移 `q_b(x) = q₁((x − r)/(1 − r))`：
它在 `[0,r)` 上为零，`C^s` 中 `q_b → q₁`（`r → 0`）。所以由内部条件 (eq:interior)，
存在严格容许、在 `[0, r₀]` 上为零的背景（`flat_background`）。
-/

open Real Set Filter Topology

namespace PaperVerify.IM1

/-- 在 `x > 1` 处为零的函数，其各阶导数在 `x > 1` 处为零 -/
lemma iteratedDeriv_eq_zero_of_gt_one {f : ℝ → ℝ} (h1 : ∀ x, 1 < x → f x = 0) :
    ∀ n : ℕ, ∀ x, 1 < x → iteratedDeriv n f x = 0
  | 0, x, hx => by simpa using h1 x hx
  | n + 1, x, hx => by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv n f =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact iteratedDeriv_eq_zero_of_gt_one h1 n y hy
    rw [hev.deriv_eq]
    simp

lemma iteratedDeriv_dilate {f : ℝ → ℝ} {j : ℕ} (hf : ContDiff ℝ j f) (c r x : ℝ) :
    iteratedDeriv j (fun x => f (c * x - c * r)) x = c ^ j * iteratedDeriv j f (c * x - c * r) := by
  have hS : ContDiff ℝ j (fun u => f (u - c * r)) := hf.comp (contDiff_id.sub contDiff_const)
  rw [iteratedDeriv_comp_const_mul (f := fun u => f (u - c * r)) hS c,
    iteratedDeriv_comp_sub_const]

/-- 伸缩平移在 `C⁰` 中逼近（对固定的连续 `f`，支集在 `[0,1]`） -/
lemma dilate_close {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ x, x < 0 → f x = 0)
    (h1 : ∀ x, 1 < x → f x = 0) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x, |(1 / (1 - r)) ^ j * f (1 / (1 - r) * x - 1 / (1 - r) * r) - f x| ≤ ε := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hf.continuousOn
  have hB : ∀ x, |f x| ≤ |C| := fun x => by
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · exact (show |f x| ≤ C by rw [← Real.norm_eq_abs]; exact hC x hx).trans (le_abs_self C)
    · rcases not_and_or.1 hx with h | h
      · rw [h0 x (lt_of_not_ge h), abs_zero]; exact abs_nonneg _
      · rw [h1 x (lt_of_not_ge h), abs_zero]; exact abs_nonneg _
  set B := |C| with hBdef
  have hB0 : 0 ≤ B := abs_nonneg _
  have huc := (isCompact_Icc (a := (-1:ℝ)) (b := 2)).uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 2) (by linarith)
  -- 三个在 `𝓝 0` 中成立的条件
  have hcont : ContinuousAt (fun r : ℝ => 1 / (1 - r)) 0 :=
    by fun_prop (disch := norm_num)
  have e1 : ∀ᶠ r in 𝓝 (0:ℝ), |(1 / (1 - r)) ^ j - 1| < ε / (2 * (B + 1)) := by
    have ht : Tendsto (fun r : ℝ => (1 / (1 - r)) ^ j) (𝓝 0) (𝓝 1) := by
      convert (hcont.pow j).tendsto using 2
      simp
    have := ht.eventually (Metric.ball_mem_nhds 1 (by positivity : 0 < ε / (2 * (B + 1))))
    filter_upwards [this] with r hr
    simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hr; exact hr
  have e2 : ∀ᶠ r in 𝓝 (0:ℝ), (1 / (1 - r) - 1) + 1 / (1 - r) * r < min δ 1 := by
    have ht : Tendsto (fun r : ℝ => (1 / (1 - r) - 1) + 1 / (1 - r) * r) (𝓝 0) (𝓝 0) := by
      convert ((hcont.sub (continuousAt_const (y := (1:ℝ)))).add
        (hcont.mul continuousAt_id)).tendsto using 2
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id]; norm_num
    exact ht.eventually (gt_mem_nhds (lt_min hδ one_pos))
  have e3 : ∀ᶠ r in 𝓝 (0:ℝ), r < 1 / 2 := gt_mem_nhds (by norm_num)
  filter_upwards [nhdsWithin_le_nhds (e1.and (e2.and e3)), self_mem_nhdsWithin]
    with r ⟨hr1, hr2, hr3⟩ hr0 x
  have hr0' : 0 < r := hr0
  have h1r : 0 < 1 - r := by linarith
  set c := 1 / (1 - r) with hc
  have hc1 : 1 ≤ c := by rw [hc, le_div_iff₀ h1r]; linarith
  have hcr : c * (1 - r) = 1 := by rw [hc]; field_simp
  have hcrle : c * r ≤ 1 := by linarith [min_le_right δ 1, show 0 ≤ c - 1 by linarith]
  set y := c * x - c * r with hy
  by_cases hx0 : x < 0
  · have : y < 0 := by rw [hy]; nlinarith [hc1, hr0']
    rw [h0 y this, h0 x hx0]; simp; linarith
  by_cases hx1 : 1 < x
  · have : 1 < y := by rw [hy]; nlinarith [hcr, hc1]
    rw [h1 y this, h1 x hx1]; simp; linarith
  push_neg at hx0 hx1
  have hyI : y ∈ Icc (-1:ℝ) 2 := by
    rw [hy]; constructor <;> nlinarith [hcr, hcrle, hx0, hx1, hc1, hr0']
  have hxI : x ∈ Icc (-1:ℝ) 2 := ⟨by linarith, by linarith⟩
  have hdist : dist y x < δ := by
    rw [Real.dist_eq, hy, abs_lt]
    have : (c - 1) * x ≤ c - 1 := by nlinarith
    have hcr0 : 0 ≤ c * r := by positivity
    have hcx : 0 ≤ (c - 1) * x := mul_nonneg (by linarith) hx0
    constructor <;> nlinarith [min_le_left δ 1]
  have hfy := hδf y hyI x hxI hdist
  rw [Real.dist_eq] at hfy
  have hcj : |c ^ j - 1| * |f y| ≤ ε / 2 := by
    have := mul_le_mul hr1.le (hB y) (abs_nonneg _) (by positivity)
    have h2 : ε / (2 * (B + 1)) * B ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  calc |c ^ j * f y - f x| = |(c ^ j - 1) * f y + (f y - f x)| := by congr 1; ring
    _ ≤ |(c ^ j - 1) * f y| + |f y - f x| := abs_add_le _ _
    _ ≤ ε / 2 + ε / 2 := by rw [abs_mul]; linarith
    _ = ε := by ring

/-- **平坦背景**：内部条件 ⇒ 存在严格容许、在 `[0, r₀]` 上为零的 `q_b`。 -/
theorem flat_background {n0 Mq : ℝ} {s : ℕ} {q0 : ℝ → ℝ} (cd : ClassData n0 Mq s q0)
    (hint : Interior n0 Mq s q0) :
    ∃ qb : ℝ → ℝ, ∃ r0 : ℝ, 0 < r0 ∧ r0 ≤ 1 ∧ (∀ t ∈ Icc (0:ℝ) r0, qb t = 0) ∧
      StrictlyAdmissible n0 Mq s q0 qb := by
  obtain ⟨q1, c0, hc0, hq1, hq1M, hq1n⟩ := hint
  have hM := cd.M_pos
  have hfc : ∀ j ≤ s, Continuous (iteratedDeriv j q1) := fun j hj =>
    hq1.1.continuous_iteratedDeriv j (by exact_mod_cast hj)
  have hf0 : ∀ j, ∀ x, x < 0 → iteratedDeriv j q1 x = 0 := fun j x hx =>
    iteratedDeriv_eq_zero_of_neg (fun y hy => hq1.2.1 y fun h => by linarith [h.1]) j x hx
  have hf1 : ∀ j, ∀ x, 1 < x → iteratedDeriv j q1 x = 0 := fun j x hx =>
    iteratedDeriv_eq_zero_of_gt_one (fun y hy => hq1.2.1 y fun h => by linarith [h.2]) j x hx
  have hev : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ j ∈ Finset.range (s + 1), ∀ x,
      |(1 / (1 - r)) ^ j * iteratedDeriv j q1 (1 / (1 - r) * x - 1 / (1 - r) * r) -
        iteratedDeriv j q1 x| ≤ Mq / 4 :=
    (Filter.eventually_all_finset _).2 fun j hj =>
      dilate_close (hfc j (by simp at hj; omega)) (hf0 j) (hf1 j) j (by linarith)
  have hev2 : ∀ᶠ r in 𝓝[>] (0:ℝ), r < 1 / 2 := nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))
  obtain ⟨r, hr, hr2, hr0⟩ := (hev.and (hev2.and self_mem_nhdsWithin)).exists
  have hr0' : 0 < r := hr0
  have h1r : 0 < 1 - r := by linarith
  set c := 1 / (1 - r) with hc
  have hc0 : 0 < c := by positivity
  have hcr : c * (1 - r) = 1 := by rw [hc]; field_simp
  set qb : ℝ → ℝ := fun x => q1 (c * x - c * r) with hqb
  have hqbs : ContDiff ℝ s qb :=
    hq1.1.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  -- 导数差
  have hdiff : ∀ j ≤ s, ∀ x, |iteratedDeriv j (fun y => qb y - q1 y) x| ≤ Mq / 4 := by
    intro j hj x
    have hqbj : ContDiff ℝ j qb := hqbs.of_le (by exact_mod_cast hj)
    have hq1j : ContDiff ℝ j q1 := hq1.1.of_le (by exact_mod_cast hj)
    rw [show (fun y => qb y - q1 y) = qb - q1 from rfl,
      iteratedDeriv_sub hqbj.contDiffAt hq1j.contDiffAt, hqb, iteratedDeriv_dilate hq1j]
    exact hr j (Finset.mem_range.2 (by omega)) x
  have hbound : ∀ j ≤ s, ∀ x, |iteratedDeriv j (fun y => qb y - q0 y) x| ≤ 3 * Mq / 4 := by
    intro j hj x
    have h1 : ContDiff ℝ j (fun y => qb y - q1 y) :=
      (hqbs.sub hq1.1).of_le (by exact_mod_cast hj)
    have h2 : ContDiff ℝ j (fun y => q1 y - q0 y) :=
      (hq1.1.sub cd.q0_smooth).of_le (by exact_mod_cast hj)
    rw [show (fun y => qb y - q0 y) = (fun y => qb y - q1 y) + (fun y => q1 y - q0 y) by
      funext y; simp only [Pi.add_apply]; ring, iteratedDeriv_add h1.contDiffAt h2.contDiffAt]
    have := hdiff j hj x
    have := hq1M j hj x
    have := abs_add_le (iteratedDeriv j (fun y => qb y - q1 y) x)
      (iteratedDeriv j (fun y => q1 y - q0 y) x)
    linarith
  refine ⟨qb, r / 2, by positivity, by linarith, fun t ht => ?_, ⟨hqbs, fun x hx => ?_,
    fun j hj x => (hbound j hj x).trans (by linarith), fun x => ?_⟩,
    3 * Mq / 4, by linarith, n0 + c0, by linarith, hbound, fun x => hq1n _⟩
  · -- 入口段平坦
    show q1 (c * t - c * r) = 0
    apply hq1.2.1
    intro h
    have : c * t - c * r < 0 := by nlinarith [ht.2, hc0, hr0']
    linarith [h.1]
  · -- 支集
    show q1 (c * x - c * r) = 0
    apply hq1.2.1
    intro h
    rcases not_and_or.1 hx with h' | h'
    · push_neg at h'; nlinarith [h.1, hc0, hr0']
    · push_neg at h'
      have : c * x - c * r > 1 := by nlinarith [hcr, hc0]
      linarith [h.2]
  · -- 下界
    show n0 ≤ 1 + q1 (c * x - c * r)
    linarith [hq1n (c * x - c * r)]

end PaperVerify.IM1

#print axioms PaperVerify.IM1.flat_background
