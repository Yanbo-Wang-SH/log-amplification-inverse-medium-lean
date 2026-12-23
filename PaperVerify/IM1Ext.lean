import PaperVerify.IM1Global

/-!
# 把 `[0,1]` 上的 `C¹` 函数延拓到整条实轴，并保持模的下界

`Bao.DatHyp`（lem:datah 的假设）要求 `Π` 在整条实轴上可导、导数连续、`|Π| ≥ 2b`，
而精确阻抗的估计只在 `[0,1]` 上成立。`ext_C1` 给出这样的延拓：
`Pe(t) = P(0) + ∫₀ᵗ G`，`G = F(clamp t)·tent(t)`，`tent` 在 `[0,1]` 外 `ε` 距离内降到 `0`。
-/

open Set MeasureTheory intervalIntegral Complex

namespace PaperVerify.IM1

/-- 截断到 `[0,1]` -/
def cl01 (t : ℝ) : ℝ := max 0 (min 1 t)

lemma cl01_mem (t : ℝ) : cl01 t ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma cl01_of_mem {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : cl01 t = t := by
  unfold cl01; rw [min_eq_right ht.2, max_eq_right ht.1]

lemma cl01_of_nonpos {t : ℝ} (ht : t ≤ 0) : cl01 t = 0 := by
  unfold cl01; exact max_eq_left ((min_le_right _ _).trans ht)

lemma cl01_of_ge {t : ℝ} (ht : 1 ≤ t) : cl01 t = 1 := by
  unfold cl01; rw [min_eq_left ht, max_eq_right zero_le_one]

lemma continuous_cl01 : Continuous cl01 :=
  continuous_const.max (continuous_const.min continuous_id)

/-- 帐篷函数：`[0,1]` 上为 `1`，离 `[0,1]` 距离 `≥ ε` 处为 `0` -/
noncomputable def tent (ε t : ℝ) : ℝ := max 0 (1 - max 0 (max (-t) (t - 1)) / ε)

lemma continuous_tent (ε : ℝ) : Continuous (tent ε) :=
  continuous_const.max (continuous_const.sub
    ((continuous_const.max (continuous_neg.max (continuous_id.sub continuous_const))).div_const ε))

lemma tent_nonneg (ε t : ℝ) : 0 ≤ tent ε t := le_max_left _ _

lemma tent_le_one {ε : ℝ} (hε : 0 < ε) (t : ℝ) : tent ε t ≤ 1 := by
  unfold tent
  have : 0 ≤ max 0 (max (-t) (t - 1)) / ε := div_nonneg (le_max_left _ _) hε.le
  exact max_le zero_le_one (by linarith)

lemma tent_of_mem {ε t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : tent ε t = 1 := by
  unfold tent
  have h : max (-t) (t - 1) ≤ 0 := max_le (by linarith [ht.1]) (by linarith [ht.2])
  rw [max_eq_left h]
  simp

lemma tent_of_le {ε t : ℝ} (hε : 0 < ε) (ht : t ≤ -ε) : tent ε t = 0 := by
  unfold tent
  have h1 : ε ≤ max 0 (max (-t) (t - 1)) :=
    le_trans (by linarith) (le_trans (le_max_left (-t) (t - 1)) (le_max_right 0 _))
  have : 1 ≤ max 0 (max (-t) (t - 1)) / ε := (one_le_div hε).2 h1
  exact max_eq_left (by linarith)

lemma tent_of_ge {ε t : ℝ} (hε : 0 < ε) (ht : 1 + ε ≤ t) : tent ε t = 0 := by
  unfold tent
  have h1 : ε ≤ max 0 (max (-t) (t - 1)) :=
    le_trans (by linarith) (le_trans (le_max_right (-t) (t - 1)) (le_max_right 0 _))
  have : 1 ≤ max 0 (max (-t) (t - 1)) / ε := (one_le_div hε).2 h1
  exact max_eq_left (by linarith)

/-- **延拓引理**：`P` 在 `[0,1]` 上连续，在 `(0,1)` 内以 `F` 为导数，`F` 在 `[0,1]` 上连续，
`|P| ≥ 2β`。则有 `Pe`、`Pe1`：`[0,1]` 上 `Pe = P`、`Pe1 = F`，`Pe' = Pe1` 处处成立，
`Pe1` 连续，且处处 `|Pe| ≥ β`。 -/
theorem ext_C1 {P F : ℝ → ℂ} {β : ℝ} (hβ : 0 < β) (hPc : ContinuousOn P (Icc 0 1))
    (hFc : ContinuousOn F (Icc 0 1)) (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt P (F t) t)
    (hlow : ∀ t ∈ Icc (0:ℝ) 1, 2 * β ≤ ‖P t‖) :
    ∃ Pe Pe1 : ℝ → ℂ, (∀ t ∈ Icc (0:ℝ) 1, Pe t = P t ∧ Pe1 t = F t) ∧
      (∀ t, HasDerivAt Pe (Pe1 t) t) ∧ Continuous Pe1 ∧ ∀ t, β ≤ ‖Pe t‖ := by
  set ε : ℝ := β / (‖F 0‖ + ‖F 1‖ + 1) with hεdef
  have hden : 0 < ‖F 0‖ + ‖F 1‖ + 1 := by positivity
  have hε : 0 < ε := div_pos hβ hden
  have hε0 : ‖F 0‖ * ε ≤ β := by
    rw [hεdef, mul_div_assoc', div_le_iff₀ hden]
    nlinarith [mul_nonneg hβ.le (norm_nonneg (F 1)), norm_nonneg (F 0)]
  have hε1 : ‖F 1‖ * ε ≤ β := by
    rw [hεdef, mul_div_assoc', div_le_iff₀ hden]
    nlinarith [mul_nonneg hβ.le (norm_nonneg (F 0)), norm_nonneg (F 1)]
  set G : ℝ → ℂ := fun t => F (cl01 t) * ((tent ε t : ℝ) : ℂ) with hGdef
  have hGc : Continuous G :=
    (hFc.comp_continuous continuous_cl01 cl01_mem).mul (continuous_ofReal.comp (continuous_tent ε))
  have hG01 : ∀ t ∈ Icc (0:ℝ) 1, G t = F t := fun t ht => by
    simp only [hGdef, cl01_of_mem ht, tent_of_mem ht, Complex.ofReal_one, mul_one]
  have hGint : ∀ a b : ℝ, IntervalIntegrable G volume a b := fun a b => hGc.intervalIntegrable a b
  have hGb : ∀ u, ‖G u‖ ≤ ‖F (cl01 u)‖ := fun u => by
    simp only [hGdef, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (tent_nonneg ε u)]
    exact mul_le_of_le_one_right (norm_nonneg _) (tent_le_one hε u)
  set Pe : ℝ → ℂ := fun t => P 0 + ∫ u in (0:ℝ)..t, G u with hPedef
  have hPe01 : ∀ t ∈ Icc (0:ℝ) 1, Pe t = P t := fun t ht => by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hPc.mono (Icc_subset_Icc le_rfl ht.2))
      (fun x hx => by
        rw [hG01 x ⟨hx.1.le, hx.2.le.trans ht.2⟩]
        exact hd x ⟨hx.1, hx.2.trans_le ht.2⟩) (hGint 0 t)
    simp only [hPedef, h]
    ring
  refine ⟨Pe, G, fun t ht => ⟨hPe01 t ht, hG01 t ht⟩, fun t => ?_, hGc, fun t => ?_⟩
  · exact ((hGc.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add (P 0)
  · rcases lt_or_ge t 0 with ht | ht
    · -- `t < 0`
      have hI : ‖∫ u in (0:ℝ)..t, G u‖ ≤ ‖F 0‖ * ε := by
        set s := max t (-ε) with hs
        have hs0 : s ≤ 0 := max_le ht.le (by linarith)
        have hsplit : ∫ u in (0:ℝ)..t, G u = (∫ u in (0:ℝ)..s, G u) + ∫ u in s..t, G u :=
          (intervalIntegral.integral_add_adjacent_intervals (hGint 0 s) (hGint s t)).symm
        have hzero : ∫ u in s..t, G u = 0 := by
          rcases le_total (-ε) t with h | h
          · rw [show s = t from max_eq_left h, intervalIntegral.integral_same]
          · rw [show s = -ε from max_eq_right h]
            refine (intervalIntegral.integral_congr (g := fun _ => (0:ℂ)) fun u hu => ?_).trans (by simp)
            have hu' : u ≤ -ε := by
              rw [uIcc_of_ge h] at hu
              exact hu.2
            simp only [hGdef, tent_of_le hε hu', Complex.ofReal_zero, mul_zero]
        rw [hsplit, hzero, add_zero]
        have hb : ∀ u ∈ uIoc (0:ℝ) s, ‖G u‖ ≤ ‖F 0‖ := fun u hu => by
          have hu0 : u ≤ 0 := by
            rw [uIoc_of_ge hs0] at hu
            exact hu.2
          have := hGb u
          rwa [cl01_of_nonpos hu0] at this
        refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
        have : |s - 0| ≤ ε := by
          rw [sub_zero, abs_le]
          constructor
          · exact le_max_right _ _
          · linarith
        exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
      have h0 := hlow 0 ⟨le_rfl, zero_le_one⟩
      have htri : ‖P 0‖ ≤ ‖Pe t‖ + ‖∫ u in (0:ℝ)..t, G u‖ := by
        have : P 0 = Pe t - ∫ u in (0:ℝ)..t, G u := by simp only [hPedef]; ring
        rw [this]
        exact norm_sub_le _ _
      linarith
    · rcases le_or_gt t 1 with ht1 | ht1
      · have := hlow t ⟨ht, ht1⟩
        rw [hPe01 t ⟨ht, ht1⟩]
        linarith
      · -- `t > 1`
        have hI : ‖∫ u in (1:ℝ)..t, G u‖ ≤ ‖F 1‖ * ε := by
          set s := min t (1 + ε) with hs
          have hs1 : 1 ≤ s := le_min ht1.le (by linarith)
          have hsplit : ∫ u in (1:ℝ)..t, G u = (∫ u in (1:ℝ)..s, G u) + ∫ u in s..t, G u :=
            (intervalIntegral.integral_add_adjacent_intervals (hGint 1 s) (hGint s t)).symm
          have hzero : ∫ u in s..t, G u = 0 := by
            rcases le_total t (1 + ε) with h | h
            · rw [show s = t from min_eq_left h, intervalIntegral.integral_same]
            · rw [show s = 1 + ε from min_eq_right h]
              refine (intervalIntegral.integral_congr (g := fun _ => (0:ℂ)) fun u hu => ?_).trans (by simp)
              have hu' : 1 + ε ≤ u := by
                rw [uIcc_of_le h] at hu
                exact hu.1
              simp only [hGdef, tent_of_ge hε hu', Complex.ofReal_zero, mul_zero]
          rw [hsplit, hzero, add_zero]
          have hb : ∀ u ∈ uIoc (1:ℝ) s, ‖G u‖ ≤ ‖F 1‖ := fun u hu => by
            have hu1 : 1 ≤ u := by
              rw [uIoc_of_le hs1] at hu
              exact hu.1.le
            have := hGb u
            rwa [cl01_of_ge hu1] at this
          refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
          have : |s - 1| ≤ ε := by
            rw [abs_le]
            constructor
            · linarith
            · have := min_le_right t (1 + ε)
              linarith
          exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
        have h1 := hlow 1 ⟨zero_le_one, le_rfl⟩
        have hP1 : Pe t = P 1 + ∫ u in (1:ℝ)..t, G u := by
          have e1 := hPe01 1 ⟨zero_le_one, le_rfl⟩
          simp only [hPedef] at e1 ⊢
          rw [← intervalIntegral.integral_add_adjacent_intervals (hGint 0 1) (hGint 1 t), ← e1]
          ring
        have htri : ‖P 1‖ ≤ ‖Pe t‖ + ‖∫ u in (1:ℝ)..t, G u‖ := by
          have : P 1 = Pe t - ∫ u in (1:ℝ)..t, G u := by rw [hP1]; ring
          rw [this]
          exact norm_sub_le _ _
        linarith

end PaperVerify.IM1

#print axioms PaperVerify.IM1.ext_C1
