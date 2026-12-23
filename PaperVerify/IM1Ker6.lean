import PaperVerify.IM1Ucont

/-!
# lem:kernels(iii) 的核心：相位扰动下的振荡积分

* `ibp_osc`：`∫ₐˣ e^Φ φH = [e^Φ H]ₐˣ − ∫ₐˣ e^Φ H'`，`Φ' = φ`，
  故 `‖·‖ ≤ c₁·2h₀ + c₁h₁(x − a)`；
* `osc_pert`：`Φ(u) = ck∫ₜᵘP`，`Δ(u) = ck∫ₜᵘE`（`|c| = 1`，`|P| ≥ β`，`|P'| ≤ c₂`，
  `|E| ≤ η`，`1 ≤ |k|`，`|k|η ≤ 1`），则
  `‖∫ₜˣ e^Φ(e^Δ − 1)‖ ≤ c₁·2eη/β + c₁(eη/β + eηc₂/β²)`。
  论文中写作 `F = e^Δ − 1`，`F/A'` 与 `(F/A')'` 为 `O(K^{2−s})`。
-/

open Complex Set MeasureTheory intervalIntegral Filter Topology
open PaperVerify.Chen
open scoped Real

namespace PaperVerify.IM1

lemma ibp_osc {Φ φ H H' : ℝ → ℂ} {a x c1 h0 h1 : ℝ} (hax : a ≤ x)
    (hΦc : ContinuousOn Φ (Icc a x)) (hΦd : ∀ u ∈ Ioo a x, HasDerivAt Φ (φ u) u)
    (hφc : ContinuousOn φ (Icc a x))
    (hHc : ContinuousOn H (Icc a x)) (hHd : ∀ u ∈ Ioo a x, HasDerivAt H (H' u) u)
    (hH'c : ContinuousOn H' (Icc a x))
    (hE : ∀ u ∈ Icc a x, ‖cexp (Φ u)‖ ≤ c1) (hH : ∀ u ∈ Icc a x, ‖H u‖ ≤ h0)
    (hH' : ∀ u ∈ Icc a x, ‖H' u‖ ≤ h1) :
    ‖∫ u in a..x, cexp (Φ u) * (φ u * H u)‖ ≤ c1 * (2 * h0) + c1 * h1 * (x - a) := by
  have hEc : ContinuousOn (fun u => cexp (Φ u)) (Icc a x) := hΦc.cexp
  have hfd : ∀ u ∈ Ioo a x, HasDerivAt (fun u => cexp (Φ u) * H u)
      (cexp (Φ u) * (φ u * H u) + cexp (Φ u) * H' u) u := fun u hu => by
    have := ((hΦd u hu).cexp).mul (hHd u hu)
    convert this using 1; ring
  have hint1 : IntervalIntegrable (fun u => cexp (Φ u) * (φ u * H u)) volume a x :=
    (hEc.mul (hφc.mul hHc)).intervalIntegrable_of_Icc hax
  have hint2 : IntervalIntegrable (fun u => cexp (Φ u) * H' u) volume a x :=
    (hEc.mul hH'c).intervalIntegrable_of_Icc hax
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hax (hEc.mul hHc) hfd
    (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  have hftc' : (∫ u in a..x, cexp (Φ u) * (φ u * H u)) + (∫ u in a..x, cexp (Φ u) * H' u) =
      cexp (Φ x) * H x - cexp (Φ a) * H a := hftc
  have e : ∫ u in a..x, cexp (Φ u) * (φ u * H u) =
      (cexp (Φ x) * H x - cexp (Φ a) * H a) - ∫ u in a..x, cexp (Φ u) * H' u := by
    linear_combination hftc'
  rw [e]
  have ha : a ∈ Icc a x := ⟨le_rfl, hax⟩
  have hx : x ∈ Icc a x := ⟨hax, le_rfl⟩
  have hc1 : 0 ≤ c1 := (norm_nonneg _).trans (hE a ha)
  have b1 : ‖cexp (Φ x) * H x‖ ≤ c1 * h0 := by
    rw [norm_mul]; exact mul_le_mul (hE x hx) (hH x hx) (norm_nonneg _) hc1
  have b2 : ‖cexp (Φ a) * H a‖ ≤ c1 * h0 := by
    rw [norm_mul]; exact mul_le_mul (hE a ha) (hH a ha) (norm_nonneg _) hc1
  have b3 : ‖∫ u in a..x, cexp (Φ u) * H' u‖ ≤ c1 * h1 * (x - a) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := x) (C := c1 * h1)
      (f := fun u => cexp (Φ u) * H' u) fun u hu => by
        have hu' : u ∈ Icc a x := by
          rw [uIoc_of_le hax] at hu; exact ⟨hu.1.le, hu.2⟩
        rw [norm_mul]; exact mul_le_mul (hE u hu') (hH' u hu') (norm_nonneg _) hc1
    rwa [abs_of_nonneg (sub_nonneg.2 hax)] at this
  calc ‖(cexp (Φ x) * H x - cexp (Φ a) * H a) - ∫ u in a..x, cexp (Φ u) * H' u‖
      ≤ ‖cexp (Φ x) * H x - cexp (Φ a) * H a‖ + ‖∫ u in a..x, cexp (Φ u) * H' u‖ :=
        norm_sub_le _ _
    _ ≤ (c1 * h0 + c1 * h0) + c1 * h1 * (x - a) :=
        add_le_add ((norm_sub_le _ _).trans (add_le_add b1 b2)) b3
    _ = _ := by ring

lemma ratio_le {a b c d : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (hd : 0 < d) (hdb : d ≤ b) :
    a / b ≤ c / d :=
  (div_le_div_of_nonneg_left ha hd hdb).trans (div_le_div_of_nonneg_right hac hd.le)

/-- 相位扰动下的振荡积分 -/
lemma osc_pert {P P' E : ℝ → ℂ} {c : ℂ} (hc : ‖c‖ = 1) {k t x c1 c2 β η : ℝ}
    (htx : t ≤ x) (hx1 : x - t ≤ 1)
    (hPc : Continuous P) (hPd : ∀ u ∈ Ioo t x, HasDerivAt P (P' u) u)
    (hP'c : ContinuousOn P' (Icc t x)) (hEc : Continuous E)
    (hβ : 0 < β) (hre : ∀ u ∈ Icc t x, β ≤ ‖P u‖) (hP' : ∀ u ∈ Icc t x, ‖P' u‖ ≤ c2)
    (hη : ∀ u ∈ Icc t x, ‖E u‖ ≤ η) (hk1 : 1 ≤ |k|) (hkη : |k| * η ≤ 1)
    (hosc : ∀ u ∈ Icc t x, ‖cexp (c * k * ∫ τ in t..u, P τ)‖ ≤ c1) :
    ‖∫ u in t..x, cexp (c * k * ∫ τ in t..u, P τ) * (cexp (c * k * ∫ τ in t..u, E τ) - 1)‖ ≤
      c1 * (2 * (Real.exp 1 * η / β)) +
        c1 * (Real.exp 1 * η / β + Real.exp 1 * η * c2 / β ^ 2) := by
  have ht0 : t ∈ Icc t x := ⟨le_rfl, htx⟩
  have hk0 : k ≠ 0 := by intro h; rw [h, abs_zero] at hk1; linarith
  have hkpos : 0 < |k| := abs_pos.2 hk0
  have hc0 : c ≠ 0 := by intro h; rw [h, norm_zero] at hc; exact zero_ne_one hc
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη t ht0)
  have hc2 : 0 ≤ c2 := (norm_nonneg _).trans (hP' t ht0)
  have hc1 : 0 ≤ c1 := (norm_nonneg _).trans (hosc t ht0)
  set ck : ℂ := c * k with hck
  have hckn : ‖ck‖ = |k| := by
    rw [hck, norm_mul, hc, one_mul, Complex.norm_real, Real.norm_eq_abs]
  set Φ : ℝ → ℂ := fun u => ck * ∫ τ in t..u, P τ with hΦ
  set D : ℝ → ℂ := fun u => ck * ∫ τ in t..u, E τ with hD
  set G : ℝ → ℂ := fun u => cexp (D u) - 1 with hG
  set G' : ℝ → ℂ := fun u => cexp (D u) * (ck * E u) with hG'
  set φ : ℝ → ℂ := fun u => ck * P u with hφ
  set φ' : ℝ → ℂ := fun u => ck * P' u with hφ'
  set H : ℝ → ℂ := fun u => G u / φ u with hH
  set H' : ℝ → ℂ := fun u => (G' u * φ u - G u * φ' u) / φ u ^ 2 with hH'
  have hΦd : ∀ u, HasDerivAt Φ (φ u) u := fun u =>
    (hPc.integral_hasStrictDerivAt t u).hasDerivAt.const_mul ck
  have hDd : ∀ u, HasDerivAt D (ck * E u) u := fun u =>
    (hEc.integral_hasStrictDerivAt t u).hasDerivAt.const_mul ck
  have hGd : ∀ u, HasDerivAt G (G' u) u := fun u => ((hDd u).cexp.sub_const 1)
  have hDc : Continuous D := continuous_iff_continuousAt.2 fun u => (hDd u).continuousAt
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun u => (hΦd u).continuousAt
  have hGc : Continuous G := hDc.cexp.sub continuous_const
  have hG'c : Continuous G' := hDc.cexp.mul (continuous_const.mul hEc)
  have hφne : ∀ u ∈ Icc t x, φ u ≠ 0 := fun u hu => by
    refine mul_ne_zero (mul_ne_zero hc0 (ofReal_ne_zero.2 hk0)) (fun h => ?_)
    have := hre u hu; rw [h, norm_zero] at this; linarith
  have hφn : ∀ u ∈ Icc t x, |k| * β ≤ ‖φ u‖ := fun u hu => by
    show |k| * β ≤ ‖ck * P u‖
    rw [norm_mul, hckn]; exact mul_le_mul_of_nonneg_left (hre u hu) (abs_nonneg k)
  have hφ'n : ∀ u ∈ Icc t x, ‖φ' u‖ ≤ |k| * c2 := fun u hu => by
    show ‖ck * P' u‖ ≤ |k| * c2
    rw [norm_mul, hckn]; exact mul_le_mul_of_nonneg_left (hP' u hu) (abs_nonneg k)
  have hφc : ContinuousOn φ (Icc t x) := (continuous_const.mul hPc).continuousOn
  have hφ'c : ContinuousOn φ' (Icc t x) := continuousOn_const.mul hP'c
  have hφd : ∀ u ∈ Ioo t x, HasDerivAt φ (φ' u) u := fun u hu => (hPd u hu).const_mul ck
  have hHd : ∀ u ∈ Ioo t x, HasDerivAt H (H' u) u := fun u hu =>
    (hGd u).div (hφd u hu) (hφne u (Ioo_subset_Icc_self hu))
  have hHc : ContinuousOn H (Icc t x) := hGc.continuousOn.div hφc hφne
  have hH'c : ContinuousOn H' (Icc t x) :=
    ((hG'c.continuousOn.mul hφc).sub (hGc.continuousOn.mul hφ'c)).div (hφc.pow 2)
      (fun u hu => pow_ne_zero 2 (hφne u hu))
  -- `D`、`G`、`G'` 的界
  have hDn : ∀ u ∈ Icc t x, ‖D u‖ ≤ |k| * η := fun u hu => by
    show ‖ck * ∫ τ in t..u, E τ‖ ≤ |k| * η
    rw [norm_mul, hckn]
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := u) (f := E)
      (C := η) fun τ hτ => by
        have := uIoc_subset_uIcc hτ
        rw [uIcc_of_le hu.1] at this
        exact hη τ ⟨this.1, this.2.trans hu.2⟩
    have hut : |u - t| ≤ 1 := by
      rw [abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2]
    exact mul_le_mul_of_nonneg_left (hI.trans (mul_le_of_le_one_right hη0 hut)) (abs_nonneg k)
  have hexp : ∀ u ∈ Icc t x, ‖cexp (D u)‖ ≤ Real.exp 1 := fun u hu => by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ((hDn u hu).trans hkη))
  set g0 := Real.exp 1 * (|k| * η) with hg0
  have hg00 : 0 ≤ g0 := mul_nonneg (Real.exp_pos 1).le (mul_nonneg (abs_nonneg k) hη0)
  have hGn : ∀ u ∈ Icc t x, ‖G u‖ ≤ g0 := fun u hu => by
    refine (norm_cexp_sub_one_le (D u)).trans ?_
    rw [hg0, mul_comm (Real.exp 1)]
    exact mul_le_mul (hDn u hu) (Real.exp_le_exp.2 ((hDn u hu).trans hkη)) (Real.exp_pos _).le
      (mul_nonneg (abs_nonneg k) hη0)
  have hG'n : ∀ u ∈ Icc t x, ‖G' u‖ ≤ g0 := fun u hu => by
    show ‖cexp (D u) * (ck * E u)‖ ≤ g0
    rw [norm_mul, norm_mul, hckn]
    exact mul_le_mul (hexp u hu) (mul_le_mul_of_nonneg_left (hη u hu) (abs_nonneg k))
      (mul_nonneg (abs_nonneg k) (norm_nonneg _)) (Real.exp_pos 1).le
  have hkβ : 0 < |k| * β := mul_pos hkpos hβ
  -- `H`、`H'` 的界
  have hHn : ∀ u ∈ Icc t x, ‖H u‖ ≤ Real.exp 1 * η / β := fun u hu => by
    show ‖G u / φ u‖ ≤ _
    rw [norm_div]
    refine (ratio_le (norm_nonneg _) (hGn u hu) hkβ (hφn u hu)).trans (le_of_eq ?_)
    rw [hg0]; first | (field_simp; ring) | field_simp
  have hH'n : ∀ u ∈ Icc t x, ‖H' u‖ ≤
      Real.exp 1 * η / β + Real.exp 1 * η * c2 / β ^ 2 := fun u hu => by
    have hA : 0 < ‖φ u‖ := hkβ.trans_le (hφn u hu)
    have n1 : ‖H' u‖ ≤ ‖G' u‖ / ‖φ u‖ + ‖G u‖ * ‖φ' u‖ / ‖φ u‖ ^ 2 := by
      show ‖(G' u * φ u - G u * φ' u) / φ u ^ 2‖ ≤ _
      rw [norm_div, norm_pow]
      calc ‖G' u * φ u - G u * φ' u‖ / ‖φ u‖ ^ 2
          ≤ (‖G' u‖ * ‖φ u‖ + ‖G u‖ * ‖φ' u‖) / ‖φ u‖ ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
            refine (norm_sub_le _ _).trans ?_
            exact add_le_add (le_of_eq (norm_mul _ _)) (le_of_eq (norm_mul _ _))
        _ = _ := by first | (field_simp; ring) | field_simp
    have n2 : ‖G' u‖ / ‖φ u‖ ≤ g0 / (|k| * β) :=
      ratio_le (norm_nonneg _) (hG'n u hu) hkβ (hφn u hu)
    have n3 : ‖G u‖ * ‖φ' u‖ / ‖φ u‖ ^ 2 ≤ g0 * (|k| * c2) / (|k| * β) ^ 2 :=
      ratio_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul (hGn u hu) (hφ'n u hu) (norm_nonneg _) hg00) (pow_pos hkβ 2)
        (pow_le_pow_left₀ hkβ.le (hφn u hu) 2)
    have e2 : g0 / (|k| * β) = Real.exp 1 * η / β := by rw [hg0]; first | (field_simp; ring) | field_simp
    have e3 : g0 * (|k| * c2) / (|k| * β) ^ 2 = Real.exp 1 * η * c2 / β ^ 2 := by
      rw [hg0]; first | (field_simp; ring) | field_simp
    linarith
  -- 换成 `e^Φ φ H` 并用 `ibp_osc`
  have e : ∫ u in t..x, cexp (c * k * ∫ τ in t..u, P τ) * (cexp (c * k * ∫ τ in t..u, E τ) - 1) =
      ∫ u in t..x, cexp (Φ u) * (φ u * H u) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le htx] at hu
    have hne := hφne u hu
    show cexp (ck * ∫ τ in t..u, P τ) * (cexp (ck * ∫ τ in t..u, E τ) - 1) =
      cexp (ck * ∫ τ in t..u, P τ) * (φ u * ((cexp (ck * ∫ τ in t..u, E τ) - 1) / φ u))
    rw [mul_div_cancel₀ _ hne]
  rw [e]
  have hb := ibp_osc htx hΦc.continuousOn (fun u _ => hΦd u) hφc hHc hHd hH'c hosc hHn hH'n
  have hh1 : 0 ≤ Real.exp 1 * η / β + Real.exp 1 * η * c2 / β ^ 2 := by positivity
  refine hb.trans ?_
  have : c1 * (Real.exp 1 * η / β + Real.exp 1 * η * c2 / β ^ 2) * (x - t) ≤
      c1 * (Real.exp 1 * η / β + Real.exp 1 * η * c2 / β ^ 2) :=
    mul_le_of_le_one_right (mul_nonneg hc1 hh1) hx1
  linarith

end PaperVerify.IM1

#print axioms PaperVerify.IM1.osc_pert
