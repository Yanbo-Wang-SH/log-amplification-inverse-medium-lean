import PaperVerify.IM1Inter5
import PaperVerify.IM1Lower3
import PaperVerify.IM1Lower4

/-!
# lem:intermediate(iii)：`|ℓ| ≤ (2/π)δ log min(K,L) + Cδ`

证明框架同 (ii)（`ell_intermediate`）：内段用局部围道估计；外段改用更精细的
`|γ(k)| ≤ δ(1/2 + C|k|^{−m})`（`gam_sharp`，由 prop:chen(d) 在 x = 0：`|d − 1| ≤ C|k|^{−m}`），
于是外段 `≤ (δ/2)log(K/R₀) + Cδ`（每侧），合起来首项为 `δ log min(K, L)`。
这里 `ℓ` 不含因子 `2/π`（`ℓ_论文 = (2/π)·`本文件的量），故论文的首项常数为 `2/π`。
-/

open Complex Set MeasureTheory intervalIntegral
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen PaperVerify.Chen.Obs
open scoped Real

namespace PaperVerify.IM1

variable {M Mt : Med} {μ Q : ℝ}

/-- 外段：`‖g(k)‖ ≤ α/k + β/k²` ⇒ `‖∫_r^K g‖ ≤ α log(K/r) + β` -/
lemma outer_bound2 {g : ℝ → ℂ} {α β r K : ℝ} (hr : 1 ≤ r) (hrK : r ≤ K) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hb : ∀ k ∈ Icc r K, ‖g k‖ ≤ α * (1 / k) + β * (k ^ 2)⁻¹) :
    ‖∫ k in r..K, g k‖ ≤ α * Real.log (K / r) + β := by
  have h0 : (0:ℝ) ∉ uIcc r K := by
    rw [uIcc_of_le hrK]; intro h; linarith [h.1]
  have hne : ∀ k ∈ uIcc r K, k ≠ 0 := fun k hk h => h0 (h ▸ hk)
  have hc1 : ContinuousOn (fun k : ℝ => α * (1 / k)) (uIcc r K) :=
    continuousOn_const.mul (continuousOn_const.div continuousOn_id hne)
  have hc2 : ContinuousOn (fun k : ℝ => β * (k ^ 2)⁻¹) (uIcc r K) :=
    continuousOn_const.mul ((continuousOn_id.pow 2).inv₀ fun k hk => pow_ne_zero 2 (hne k hk))
  refine (intervalIntegral.norm_integral_le_of_norm_le hrK
    (Filter.Eventually.of_forall fun k hk => hb k ⟨hk.1.le, hk.2⟩)
    (hc1.add hc2).intervalIntegrable).trans ?_
  rw [intervalIntegral.integral_add hc1.intervalIntegrable hc2.intervalIntegrable,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_one_div h0]
  have hI : ∫ k in r..K, (k ^ 2)⁻¹ ≤ 1 := by
    have h1 := integral_inv_sq (le_trans hr hrK)
    have h2 := integral_inv_sq hr
    have hci : ContinuousOn (fun k : ℝ => (k ^ 2)⁻¹) (uIcc 1 K) :=
      (continuousOn_id.pow 2).inv₀ fun k hk => by
        rw [uIcc_of_le (le_trans hr hrK)] at hk
        exact pow_ne_zero 2 (ne_of_gt (show (0:ℝ) < id k by simp only [id]; linarith [hk.1]))
    have hci' : ContinuousOn (fun k : ℝ => (k ^ 2)⁻¹) (uIcc 1 r) :=
      (continuousOn_id.pow 2).inv₀ fun k hk => by
        rw [uIcc_of_le hr] at hk
        exact pow_ne_zero 2 (ne_of_gt (show (0:ℝ) < id k by simp only [id]; linarith [hk.1]))
    have e := intervalIntegral.integral_interval_sub_left (μ := volume) hci.intervalIntegrable
      hci'.intervalIntegrable
    rw [← e, h1, h2]
    have : 0 < 1 / K := by apply div_pos one_pos; linarith
    have : 1 / r ≤ 1 := by rw [div_le_one (by linarith)]; exact hr
    linarith
  have := mul_le_mul_of_nonneg_left hI hβ
  linarith

/-- 带上精确首项的 `γ` 界：`|γ(k)| ≤ δ(1/2 + C₁u)`，`u = c/|k|^m` -/
lemma gam_sharp_aux {D Dt : ℂ} {δ u b0 : ℝ} (hb0 : 0 < b0) (hu : 0 ≤ u)
    (hδ : ‖D - Dt‖ ≤ δ) (h1 : ‖D - 1‖ ≤ u) (h2 : ‖Dt - 1‖ ≤ u) (hden : 2 * b0 ≤ ‖D + Dt‖) :
    ‖(D - Dt) / (D + Dt)‖ ≤ δ * (1 / 2 + (1 + 1 / b0) * u) := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have hpos : 0 < ‖D + Dt‖ := lt_of_lt_of_le (by positivity) hden
  have hlow : 2 - 2 * u ≤ ‖D + Dt‖ := by
    have e : (2:ℂ) = (D + Dt) - ((D - 1) + (Dt - 1)) := by ring
    have h := norm_sub_le (D + Dt) ((D - 1) + (Dt - 1))
    rw [← e] at h
    have h2' : ‖(2:ℂ)‖ = 2 := by simp
    have h3 := norm_add_le (D - 1) (Dt - 1)
    linarith
  have hinv : 1 / ‖D + Dt‖ ≤ 1 / 2 + (1 + 1 / b0) * u := by
    have hb1 : 0 ≤ 1 / b0 * u := mul_nonneg (by positivity) hu
    by_cases h2u : 2 * u ≤ 1
    · have hp2 : 0 < 2 - 2 * u := by linarith
      have hA : 1 / ‖D + Dt‖ ≤ 1 / (2 - 2 * u) := one_div_le_one_div_of_le hp2 hlow
      have hB : 1 / (2 - 2 * u) ≤ 1 / 2 + u := by
        rw [div_le_iff₀ hp2]; nlinarith
      nlinarith
    · push_neg at h2u
      have hA : 1 / ‖D + Dt‖ ≤ 1 / (2 * b0) := one_div_le_one_div_of_le (by positivity) hden
      have hB : 1 / (2 * b0) ≤ 1 / b0 * u := by
        rw [div_le_iff₀ (by positivity)]
        have : 1 / b0 * u * (2 * b0) = 2 * u := by first | (field_simp; ring) | field_simp
        rw [this]; linarith
      nlinarith
  rw [norm_div, div_eq_mul_one_div]
  calc ‖D - Dt‖ * (1 / ‖D + Dt‖) ≤ δ * (1 / ‖D + Dt‖) :=
        mul_le_mul_of_nonneg_right hδ (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hinv hδ0

/-- lem:intermediate(iii) 的常数 -/
noncomputable def Cell3 (μ Q R : ℝ) (s : ℕ) (Kd : ℝ) (m : ℕ) : ℝ :=
  π * (4 / 3) ^ (s + 1) * Real.exp 1 / (μ / Med.Ebar μ Q) +
    Real.log (4 * (1 + Real.log (max 1 (C2Q μ Q R s)))) +
    2 * (1 + 1 / (μ / Med.Ebar μ Q)) * Decay.Cdec μ Q Kd m

/-- **lem:intermediate(iii)**：`|∫_{1≤|k|≤K} γ(k)/k dk| ≤ δ log min(K, L) + Cδ` -/
theorem ell_iii (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q) {s : ℕ} {R K δ : ℝ}
    (hqs : ContDiff ℝ s M.q) (hR : ∀ x, |iteratedDeriv s M.q x| ≤ R)
    (hqts : ContDiff ℝ s Mt.q) (hRt : ∀ x, |iteratedDeriv s Mt.q x| ≤ R)
    {m : ℕ} {Kd : ℝ} (hq : ContDiff ℝ (m + 1) M.q) (hKd : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ Kd)
    (hqt : ContDiff ℝ (m + 1) Mt.q) (hKdt : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i Mt.q x| ≤ Kd)
    (hm : 1 ≤ m)
    (hK : 2 ≤ K) (hδ0 : 0 < δ) (hδ : ∀ x : ℝ, |x| ≤ K → ‖pz M.q x 0 - pz Mt.q x 0‖ ≤ δ) :
    ‖(∫ k in -K..(-1), gam M Mt k / k) + ∫ k in (1:ℝ)..K, gam M Mt k / k‖ ≤
      δ * Real.log (min K (Lamp s K δ)) + Cell3 μ Q R s Kd m * δ := by
  obtain ⟨hden, hγd, hγc, hγB⟩ := gam_props hZ hZt
  have hμ := hZ.hμ
  have hE : 0 < Med.Ebar μ Q := by unfold Med.Ebar; positivity
  have hKp : 0 < K := by linarith
  set b0 := μ / Med.Ebar μ Q with hb0
  have hb0p : 0 < b0 := by positivity
  set a := δ / (2 * b0) with ha
  have hap : 0 < a := by positivity
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR 0)
  have hCz : 0 < Cz μ Q R s := by unfold Cz; positivity
  have hCg : 0 < Cgam μ Q R s := by unfold Cgam; positivity
  set bnd := 2 ^ (s + 1) * Cgam μ Q R s / K ^ s with hbnd
  have hbndp : 0 < bnd := by positivity
  set Λ := Real.log (max 1 (bnd / a)) with hΛ
  have hΛ0 : 0 ≤ Λ := Real.log_nonneg (le_max_left _ _)
  set Λ1 := max 1 Λ with hΛ1
  have hΛ11 : 1 ≤ Λ1 := le_max_left _ _
  set R0 := K / (4 * Λ1) with hR0def
  have hR0p : 0 < R0 := by positivity
  have hR0K : R0 ≤ K / 2 := by
    rw [hR0def, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set η := (4 / 3) ^ (s + 1) * a * Real.exp 1 with hη
  -- 内段的界
  have hin : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ ≤ R0 → ‖gam M Mt z‖ ≤ η := by
    intro z hz hzR
    have h := gamma_near hZ hZt hqs hR hqts hRt hKp hδ0 hδ hz (hzR.trans hR0K)
    refine h.trans ?_
    rw [← hb0, ← ha, ← hbnd]
    have hexp : 4 * ‖z‖ / K ≤ 1 / Λ1 := by
      rw [div_le_div_iff₀ hKp (by positivity)]
      have : ‖z‖ * (4 * Λ1) ≤ K := by
        have := hzR; rw [hR0def, le_div_iff₀ (by positivity)] at this; exact this
      linarith
    have h1 : max 1 (bnd / a) ^ (4 * ‖z‖ / K) ≤ max 1 (bnd / a) ^ (1 / Λ1) :=
      Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hexp
    have h2 : max 1 (bnd / a) ^ (1 / Λ1) ≤ Real.exp 1 := by
      rw [Real.rpow_def_of_pos (by positivity), Real.exp_le_exp, ← hΛ]
      rw [mul_one_div, div_le_one (by positivity)]
      exact le_max_right _ _
    rw [hη]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
  -- 实轴上的界
  have hreal : ∀ x : ℝ, |x| ≤ K → ‖gam M Mt x‖ ≤ a := by
    intro x hx
    rw [gam, norm_div, div_le_iff₀ (lt_of_lt_of_le (by positivity) (hden _ (by simp)))]
    calc ‖pz M.q (x : ℂ) 0 - pz Mt.q (x : ℂ) 0‖ ≤ δ := hδ x hx
      _ = a * (2 * b0) := by rw [ha]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hden _ (by simp)) hap.le
  have hγr : Continuous fun k : ℝ => gam M Mt k :=
    hγc.comp_continuous continuous_ofReal fun k => by show (0:ℝ) ≤ ((k : ℂ)).im; simp
  have hint : ∀ u v : ℝ, (0:ℝ) ∉ uIcc u v → IntervalIntegrable (fun k : ℝ => gam M Mt k / k) volume u v :=
    fun u v h => ContinuousOn.intervalIntegrable (hγr.continuousOn.div continuous_ofReal.continuousOn
      fun k hk => by
        rw [Complex.ofReal_ne_zero]; intro h0; rw [h0] at hk; exact h hk)
  -- 精细的实轴界
  set cd := Decay.Cdec μ Q Kd m with hcd
  have hcd0 : 0 ≤ cd := Cdec_nonneg hZ hq hKd
  have hC10 : 0 ≤ 1 + 1 / b0 := by positivity
  have hsharp : ∀ k : ℝ, 1 ≤ |k| → |k| ≤ K → ‖gam M Mt k‖ ≤ δ * (1 / 2 + (1 + 1 / b0) * (cd / |k| ^ m)) := by
    intro k hk1 hkK
    unfold gam
    exact gam_sharp_aux hb0p (div_nonneg hcd0 (pow_nonneg (abs_nonneg k) _)) (hδ k hkK)
      (d_sub_one_real hZ hq hKd hm hk1) (d_sub_one_real hZt hqt hKdt hm hk1) (hden _ (by simp))
  have hpt : ∀ k : ℝ, 1 ≤ |k| → |k| ≤ K →
      ‖gam M Mt k‖ / |k| ≤ δ / 2 * (1 / |k|) + δ * (1 + 1 / b0) * cd * (|k| ^ 2)⁻¹ := by
    intro k hk1 hkK
    have hk0 : 0 < |k| := by linarith
    have hkm : |k| ≤ |k| ^ m := by
      calc |k| = |k| ^ 1 := (pow_one _).symm
        _ ≤ |k| ^ m := pow_le_pow_right₀ hk1 hm
    have h1 : cd / |k| ^ m ≤ cd / |k| := div_le_div_of_nonneg_left hcd0 hk0 hkm
    have h2 : ‖gam M Mt k‖ ≤ δ * (1 / 2 + (1 + 1 / b0) * (cd / |k|)) :=
      (hsharp k hk1 hkK).trans (mul_le_mul_of_nonneg_left (by nlinarith) hδ0.le)
    calc ‖gam M Mt k‖ / |k| ≤ δ * (1 / 2 + (1 + 1 / b0) * (cd / |k|)) / |k| :=
          div_le_div_of_nonneg_right h2 hk0.le
      _ = _ := by first | (field_simp; ring) | field_simp
  -- 外段
  have hout : ∀ r, 1 ≤ r → r ≤ K →
      ‖∫ k in r..K, gam M Mt k / k‖ ≤ δ / 2 * Real.log (K / r) + δ * (1 + 1 / b0) * cd ∧
      ‖∫ k in -K..(-r), gam M Mt k / k‖ ≤ δ / 2 * Real.log (K / r) + δ * (1 + 1 / b0) * cd := by
    intro r hr hrK
    have hα : 0 ≤ δ / 2 := by positivity
    have hβ : 0 ≤ δ * (1 + 1 / b0) * cd := by positivity
    constructor
    · refine outer_bound2 hr hrK hα hβ fun k hk => ?_
      have hk0 : 0 < k := by linarith [hk.1]
      have hk1 : 1 ≤ |k| := by rw [abs_of_pos hk0]; linarith [hk.1]
      have hkK : |k| ≤ K := by rw [abs_of_pos hk0]; exact hk.2
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk0]
      have := hpt k hk1 hkK
      rwa [abs_of_pos hk0, ← sq_abs, abs_of_pos hk0] at this
    · have e := intervalIntegral.integral_comp_neg (a := r) (b := K) (fun k : ℝ => gam M Mt k / k)
      rw [← e]
      refine outer_bound2 hr hrK hα hβ fun k hk => ?_
      have hk0 : 0 < k := by linarith [hk.1]
      have hk1 : 1 ≤ |-k| := by rw [abs_neg, abs_of_pos hk0]; linarith [hk.1]
      have hkK : |-k| ≤ K := by rw [abs_neg, abs_of_pos hk0]; exact hk.2
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hk0]
      have := hpt (-k) hk1 hkK
      rwa [abs_neg, abs_of_pos hk0, ← sq_abs, abs_of_pos hk0] at this
  -- `|ℓ| ≤ 2πη + δ log min(K, 4Λ₁) + 2δC₁c_d`
  have hmain : ‖(∫ k in -K..(-1), gam M Mt k / k) + ∫ k in (1:ℝ)..K, gam M Mt k / k‖ ≤
      2 * π * η + δ * Real.log (min K (4 * Λ1)) + 2 * (δ * (1 + 1 / b0) * cd) := by
    rcases le_or_gt 1 R0 with h1 | h1
    · have hsplit1 : ∫ k in -K..(-1), gam M Mt k / k =
          (∫ k in -K..(-R0), gam M Mt k / k) + ∫ k in -R0..(-1), gam M Mt k / k :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hint _ _ (by rw [uIcc_of_le (by linarith)]; intro h; linarith [h.2]))
          (hint _ _ (by rw [uIcc_of_le (by linarith)]; intro h; linarith [h.2]))).symm
      have hsplit2 : ∫ k in (1:ℝ)..K, gam M Mt k / k =
          (∫ k in (1:ℝ)..R0, gam M Mt k / k) + ∫ k in R0..K, gam M Mt k / k :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hint _ _ (by rw [uIcc_of_le h1]; intro h; linarith [h.1]))
          (hint _ _ (by rw [uIcc_of_le (by linarith)]; intro h; linarith [h.1]))).symm
      have hc := contour_bound_loc h1 hγd hγc hin
      have ho := hout R0 h1 (by linarith)
      have hKR : K / R0 = min K (4 * Λ1) := by
        rw [hR0def, div_div_eq_mul_div, mul_div_cancel_left₀ _ hKp.ne']
        rw [min_eq_right]
        have := h1; rw [hR0def, le_div_iff₀ (by positivity), one_mul] at this; exact this
      rw [hKR] at ho
      rw [hsplit1, hsplit2]
      have e : (∫ k in -K..(-R0), gam M Mt k / k) + (∫ k in -R0..(-1), gam M Mt k / k) +
          ((∫ k in (1:ℝ)..R0, gam M Mt k / k) + ∫ k in R0..K, gam M Mt k / k) =
          ((∫ k in -R0..(-1), gam M Mt k / k) + ∫ k in (1:ℝ)..R0, gam M Mt k / k) +
          (∫ k in -K..(-R0), gam M Mt k / k) + ∫ k in R0..K, gam M Mt k / k := by ring
      rw [e]
      have n1 := norm_add_le ((∫ k in -R0..(-1), gam M Mt k / k) + (∫ k in (1:ℝ)..R0, gam M Mt k / k) +
        (∫ k in -K..(-R0), gam M Mt k / k)) (∫ k in R0..K, gam M Mt k / k)
      have n2 := norm_add_le ((∫ k in -R0..(-1), gam M Mt k / k) + (∫ k in (1:ℝ)..R0, gam M Mt k / k))
        (∫ k in -K..(-R0), gam M Mt k / k)
      linarith [ho.1, ho.2, hc]
    · have ho := hout 1 le_rfl (by linarith)
      have hKm : min K (4 * Λ1) = K := by
        rw [min_eq_left]
        have := h1; rw [hR0def, div_lt_iff₀ (by positivity), one_mul] at this; exact this.le
      rw [hKm]
      rw [div_one] at ho
      have hη0 : 0 ≤ 2 * π * η := by positivity
      refine (norm_add_le _ _).trans ?_
      linarith [ho.1, ho.2]
  -- `Λ ≤ c₂ + (L − 1)`
  have hbnda : bnd / a = C2Q μ Q R s * (1 / (δ * K ^ s)) := by
    rw [hbnd, ha, C2Q, ← hb0]
    field_simp
  set c2 := Real.log (max 1 (C2Q μ Q R s)) with hc2
  have hc20 : 0 ≤ c2 := Real.log_nonneg (le_max_left _ _)
  have hC2 : 0 < C2Q μ Q R s := by unfold C2Q; positivity
  have hLam : Λ ≤ c2 + (Lamp s K δ - 1) := by
    rw [hΛ, hbnda, Lamp]
    have h := max_one_mul_le hC2.le (by positivity : (0:ℝ) ≤ 1 / (δ * K ^ s))
    calc Real.log (max 1 (C2Q μ Q R s * (1 / (δ * K ^ s)))) ≤
          Real.log (max 1 (C2Q μ Q R s) * max 1 (1 / (δ * K ^ s))) :=
          Real.log_le_log (by positivity) h
      _ = c2 + Real.log (max 1 (1 / (δ * K ^ s))) := by
          rw [Real.log_mul (by positivity) (by positivity)]
      _ = _ := by rw [log_max_one (by positivity)]; ring
  have hL1 : 1 ≤ Lamp s K δ := by unfold Lamp; linarith [le_max_left 0 (Real.log (1 / (δ * K ^ s)))]
  have hΛ1L : Λ1 ≤ (1 + c2) * Lamp s K δ := by
    refine max_le ?_ ?_
    · nlinarith
    · nlinarith
  have hminL : min K (4 * Λ1) ≤ 4 * (1 + c2) * min K (Lamp s K δ) := by
    have h4 : 1 ≤ 4 * (1 + c2) := by linarith
    rcases le_total K (Lamp s K δ) with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (le_mul_of_one_le_left hKp.le h4)
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (by nlinarith)
  have hmin1 : 1 ≤ min K (Lamp s K δ) := le_min (by linarith) hL1
  have hlogmin : Real.log (min K (4 * Λ1)) ≤ Real.log (4 * (1 + c2)) + Real.log (min K (Lamp s K δ)) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (lt_min hKp (by positivity)) hminL
  -- 汇总
  refine hmain.trans ?_
  have hX : 2 * π * η = π * (4 / 3) ^ (s + 1) * Real.exp 1 / b0 * δ := by
    rw [hη, ha]; field_simp
  rw [hX]
  have hb := mul_le_mul_of_nonneg_left hlogmin hδ0.le
  unfold Cell3
  rw [← hb0, ← hc2, ← hcd]
  have e1 : (π * (4 / 3) ^ (s + 1) * Real.exp 1 / b0 + Real.log (4 * (1 + c2)) +
      2 * (1 + 1 / b0) * cd) * δ = π * (4 / 3) ^ (s + 1) * Real.exp 1 / b0 * δ +
      δ * Real.log (4 * (1 + c2)) + 2 * (δ * (1 + 1 / b0) * cd) := by ring
  have e2 : δ * (Real.log (4 * (1 + c2)) + Real.log (min K (Lamp s K δ))) =
      δ * Real.log (4 * (1 + c2)) + δ * Real.log (min K (Lamp s K δ)) := by ring
  linarith [hb, e1, e2]

end PaperVerify.IM1

#print axioms PaperVerify.IM1.ell_iii
