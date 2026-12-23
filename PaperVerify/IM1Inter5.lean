import PaperVerify.IM1Inter4

/-!
# lem:intermediate(ii)：`|ℓ| ≤ C δ D`

`ℓ`（去掉因子 `2/π`）`= ∫_{1≤|k|≤K} γ(k)/k dk`。在半径 `R₀ = K/(4 max(1,Λ))` 内 `|γ| ≤ Cδ`
（`gamma_near`），用局部围道估计；外面用 `|γ| ≤ δ/(2b)`。最后 `Λ ≤ c + L − 1`。
-/

open Complex Set MeasureTheory intervalIntegral
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen
open scoped Real

namespace PaperVerify.IM1

variable {M Mt : Med} {μ Q : ℝ}

lemma log_max_one {y : ℝ} (hy : 0 < y) : Real.log (max 1 y) = max 0 (Real.log y) := by
  rcases le_total 1 y with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_nonneg h)]
  · rw [max_eq_left h, Real.log_one, max_eq_left (Real.log_nonpos hy.le h)]

lemma max_one_mul_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : max 1 (x * y) ≤ max 1 x * max 1 y :=
  max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) hy (by positivity))

/-- 外段：`‖∫_r^K g‖ ≤ a log(K/r)`，若 `‖g(k)‖ ≤ a/k` -/
lemma outer_bound {g : ℝ → ℂ} {a r K : ℝ} (hr : 0 < r) (hrK : r ≤ K) (ha : 0 ≤ a)
    (hb : ∀ k ∈ Icc r K, ‖g k‖ ≤ a * (1 / k)) :
    ‖∫ k in r..K, g k‖ ≤ a * Real.log (K / r) := by
  have h0 : (0:ℝ) ∉ uIcc r K := by
    rw [uIcc_of_le hrK]; intro h; linarith [h.1]
  have hc : ContinuousOn (fun k : ℝ => a * (1 / k)) (uIcc r K) :=
    continuousOn_const.mul (continuousOn_const.div continuousOn_id fun k hk => by
      intro h0'; rw [h0'] at hk; exact h0 hk)
  refine (intervalIntegral.norm_integral_le_of_norm_le hrK
    (Filter.Eventually.of_forall fun k hk => hb k ⟨hk.1.le, hk.2⟩) hc.intervalIntegrable).trans ?_
  rw [intervalIntegral.integral_const_mul, integral_one_div h0]

/-- `ℓ` 的常数 -/
noncomputable def C2Q (μ Q R : ℝ) (s : ℕ) : ℝ := 2 ^ (s + 1) * Cgam μ Q R s * (2 * (μ / Med.Ebar μ Q))
noncomputable def CellQ (μ Q R : ℝ) (s : ℕ) : ℝ :=
  π * (4 / 3) ^ (s + 1) * Real.exp 1 / (μ / Med.Ebar μ Q) +
    (1 + Real.log (4 * (1 + Real.log (max 1 (C2Q μ Q R s))))) / (μ / Med.Ebar μ Q)

/-- **lem:intermediate(ii)**：`|∫_{1≤|k|≤K} γ(k)/k dk| ≤ C δ D` -/
theorem ell_intermediate (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q) {s : ℕ} {R K δ : ℝ}
    (hqs : ContDiff ℝ s M.q) (hR : ∀ x, |iteratedDeriv s M.q x| ≤ R)
    (hqts : ContDiff ℝ s Mt.q) (hRt : ∀ x, |iteratedDeriv s Mt.q x| ≤ R)
    (hK : 2 ≤ K) (hδ0 : 0 < δ) (hδ : ∀ x : ℝ, |x| ≤ K → ‖pz M.q x 0 - pz Mt.q x 0‖ ≤ δ) :
    ‖(∫ k in -K..(-1), gam M Mt k / k) + ∫ k in (1:ℝ)..K, gam M Mt k / k‖ ≤
      CellQ μ Q R s * δ * Damp s K δ := by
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
  -- 外段
  have hout : ∀ r, 1 ≤ r → r ≤ K →
      ‖∫ k in r..K, gam M Mt k / k‖ ≤ a * Real.log (K / r) ∧
      ‖∫ k in -K..(-r), gam M Mt k / k‖ ≤ a * Real.log (K / r) := by
    intro r hr hrK
    have hr0 : 0 < r := by linarith
    constructor
    · refine outer_bound hr0 hrK hap.le fun k hk => ?_
      have hk0 : 0 < k := by linarith [hk.1]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hk0.le, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_right (hreal k (by rw [abs_of_pos hk0]; exact hk.2)) (by positivity)
    · have e := intervalIntegral.integral_comp_neg (a := r) (b := K) (fun k : ℝ => gam M Mt k / k)
      rw [← e]
      refine outer_bound hr0 hrK hap.le fun k hk => ?_
      have hk0 : 0 < k := by linarith [hk.1]
      rw [norm_div, Complex.ofReal_neg, norm_neg, Complex.norm_real, Real.norm_of_nonneg hk0.le,
        div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_right (hreal (-k) (by rw [abs_neg, abs_of_pos hk0]; exact hk.2))
        (by positivity)
  -- `|ℓ| ≤ 2πη + 2a log(min(K, 4Λ₁))`
  have hmain : ‖(∫ k in -K..(-1), gam M Mt k / k) + ∫ k in (1:ℝ)..K, gam M Mt k / k‖ ≤
      2 * π * η + 2 * a * Real.log (min K (4 * Λ1)) := by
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
  have hD1 : 1 ≤ Damp s K δ := by
    unfold Damp
    linarith [Real.log_nonneg hmin1]
  have hlD : Real.log (min K (Lamp s K δ)) ≤ Damp s K δ := by unfold Damp; linarith
  -- 汇总
  refine hmain.trans ?_
  have hlog4 : 0 ≤ Real.log (4 * (1 + c2)) := Real.log_nonneg (by linarith)
  have hδD : δ ≤ δ * Damp s K δ := le_mul_of_one_le_right hδ0.le hD1
  have hX : 2 * π * η = π * (4 / 3) ^ (s + 1) * Real.exp 1 / b0 * δ := by
    rw [hη, ha]; field_simp
  have hY : 2 * a = δ / b0 := by rw [ha]; field_simp
  rw [hX, hY]
  have hA0 : 0 ≤ π * (4 / 3) ^ (s + 1) * Real.exp 1 / b0 := by positivity
  have hpart1 := mul_le_mul_of_nonneg_left hδD hA0
  have hpart2 : δ / b0 * Real.log (min K (4 * Λ1)) ≤
      (1 + Real.log (4 * (1 + c2))) / b0 * (δ * Damp s K δ) := by
    have hb : δ / b0 * Real.log (min K (4 * Λ1)) ≤
        δ / b0 * (Real.log (4 * (1 + c2)) + Real.log (min K (Lamp s K δ))) :=
      mul_le_mul_of_nonneg_left hlogmin (by positivity)
    have hc : Real.log (4 * (1 + c2)) + Real.log (min K (Lamp s K δ)) ≤
        (1 + Real.log (4 * (1 + c2))) * Damp s K δ := by nlinarith
    calc δ / b0 * Real.log (min K (4 * Λ1)) ≤
          δ / b0 * (Real.log (4 * (1 + c2)) + Real.log (min K (Lamp s K δ))) := hb
      _ ≤ δ / b0 * ((1 + Real.log (4 * (1 + c2))) * Damp s K δ) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ = _ := by ring
  unfold CellQ
  rw [← hb0, ← hc2]
  calc π * (4 / 3) ^ (s + 1) * Real.exp 1 / b0 * δ + δ / b0 * Real.log (min K (4 * Λ1)) ≤
        π * (4 / 3) ^ (s + 1) * Real.exp 1 / b0 * (δ * Damp s K δ) +
          (1 + Real.log (4 * (1 + c2))) / b0 * (δ * Damp s K δ) := add_le_add hpart1 hpart2
    _ = _ := by ring

end PaperVerify.IM1

#print axioms PaperVerify.IM1.ell_intermediate
