import PaperVerify.IM1Ucont

/-!
# lem:scalar 的核心：抽象形式

设 `L = log(1+q_K) − log(1+q̃_K) = E_R + ∫₀ˣ B_R(x,t)q̂(t)dt`（`q̂ = q_K − q̃_K`），
`|B_R − B_q| ≤ d_B`，`|1/(1+q_K) − μ_q|, |1/(1+q̃_K) − μ_q| ≤ ε ≤ μ_*/2`，`μ_q = (1+q)⁻¹`。则
`‖q̂ − ℓU_q‖_p ≤ C(‖E_R − ℓ‖_p + |ℓ|C_U(d_B + ε))`。

与论文的差别：论文把对数比写成 `μ_K q̂` 并以 `μ_K` 为系数用 lem:volterra；这里以 `μ_q` 为系数，
`L − μ_q q̂` 由对数的中值估计 `log_mvt` 控制为 `ε|q̂|`，再吸收到左边。
-/

open Complex Set MeasureTheory intervalIntegral Filter Topology
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen
open scoped Real ENNReal

namespace PaperVerify.IM1

attribute [local irreducible] Kf Kim KimC Bex BexC

/-- 对数的中值估计 -/
lemma log_mvt {a b c ε : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : |1 / a - c| ≤ ε)
    (h2 : |1 / b - c| ≤ ε) :
    |Real.log a - Real.log b - c * (a - b)| ≤ ε * |a - b| := by
  have l1 : Real.log a - Real.log b ≤ (a - b) / b := by
    have := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at this
    have e : a / b - 1 = (a - b) / b := by first | (field_simp; ring) | field_simp
    linarith
  have l2 : (a - b) / a ≤ Real.log a - Real.log b := by
    have := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne'] at this
    have e : b / a - 1 = -((a - b) / a) := by first | (field_simp; ring) | field_simp
    linarith
  have X1 : |(1 / a - c) * (a - b)| ≤ ε * |a - b| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have X2 : |(1 / b - c) * (a - b)| ≤ ε * |a - b| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have e1 : (a - b) / a - c * (a - b) = (1 / a - c) * (a - b) := by ring
  have e2 : (a - b) / b - c * (a - b) = (1 / b - c) * (a - b) := by ring
  rw [abs_le] at X1 X2 ⊢
  constructor <;> linarith [X1.1, X1.2, X2.1, X2.2]

/-- lem:scalar 的常数 -/
noncomputable def Cscal (μ Q K : ℝ) (m : ℕ) (dB : ℝ) : ℝ :=
  2 / (1 + Q)⁻¹ * (1 + 2 * (4 / π * CKim μ Q K m + dB) / (1 + Q)⁻¹ *
    Real.exp (2 * (4 / π * CKim μ Q K m + dB) / (1 + Q)⁻¹))

/-- **lem:scalar 的核心** -/
theorem scalar_core {M : Med} {μ Q K : ℝ} {m : ℕ} (hM : Good μ Q K m M) (hm : 4 ≤ m)
    {qK qtK ER : ℝ → ℝ} {BR : ℝ → ℝ → ℝ} (hqK : Continuous qK) (hqtK : Continuous qtK)
    (hER : Continuous ER) (hBR : Continuous (Function.uncurry BR))
    (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < 1 + qK x) (hpost : ∀ x ∈ Icc (0:ℝ) 1, 0 < 1 + qtK x)
    (hrep : ∀ x ∈ Icc (0:ℝ) 1, Real.log (1 + qK x) - Real.log (1 + qtK x) =
      ER x + ∫ t in (0:ℝ)..x, BR x t * (qK t - qtK t))
    {dB ε : ℝ} (hdB : ∀ x ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) x, |BR x t - Bex M M x t| ≤ dB)
    (hε1 : ∀ x ∈ Icc (0:ℝ) 1, |1 / (1 + qK x) - (1 + M.q x)⁻¹| ≤ ε)
    (hε2 : ∀ x ∈ Icc (0:ℝ) 1, |1 / (1 + qtK x) - (1 + M.q x)⁻¹| ≤ ε)
    (hεs : ε ≤ (1 + Q)⁻¹ / 2) (ℓ : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (eLpNorm (fun x => (qK x - qtK x) - ℓ * Uq M x) p μ01).toReal ≤
      Cscal μ Q K m dB * ((eLpNorm (fun x => ER x - ℓ) p μ01).toReal +
        |ℓ| * CU μ Q K m * (dB + ε)) := by
  obtain ⟨hZ, hq, hK⟩ := hM
  obtain ⟨hUc, hUeq⟩ := Uq_spec hZ hq hK hm
  set U := Uq M
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  set μs : ℝ := (1 + Q)⁻¹ with hμsdef
  have hμs : 0 < μs := inv_pos.2 (by linarith [hZ.hQ])
  have hdB0 : 0 ≤ dB := (abs_nonneg _).trans (hdB 0 h0 0 ⟨le_rfl, le_rfl⟩)
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε1 0 h0)
  have hCU : 0 ≤ CU μ Q K m := CU_nonneg hZ hq hK hm
  set Bsp := 4 / π * CKim μ Q K m + dB with hBsp
  have hBsp0 : 0 ≤ Bsp := add_nonneg (Bs_nn hZ hq hK hm) hdB0
  set f : ℝ → ℝ := fun x => (qK x - qtK x) - ℓ * U x with hfdef
  have hfc : Continuous f := (hqK.sub hqtK).sub (continuous_const.mul hUc)
  set c0 := |ℓ| * CU μ Q K m * (dB + ε) with hc0
  have hc00 : 0 ≤ c0 := mul_nonneg (mul_nonneg (abs_nonneg ℓ) hCU) (add_nonneg hdB0 hε0)
  set h : ℝ → ℝ := fun x => |ER x - ℓ| + c0 with hhdef
  have hhc : Continuous h := (continuous_abs.comp (hER.sub continuous_const)).add continuous_const
  have hcB := continuous_BexC hZ hZ hq hK hq hK hm
  -- 逐点估计
  have hpw : ∀ x ∈ Icc (0:ℝ) 1,
      |f x| ≤ 2 / μs * |h x| + 2 * Bsp / μs * ∫ t in (0:ℝ)..x, |f t| := by
    intro x hx
    have hr := hrep x hx
    have hs := hUeq x hx
    rw [int_Bex_eq hx] at hs
    have hBRx : Continuous fun t => BR x t := hBR.comp (continuous_const.prodMk continuous_id)
    have hBCx : Continuous fun t => BexC M M x t := hcB.comp (continuous_const.prodMk continuous_id)
    have I1 : ∫ t in (0:ℝ)..x, BR x t * f t =
        (∫ t in (0:ℝ)..x, BR x t * (qK t - qtK t)) - ℓ * ∫ t in (0:ℝ)..x, BR x t * U t := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        (f := fun t => BR x t * (qK t - qtK t)) (g := fun t => ℓ * (BR x t * U t))
        ((hBRx.mul (hqK.sub hqtK)).intervalIntegrable _ _)
        ((continuous_const.mul (hBRx.mul hUc)).intervalIntegrable _ _)]
      congr 1; funext t; simp only [hfdef]; ring
    have I2 : ∫ t in (0:ℝ)..x, (BR x t - BexC M M x t) * U t =
        (∫ t in (0:ℝ)..x, BR x t * U t) - ∫ t in (0:ℝ)..x, BexC M M x t * U t := by
      rw [← intervalIntegral.integral_sub (f := fun t => BR x t * U t)
        (g := fun t => BexC M M x t * U t) ((hBRx.mul hUc).intervalIntegrable _ _)
        ((hBCx.mul hUc).intervalIntegrable _ _)]
      congr 1; funext t; ring
    set L := Real.log (1 + qK x) - Real.log (1 + qtK x)
    have key : (1 + M.q x)⁻¹ * f x = (ER x - ℓ) + (∫ t in (0:ℝ)..x, BR x t * f t) +
        ℓ * (∫ t in (0:ℝ)..x, (BR x t - BexC M M x t) * U t) -
        (L - (1 + M.q x)⁻¹ * (qK x - qtK x)) := by
      rw [I1, I2]
      simp only [hfdef]
      linear_combination hr - ℓ * hs
    -- 各项
    have b1 : |∫ t in (0:ℝ)..x, BR x t * f t| ≤ Bsp * ∫ t in (0:ℝ)..x, |f t| := by
      have := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
        (f := fun t => BR x t * f t) (g := fun t => Bsp * |f t|) hx.1
        (ae_of_all _ fun t ht => by
          rw [Real.norm_eq_abs, abs_mul]
          have htx : t ∈ Icc (0:ℝ) x := ⟨ht.1.le, ht.2⟩
          have hB1 := B_bd hZ hq hK hm hx htx
          have hB2 := hdB x hx t htx
          have : |BR x t| ≤ Bsp := by
            have := abs_sub_abs_le_abs_sub (BR x t) (Bex M M x t)
            rw [hBsp]; linarith
          exact mul_le_mul_of_nonneg_right this (abs_nonneg _))
        ((continuous_const.mul (continuous_abs.comp hfc)).intervalIntegrable _ _)
      rwa [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at this
    have b2 : |∫ t in (0:ℝ)..x, (BR x t - BexC M M x t) * U t| ≤ dB * CU μ Q K m := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x)
        (f := fun t => (BR x t - BexC M M x t) * U t) (C := dB * CU μ Q K m) fun t ht => by
          have ht' : t ∈ Icc (0:ℝ) x := by
            rw [uIoc_of_le hx.1] at ht; exact ⟨ht.1.le, ht.2⟩
          have ht1 : t ∈ Icc (0:ℝ) 1 := ⟨ht'.1, ht'.2.trans hx.2⟩
          rw [Real.norm_eq_abs, abs_mul, ← Bex_eq_BexC hx ht1]
          exact mul_le_mul (hdB x hx t ht') (abs_Uq_le hZ hq hK hm ht1) (abs_nonneg _) hdB0
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1] at this
      calc _ ≤ dB * CU μ Q K m * x := this
        _ ≤ dB * CU μ Q K m * 1 := mul_le_mul_of_nonneg_left hx.2 (mul_nonneg hdB0 hCU)
        _ = _ := mul_one _
    have tri : ∀ u v : ℝ, |u + v| ≤ |u| + |v| := fun u v => by
      simpa [Real.norm_eq_abs] using norm_add_le u v
    have trs : ∀ u v : ℝ, |u - v| ≤ |u| + |v| := fun u v => by
      simpa [Real.norm_eq_abs] using norm_sub_le u v
    have b3 : |L - (1 + M.q x)⁻¹ * (qK x - qtK x)| ≤ ε * (|f x| + |ℓ| * CU μ Q K m) := by
      have hlm := log_mvt (hpos x hx) (hpost x hx) (hε1 x hx) (hε2 x hx)
      rw [show 1 + qK x - (1 + qtK x) = qK x - qtK x by ring] at hlm
      refine hlm.trans (mul_le_mul_of_nonneg_left ?_ hε0)
      have e : qK x - qtK x = f x + ℓ * U x := by simp only [hfdef]; ring
      rw [e]
      calc |f x + ℓ * U x| ≤ |f x| + |ℓ * U x| := tri _ _
        _ ≤ |f x| + |ℓ| * CU μ Q K m := by
          rw [abs_mul]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_Uq_le hZ hq hK hm hx)
            (abs_nonneg ℓ))
    have hlow : μs * |f x| ≤ |(1 + M.q x)⁻¹ * f x| := by
      rw [abs_mul, abs_of_pos (inv_pos.2 (lt_of_lt_of_le hZ.hμ (hZ.lb x)))]
      exact mul_le_mul_of_nonneg_right (mu_lb hZ hq hK hm hx) (abs_nonneg _)
    rw [key] at hlow
    have t1 := trs ((ER x - ℓ) + (∫ t in (0:ℝ)..x, BR x t * f t) +
        ℓ * (∫ t in (0:ℝ)..x, (BR x t - BexC M M x t) * U t))
      (L - (1 + M.q x)⁻¹ * (qK x - qtK x))
    have t2 := tri ((ER x - ℓ) + (∫ t in (0:ℝ)..x, BR x t * f t))
      (ℓ * (∫ t in (0:ℝ)..x, (BR x t - BexC M M x t) * U t))
    have t3 := tri (ER x - ℓ) (∫ t in (0:ℝ)..x, BR x t * f t)
    have b2' : |ℓ * (∫ t in (0:ℝ)..x, (BR x t - BexC M M x t) * U t)| ≤
        |ℓ| * (dB * CU μ Q K m) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left b2 (abs_nonneg ℓ)
    have hεf : ε * |f x| ≤ μs / 2 * |f x| := mul_le_mul_of_nonneg_right hεs (abs_nonneg _)
    have e1 : |ℓ| * CU μ Q K m * (dB + ε) = |ℓ| * (dB * CU μ Q K m) + ε * (|ℓ| * CU μ Q K m) := by
      ring
    have e3 : ε * (|f x| + |ℓ| * CU μ Q K m) = ε * |f x| + ε * (|ℓ| * CU μ Q K m) := by ring
    have e4 : μs / 2 * |f x| = (μs * |f x|) / 2 := by ring
    have hsum : μs / 2 * |f x| ≤ h x + Bsp * ∫ t in (0:ℝ)..x, |f t| := by
      simp only [hhdef, hc0]
      linarith
    have hhx : |h x| = h x := abs_of_nonneg (add_nonneg (abs_nonneg _) hc00)
    rw [hhx]
    have e5 : 2 / μs * (μs / 2 * |f x|) = |f x| := by field_simp
    calc |f x| = 2 / μs * (μs / 2 * |f x|) := e5.symm
      _ ≤ 2 / μs * (h x + Bsp * ∫ t in (0:ℝ)..x, |f t|) :=
          mul_le_mul_of_nonneg_left hsum (div_pos two_pos hμs).le
      _ = _ := by ring
  have hvol := volt_Lp hfc hhc (div_pos two_pos hμs).le
    (div_nonneg (mul_nonneg zero_le_two hBsp0) hμs.le) hpw hp
  have hh : (eLpNorm h p μ01).toReal ≤ (eLpNorm (fun x => ER x - ℓ) p μ01).toReal + c0 := by
    have := eLpNorm_le_pw (f := h) (h1 := fun x => ER x - ℓ) (h2 := fun _ => (0:ℝ)) hhc
      (hER.sub continuous_const) continuous_const zero_le_one le_rfl hc00
      (fun x _ => by
        rw [show |h x| = h x from abs_of_nonneg (add_nonneg (abs_nonneg _) hc00)]
        simp [hhdef]) hp
    simpa using this
  have hX0 : 0 ≤ 2 / μs * (1 + 2 * Bsp / μs * Real.exp (2 * Bsp / μs)) := by
    have := Real.exp_pos (2 * Bsp / μs)
    have : 0 ≤ 2 * Bsp / μs := div_nonneg (mul_nonneg zero_le_two hBsp0) hμs.le
    exact mul_nonneg (div_pos two_pos hμs).le (by nlinarith)
  have hX : Cscal μ Q K m dB = 2 / μs * (1 + 2 * Bsp / μs * Real.exp (2 * Bsp / μs)) := by
    unfold Cscal; rfl
  rw [hX]
  exact hvol.trans (mul_le_mul_of_nonneg_left hh hX0)

end PaperVerify.IM1

#print axioms PaperVerify.IM1.scalar_core
