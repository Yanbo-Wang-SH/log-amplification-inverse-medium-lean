import PaperVerify.IM1Ker5

/-!
# (eq:Ucont)：`‖U_q − U_{q'}‖_∞ ≤ C‖q − q'‖_∞^{(m−3)/(m+1)}`

证明按论文：两式相减得
`μ_q(U − U') = (μ_{q'} − μ_q)U' + ∫B_q(U − U') + ∫(B_q − B_{q'})U'`，
再用 lem:kernels(ii)、`|U'| ≤ C_U` 与 Gronwall（`volt_gronwall`）。
* `Ucont_small`：`|q' − q| ≤ ρ`，`0 < 2ρ ≤ 1` 时的显式界；
* `Ucont`：`0 < ρ ≤ 1` 时 `|U_q − U_{q'}| ≤ C ρ^{(m−3)/(m+1)}`。
-/

open Complex Set MeasureTheory intervalIntegral Filter Topology
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen
open scoped Real

namespace PaperVerify.IM1

attribute [local irreducible] Kf Kim KimC Bex BexC

variable {M M' : Med} {μ Q K : ℝ} {m : ℕ}

lemma inv_diff (hZ : M.InZ μ Q) (hZ' : M'.InZ μ Q) {x ρ : ℝ} (h : |M'.q x - M.q x| ≤ ρ) :
    |(1 + M'.q x)⁻¹ - (1 + M.q x)⁻¹| ≤ ρ / μ ^ 2 := by
  have h1 : μ ≤ 1 + M.q x := hZ.lb x
  have h2 : μ ≤ 1 + M'.q x := hZ'.lb x
  have hμ := hZ.hμ
  have hp1 : 0 < 1 + M.q x := by linarith
  have hp2 : 0 < 1 + M'.q x := by linarith
  have hρ0 : 0 ≤ ρ := le_trans (abs_nonneg _) h
  rw [inv_sub_inv hp2.ne' hp1.ne', abs_div, abs_mul, abs_of_pos hp1, abs_of_pos hp2,
    div_le_div_iff₀ (mul_pos hp2 hp1) (pow_pos hμ 2),
    show 1 + M.q x - (1 + M'.q x) = -(M'.q x - M.q x) by ring, abs_neg]
  have hsq : μ ^ 2 ≤ (1 + M'.q x) * (1 + M.q x) := by
    rw [sq]; exact mul_le_mul h2 h1 hμ.le hp2.le
  calc |M'.q x - M.q x| * μ ^ 2 ≤ ρ * μ ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg μ)
    _ ≤ ρ * ((1 + M'.q x) * (1 + M.q x)) := mul_le_mul_of_nonneg_left hsq hρ0

/-- `|q' − q| ≤ ρ`，`0 < 2ρ ≤ 1` -/
theorem Ucont_small (hM : Good μ Q K m M) (hM' : Good μ Q K m M') (hm : 4 ≤ m) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : 2 * ρ ≤ 1) (hρ : ∀ x ∈ Icc (0:ℝ) 1, |M'.q x - M.q x| ≤ ρ)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |Uq M x - Uq M' x| ≤ Cvol (1 + Q)⁻¹ (4 / π * CKim μ Q K m) *
      (CU μ Q K m * (ρ / μ ^ 2 + 4 / π * CHol μ Q K m *
        (2 * ρ) ^ (((m:ℝ) - 3) / ((m:ℝ) + 1)))) := by
  obtain ⟨hZ, hq, hK⟩ := hM
  obtain ⟨hZ', hq', hK'⟩ := hM'
  obtain ⟨hUc, hUeq⟩ := Uq_spec hZ hq hK hm
  obtain ⟨hVc, hVeq⟩ := Uq_spec hZ' hq' hK' hm
  set θ := ((m:ℝ) - 3) / ((m:ℝ) + 1)
  set U := Uq M
  set V := Uq M'
  set D : ℝ → ℝ := fun y => U y - V y with hD
  have hDc : Continuous D := hUc.sub hVc
  set Bs := 4 / π * CKim μ Q K m
  set μs : ℝ := (1 + Q)⁻¹
  have hμs : 0 < μs := inv_pos.2 (by linarith [hZ.hQ])
  have hBs : 0 ≤ Bs := Bs_nn hZ hq hK hm
  have hCU : 0 ≤ CU μ Q K m := CU_nonneg hZ hq hK hm
  set G := 4 / π * CHol μ Q K m * (2 * ρ) ^ θ
  have hBB : ∀ y ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |Bex M M y t - Bex M' M' y t| ≤ G := by
    intro y hy t ht
    have h := kernels_ii ⟨hZ, hq, hK⟩ ⟨hZ, hq, hK⟩ ⟨hZ', hq', hK'⟩ ⟨hZ', hq', hK'⟩ hm hρ hρ
      (by linarith) (by linarith) hy ht
    rw [abs_sub_comm, ← two_mul] at h
    exact h
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hBB 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩)
  set E := CU μ Q K m * (ρ / μ ^ 2 + G) with hE
  have hE0 : 0 ≤ E := mul_nonneg hCU (add_nonneg (div_nonneg hρ0.le (sq_nonneg μ)) hG0)
  have hcB : ∀ {N : Med}, Good μ Q K m N → ∀ y, Continuous fun t => BexC N N y t :=
    fun hN y => (continuous_BexC hN.1 hN.1 hN.2.1 hN.2.2 hN.2.1 hN.2.2 hm).comp
      (continuous_const.prodMk continuous_id)
  -- 逐点估计
  have hpw : ∀ y ∈ Icc (0:ℝ) 1, |D y| ≤ (1 / μs) * |E| + Bs / μs * ∫ t in (0:ℝ)..y, |D t| := by
    intro y hy
    have e1 := hUeq y hy
    have e2 := hVeq y hy
    have hcy := hcB ⟨hZ, hq, hK⟩ y
    have hcy' := hcB ⟨hZ', hq', hK'⟩ y
    -- ∫BU − ∫B'V = ∫B D + ∫(B − B')V
    have hlin : (∫ t in (0:ℝ)..y, Bex M M y t * U t) - ∫ t in (0:ℝ)..y, Bex M' M' y t * V t =
        (∫ t in (0:ℝ)..y, Bex M M y t * D t) +
          ∫ t in (0:ℝ)..y, (BexC M M y t - BexC M' M' y t) * V t := by
      rw [int_Bex_eq hy, int_Bex_eq hy, int_Bex_eq hy,
        ← intervalIntegral.integral_add (f := fun t => BexC M M y t * D t)
          (g := fun t => (BexC M M y t - BexC M' M' y t) * V t)
          ((hcy.mul hDc).intervalIntegrable _ _)
          (((hcy.sub hcy').mul hVc).intervalIntegrable _ _),
        ← intervalIntegral.integral_sub (f := fun t => BexC M M y t * U t)
          (g := fun t => BexC M' M' y t * V t) ((hcy.mul hUc).intervalIntegrable _ _)
          ((hcy'.mul hVc).intervalIntegrable _ _)]
      congr 1; funext t; simp only [hD]; ring
    have hmain : (1 + M.q y)⁻¹ * D y = ((1 + M'.q y)⁻¹ - (1 + M.q y)⁻¹) * V y +
        ((∫ t in (0:ℝ)..y, Bex M M y t * D t) +
          ∫ t in (0:ℝ)..y, (BexC M M y t - BexC M' M' y t) * V t) := by
      rw [← hlin]
      have : (1 + M.q y)⁻¹ * D y = (1 + M.q y)⁻¹ * U y - (1 + M.q y)⁻¹ * V y := by
        simp only [hD]; ring
      rw [this, e1]
      linear_combination (-1 : ℝ) * e2
    -- 各项的界
    have b1 : |((1 + M'.q y)⁻¹ - (1 + M.q y)⁻¹) * V y| ≤ ρ / μ ^ 2 * CU μ Q K m := by
      rw [abs_mul]
      exact mul_le_mul (inv_diff hZ hZ' (hρ y hy)) (abs_Uq_le hZ' hq' hK' hm hy) (abs_nonneg _)
        (div_nonneg hρ0.le (sq_nonneg μ))
    have b2 : |∫ t in (0:ℝ)..y, Bex M M y t * D t| ≤ Bs * ∫ t in (0:ℝ)..y, |D t| := by
      have := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
        (f := fun t => Bex M M y t * D t) (g := fun t => Bs * |D t|) hy.1
        (ae_of_all _ fun t ht => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (B_bd hZ hq hK hm hy ⟨ht.1.le, ht.2⟩) (abs_nonneg _))
        ((continuous_const.mul (continuous_abs.comp hDc)).intervalIntegrable _ _)
      rwa [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at this
    have b3 : |∫ t in (0:ℝ)..y, (BexC M M y t - BexC M' M' y t) * V t| ≤ G * CU μ Q K m := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := y)
        (f := fun t => (BexC M M y t - BexC M' M' y t) * V t) (C := G * CU μ Q K m)
        fun t ht => by
          have ht' : t ∈ Icc (0:ℝ) 1 :=
            uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hy (uIoc_subset_uIcc ht)
          rw [Real.norm_eq_abs, abs_mul, ← Bex_eq_BexC hy ht', ← Bex_eq_BexC hy ht']
          exact mul_le_mul (hBB y hy t ht') (abs_Uq_le hZ' hq' hK' hm ht') (abs_nonneg _) hG0
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hy.1] at this
      calc _ ≤ G * CU μ Q K m * y := this
        _ ≤ G * CU μ Q K m * 1 := mul_le_mul_of_nonneg_left hy.2 (mul_nonneg hG0 hCU)
        _ = _ := mul_one _
    have hlow : μs * |D y| ≤ |(1 + M.q y)⁻¹ * D y| := by
      rw [abs_mul, abs_of_pos (inv_pos.2 (lt_of_lt_of_le hZ.hμ (hZ.lb y)))]
      exact mul_le_mul_of_nonneg_right (mu_lb hZ hq hK hm hy) (abs_nonneg _)
    have tri : ∀ a b : ℝ, |a + b| ≤ |a| + |b| := fun a b => by
      simpa [Real.norm_eq_abs] using norm_add_le a b
    rw [hmain] at hlow
    have h4 := tri (((1 + M'.q y)⁻¹ - (1 + M.q y)⁻¹) * V y)
      ((∫ t in (0:ℝ)..y, Bex M M y t * D t) +
          ∫ t in (0:ℝ)..y, (BexC M M y t - BexC M' M' y t) * V t)
    have h5 := tri (∫ t in (0:ℝ)..y, Bex M M y t * D t)
      (∫ t in (0:ℝ)..y, (BexC M M y t - BexC M' M' y t) * V t)
    have hsum : μs * |D y| ≤ E + Bs * ∫ t in (0:ℝ)..y, |D t| := by
      have : E = ρ / μ ^ 2 * CU μ Q K m + G * CU μ Q K m := by rw [hE]; ring
      linarith
    rw [abs_of_nonneg hE0]
    have h6 : |D y| ≤ (E + Bs * ∫ t in (0:ℝ)..y, |D t|) / μs := by
      rw [le_div_iff₀ hμs, mul_comm]; exact hsum
    calc |D y| ≤ _ := h6
      _ = _ := by ring
  have ha : 0 ≤ 1 / μs := (one_div_pos.2 hμs).le
  have hb : 0 ≤ Bs / μs := div_nonneg hBs hμs.le
  have hg := volt_gronwall (h := fun _ => E) hDc continuous_const ha hb hpw hx
  simp only [abs_of_nonneg hE0, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    one_mul] at hg
  have h1 := hpw x hx
  rw [abs_of_nonneg hE0] at h1
  have h3 : Bs / μs * ∫ t in (0:ℝ)..x, |D t| ≤ Bs / μs * (Real.exp (Bs / μs) * (1 / μs * E)) :=
    mul_le_mul_of_nonneg_left hg hb
  have e : Cvol μs Bs * E = 1 / μs * E + Bs / μs * (Real.exp (Bs / μs) * (1 / μs * E)) := by
    unfold Cvol; ring
  show |D x| ≤ Cvol μs Bs * E
  rw [e]; linarith

/-- eq:Ucont 的常数 -/
noncomputable def CUc (μ Q K : ℝ) (m : ℕ) : ℝ :=
  Cvol (1 + Q)⁻¹ (4 / π * CKim μ Q K m) * CU μ Q K m * (1 / μ ^ 2 + 8 / π * CHol μ Q K m) +
    4 * CU μ Q K m

/-- **(eq:Ucont)**：`|q' − q| ≤ ρ ≤ 1` 于 `[0,1]` ⇒ `|U_q − U_{q'}| ≤ C ρ^{(m−3)/(m+1)}` -/
theorem Ucont (hM : Good μ Q K m M) (hM' : Good μ Q K m M') (hm : 4 ≤ m) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hρ : ∀ x ∈ Icc (0:ℝ) 1, |M'.q x - M.q x| ≤ ρ)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |Uq M x - Uq M' x| ≤ CUc μ Q K m * ρ ^ (((m:ℝ) - 3) / ((m:ℝ) + 1)) := by
  set θ := ((m:ℝ) - 3) / ((m:ℝ) + 1) with hθ
  have hm4 : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (0:ℝ) < (m:ℝ) + 1 := by linarith
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hm1]; linarith
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hm1.le
  have hρθ : ρ ≤ ρ ^ θ := by
    have := Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1 hθ1
    rwa [Real.rpow_one] at this
  have hCU := CU_nonneg hM.1 hM.2.1 hM.2.2 hm
  have hvol : 0 < Cvol (1 + Q)⁻¹ (4 / π * CKim μ Q K m) :=
    Cvol_pos (inv_pos.2 (by linarith [hM.1.hQ])) (Bs_nn hM.1 hM.2.1 hM.2.2 hm)
  have hCHol : 0 ≤ CHol μ Q K m := by
    unfold CHol
    have h1 := CKf_nonneg hM.1 hM.1 hM.2.1 hM.2.2 hM.2.1 hM.2.2 hm (t := 0) (u := 0)
      ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩
    have : (0:ℝ) < (m:ℝ) - 3 := by linarith
    have h2 : 0 ≤ c1D μ Q ^ 2 * Real.exp (c1D μ Q) / 2 := by positivity
    have h3 : 0 ≤ 2 * CKf μ Q K m / ((m:ℝ) - 3) := div_nonneg (by linarith) this.le
    linarith
  have hμ := hM.1.hμ
  have hA0 : 0 ≤ Cvol (1 + Q)⁻¹ (4 / π * CKim μ Q K m) * CU μ Q K m *
      (1 / μ ^ 2 + 8 / π * CHol μ Q K m) * ρ ^ θ :=
    mul_nonneg (mul_nonneg (mul_nonneg hvol.le hCU) (add_nonneg (by positivity)
      (mul_nonneg (div_pos (by norm_num) Real.pi_pos).le hCHol))) (Real.rpow_nonneg hρ0.le θ)
  by_cases h2 : 2 * ρ ≤ 1
  · have h := Ucont_small hM hM' hm hρ0 h2 hρ hx
    have hp : (2 * ρ) ^ θ ≤ 2 * ρ ^ θ := by
      rw [Real.mul_rpow (by norm_num) hρ0.le]
      have : (2:ℝ) ^ θ ≤ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hθ1
        rwa [Real.rpow_one] at this
      exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hρ0.le θ)
    have hin : ρ / μ ^ 2 + 4 / π * CHol μ Q K m * (2 * ρ) ^ θ ≤
        (1 / μ ^ 2 + 8 / π * CHol μ Q K m) * ρ ^ θ := by
      have hπ : 0 ≤ 4 / π * CHol μ Q K m := mul_nonneg (div_pos (by norm_num) Real.pi_pos).le hCHol
      have k1 : ρ / μ ^ 2 ≤ ρ ^ θ / μ ^ 2 := div_le_div_of_nonneg_right hρθ (sq_nonneg μ)
      have k2 : 4 / π * CHol μ Q K m * (2 * ρ) ^ θ ≤ 4 / π * CHol μ Q K m * (2 * ρ ^ θ) :=
        mul_le_mul_of_nonneg_left hp hπ
      have e : (1 / μ ^ 2 + 8 / π * CHol μ Q K m) * ρ ^ θ =
          ρ ^ θ / μ ^ 2 + 4 / π * CHol μ Q K m * (2 * ρ ^ θ) := by ring
      rw [e]; linarith
    have h' : Cvol (1 + Q)⁻¹ (4 / π * CKim μ Q K m) *
        (CU μ Q K m * (ρ / μ ^ 2 + 4 / π * CHol μ Q K m * (2 * ρ) ^ θ)) ≤
        Cvol (1 + Q)⁻¹ (4 / π * CKim μ Q K m) * CU μ Q K m *
          (1 / μ ^ 2 + 8 / π * CHol μ Q K m) * ρ ^ θ := by
      rw [mul_assoc (Cvol _ _ * CU μ Q K m), ← mul_assoc (Cvol _ _)]
      exact mul_le_mul_of_nonneg_left hin (mul_nonneg hvol.le hCU)
    unfold CUc
    have h4 : 0 ≤ 4 * CU μ Q K m * ρ ^ θ :=
      mul_nonneg (mul_nonneg (by norm_num) hCU) (Real.rpow_nonneg hρ0.le θ)
    nlinarith [h, h', h4]
  · push_neg at h2
    have hU := abs_Uq_le hM.1 hM.2.1 hM.2.2 hm hx
    have hV := abs_Uq_le hM'.1 hM'.2.1 hM'.2.2 hm hx
    have tri : |Uq M x - Uq M' x| ≤ |Uq M x| + |Uq M' x| := by
      simpa [Real.norm_eq_abs] using norm_sub_le (Uq M x) (Uq M' x)
    have hρh : 1 / 2 ≤ ρ ^ θ := by linarith
    have h5 : 2 * CU μ Q K m ≤ 4 * CU μ Q K m * ρ ^ θ := by nlinarith
    unfold CUc
    nlinarith [hA0]

end PaperVerify.IM1

#print axioms PaperVerify.IM1.Ucont_small
#print axioms PaperVerify.IM1.Ucont
