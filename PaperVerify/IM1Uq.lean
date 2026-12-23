import PaperVerify.IM1Ker4
import PaperVerify.IM1Volt1

/-!
# (eq:coefficient)：标量响应函数 `U_q`

`U_q` 是 `U/(1+q) = 1 + ∫₀ˣ B_q(x,t)U(t)dt` 的连续解，`B_q = Bᵉ_{q,q}`。
* `exists_Uq`、`Uq_spec`：存在（旧库 `Chen.volterra_exists` + 三角形 Fubini）；
* `Uq_unique`：唯一；
* `abs_Uq_le`：`|U_q| ≤ C_U`，常数只依赖 `(μ, Q, K, m)`；`Uq_zero`：`U_q(0) = 1 + q(0) ≠ 0`。
-/

open Complex Set MeasureTheory intervalIntegral Filter Topology
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen
open scoped Real ENNReal

namespace PaperVerify.IM1

variable {M Mt : Med} {μ Q K : ℝ} {m : ℕ}

/-- `Bᵉ` 用 `KimC` 写，全平面连续 -/
noncomputable def BexC (M Mt : Med) (x t : ℝ) : ℝ := -(4 / π) * ∫ u in t..x, KimC M Mt t u

attribute [local irreducible] Kf Kim KimC Bex BexC

lemma Bex_eq_BexC {x t : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    Bex M Mt x t = BexC M Mt x t := by
  unfold Bex BexC
  congr 1
  exact intervalIntegral.integral_congr fun u hu => (KimC_eq ht (uIcc_subset_Icc ht hx hu)).symm

lemma int_Bex_eq {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∫ t in (0:ℝ)..x, Bex M Mt x t * f t = ∫ t in (0:ℝ)..x, BexC M Mt x t * f t := by
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hx.1] at ht
  rw [Bex_eq_BexC hx ⟨ht.1, ht.2.trans hx.2⟩]

section
variable (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q)
    (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
    (hqt : ContDiff ℝ (m + 1) Mt.q) (hKt : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i Mt.q x| ≤ K)
    (hm : 4 ≤ m)
include hZ hZt hq hK hqt hKt hm

lemma continuous_BexC : Continuous fun w : ℝ × ℝ => BexC M Mt w.1 w.2 := by
  have hc := continuous_KimC hZ hZt hq hK hqt hKt hm
  have hF : Continuous (Function.uncurry fun (w : ℝ × ℝ) (u : ℝ) => KimC M Mt w.2 u) :=
    hc.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have h1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
    (a₀ := 0) hF (continuous_fst : Continuous fun w : ℝ × ℝ => w.1)
  have h2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
    (a₀ := 0) hF (continuous_snd : Continuous fun w : ℝ × ℝ => w.2)
  have e : (fun w : ℝ × ℝ => BexC M Mt w.1 w.2) =
      fun w => -(4 / π) * ((∫ u in (0:ℝ)..w.1, KimC M Mt w.2 u) - ∫ u in (0:ℝ)..w.2, KimC M Mt w.2 u) := by
    funext w
    have hcu : Continuous fun u => KimC M Mt w.2 u := hc.comp (continuous_const.prodMk continuous_id)
    unfold BexC
    rw [intervalIntegral.integral_interval_sub_left (hcu.intervalIntegrable _ _)
      (hcu.intervalIntegrable _ _)]
  rw [e]; exact continuous_const.mul (h1.sub h2)

end

/-- (eq:coefficient) -/
def UqSpec (M : Med) (U : ℝ → ℝ) : Prop :=
  Continuous U ∧ ∀ x ∈ Icc (0:ℝ) 1,
    (1 + M.q x)⁻¹ * U x = 1 + ∫ t in (0:ℝ)..x, Bex M M x t * U t

open Classical in
/-- 标量响应 `U_q` -/
noncomputable def Uq (M : Med) : ℝ → ℝ :=
  if h : ∃ U, UqSpec M U then Classical.choose h else 0

/-- `C_U` -/
noncomputable def CU (μ Q K : ℝ) (m : ℕ) : ℝ := Cvol (1 + Q)⁻¹ (4 / π * CKim μ Q K m)

section
variable (hZ : M.InZ μ Q)
    (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
    (hm : 4 ≤ m)
include hZ hq hK hm

lemma exists_Uq : ∃ U, UqSpec M U := by
  have hc := continuous_KimC hZ hZ hq hK hq hK hm
  have hqc : Continuous fun x => 1 + M.q x := continuous_const.add M.qc
  obtain ⟨U, hU, hUeq⟩ := Chen.volterra_exists (f := fun x => 1 + M.q x)
    (c := fun x => 1 + M.q x) (κ := fun s t => -(4 / π) * KimC M M t s) hqc hqc
    (continuous_const.mul (hc.comp continuous_swap))
  refine ⟨U, hU, fun x hx => ?_⟩
  have h1 := hUeq x hx
  beta_reduce at h1
  have hpos : 0 < 1 + M.q x := lt_of_lt_of_le hZ.hμ (hZ.lb x)
  rw [int_Bex_swap hZ hZ hq hK hq hK hm hU hx] at h1
  set J := ∫ t in (0:ℝ)..x, Bex M M x t * U t
  rw [h1, show (1 + M.q x) + (1 + M.q x) * J = (1 + M.q x) * (1 + J) by ring, ← mul_assoc,
    inv_mul_cancel₀ hpos.ne', one_mul]

lemma Uq_spec : UqSpec M (Uq M) := by
  have h := exists_Uq hZ hq hK hm
  unfold Uq; rw [dif_pos h]; exact Classical.choose_spec h

lemma CKim_nn : 0 ≤ CKim μ Q K m := CKim_nonneg hZ hZ hq hK hq hK hm

lemma Bs_nn : 0 ≤ 4 / π * CKim μ Q K m :=
  mul_nonneg (div_pos (by norm_num) Real.pi_pos).le (CKim_nn hZ hq hK hm)

lemma mu_lb {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : (1 + Q)⁻¹ ≤ (1 + M.q x)⁻¹ := by
  have hpos : 0 < 1 + M.q x := lt_of_lt_of_le hZ.hμ (hZ.lb x)
  have := (abs_le.1 (hZ.b0 x hx)).2
  exact (inv_le_inv₀ (by linarith) hpos).2 (by linarith)

lemma B_bd {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) x) :
    |Bex M M x t| ≤ 4 / π * CKim μ Q K m :=
  abs_Bex_le hZ hZ hq hK hq hK hm hx ⟨ht.1, ht.2.trans hx.2⟩

/-- `U_q` 唯一 -/
theorem Uq_unique {U : ℝ → ℝ} (hU : UqSpec M U) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    U x = Uq M x := by
  obtain ⟨hUc, hUeq⟩ := hU
  obtain ⟨hVc, hVeq⟩ := Uq_spec hZ hq hK hm
  have hc := continuous_BexC hZ hZ hq hK hq hK hm
  have hμs : (0:ℝ) < (1 + Q)⁻¹ := inv_pos.2 (by linarith [hZ.hQ])
  have hD : ∀ y ∈ Icc (0:ℝ) 1, (1 + M.q y)⁻¹ * (U - Uq M) y =
      0 + ∫ t in (0:ℝ)..y, Bex M M y t * (U - Uq M) t := by
    intro y hy
    have e1 := hUeq y hy
    have e2 := hVeq y hy
    have hcy : Continuous fun t => BexC M M y t := hc.comp (continuous_const.prodMk continuous_id)
    rw [int_Bex_eq hy] at e1 e2 ⊢
    have : ∫ t in (0:ℝ)..y, BexC M M y t * (U - Uq M) t =
        (∫ t in (0:ℝ)..y, BexC M M y t * U t) - ∫ t in (0:ℝ)..y, BexC M M y t * Uq M t := by
      rw [← intervalIntegral.integral_sub (f := fun t => BexC M M y t * U t)
        (g := fun t => BexC M M y t * Uq M t) ((hcy.mul hUc).intervalIntegrable _ _)
        ((hcy.mul hVc).intervalIntegrable _ _)]
      congr 1; funext t; simp only [Pi.sub_apply]; ring
    rw [this, Pi.sub_apply, mul_sub, e1, e2]; ring
  have hpw := volterra_pw (g := fun _ => (0:ℝ)) (hUc.sub hVc) hμs (fun y hy => mu_lb hZ hq hK hm hy)
    (fun y hy t ht => B_bd hZ hq hK hm hy ht) hD
  have ha : (0:ℝ) ≤ 1 / (1 + Q)⁻¹ := (one_div_pos.2 hμs).le
  have hb : (0:ℝ) ≤ 4 / π * CKim μ Q K m / (1 + Q)⁻¹ := div_nonneg (Bs_nn hZ hq hK hm) hμs.le
  have hg := volt_gronwall (h := fun _ => (0:ℝ)) (hUc.sub hVc) continuous_const ha hb hpw hx
  have hg0 : ∫ t in (0:ℝ)..x, |(U - Uq M) t| ≤ 0 := by
    have := hg
    simp only [abs_zero, intervalIntegral.integral_zero, mul_zero] at this
    linarith
  have h1 := hpw x hx
  simp only [abs_zero, mul_zero, zero_add] at h1
  have h2 : |(U - Uq M) x| ≤ 0 := h1.trans (mul_nonpos_of_nonneg_of_nonpos hb hg0)
  have := abs_nonpos_iff.1 h2
  simp only [Pi.sub_apply] at this
  linarith

/-- `|U_q| ≤ C_U` -/
theorem abs_Uq_le {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : |Uq M x| ≤ CU μ Q K m := by
  obtain ⟨hUc, hUeq⟩ := Uq_spec hZ hq hK hm
  have hμs : (0:ℝ) < (1 + Q)⁻¹ := inv_pos.2 (by linarith [hZ.hQ])
  have hpw := volterra_pw (g := fun _ => (1:ℝ)) hUc hμs (fun y hy => mu_lb hZ hq hK hm hy)
    (fun y hy t ht => B_bd hZ hq hK hm hy ht) hUeq
  set a := 1 / (1 + Q)⁻¹
  set b := 4 / π * CKim μ Q K m / (1 + Q)⁻¹
  have ha : 0 ≤ a := (one_div_pos.2 hμs).le
  have hb : 0 ≤ b := div_nonneg (Bs_nn hZ hq hK hm) hμs.le
  have hg := volt_gronwall (h := fun _ => (1:ℝ)) hUc continuous_const ha hb hpw hx
  simp only [abs_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hg
  have h1 := hpw x hx
  simp only [abs_one, mul_one] at h1
  have h3 : b * ∫ t in (0:ℝ)..x, |Uq M t| ≤ b * (Real.exp b * a) := mul_le_mul_of_nonneg_left hg hb
  unfold CU Cvol
  have e : 1 / (1 + Q)⁻¹ * (1 + 4 / π * CKim μ Q K m / (1 + Q)⁻¹ *
      Real.exp (4 / π * CKim μ Q K m / (1 + Q)⁻¹)) = a + b * (Real.exp b * a) := by
    simp only [a, b]; ring
  rw [e]; linarith

lemma CU_nonneg : 0 ≤ CU μ Q K m :=
  (abs_nonneg _).trans (abs_Uq_le hZ hq hK hm (x := 0) ⟨le_rfl, zero_le_one⟩)

/-- `‖U_q‖_p ≤ C_U` -/
theorem Uq_Lp (p : ℝ≥0∞) : (eLpNorm (Uq M) p μ01).toReal ≤ CU μ Q K m :=
  eLpNorm_le_sup (Uq_spec hZ hq hK hm).1 (CU_nonneg hZ hq hK hm)
    (fun x hx => abs_Uq_le hZ hq hK hm hx) p

/-- `U_q(0) = 1 + q(0)`，故 `U_q ≢ 0` -/
theorem Uq_zero : Uq M 0 = 1 + M.q 0 := by
  have h := (Uq_spec hZ hq hK hm).2 0 ⟨le_rfl, zero_le_one⟩
  simp only [intervalIntegral.integral_same, add_zero] at h
  have hpos : 0 < 1 + M.q 0 := lt_of_lt_of_le hZ.hμ (hZ.lb 0)
  field_simp at h
  linarith

end

end PaperVerify.IM1

#print axioms PaperVerify.IM1.Uq_unique
#print axioms PaperVerify.IM1.abs_Uq_le
#print axioms PaperVerify.IM1.Uq_Lp
#print axioms PaperVerify.IM1.Uq_zero
