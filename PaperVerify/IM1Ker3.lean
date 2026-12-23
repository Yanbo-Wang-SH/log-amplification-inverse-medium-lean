import PaperVerify.IM1Ker2

/-!
# lem:kernels(i)：精确核的存在与尾部估计

* `sym_int_Kf`：`∫_{−a}^a Kf = 2i ∫_0^a Im Kf`；
* `Kim t u = ∫_0^∞ Im Kf(t,u,k) dk`（绝对可积），精确核 `𝒦ᵉ(u,t) = 2i Kim t u`；
* `Kim_tail`：`|∫_0^a Im Kf − Kim| ≤ C_K a^{3−m}/(m−3)`（`a ≥ 1`），即 (eq:Bexact) 的极限一致存在，
  `|k| ≥ k_*` 部分 `≤ C k_*^{4−s}`；
* `abs_Kim_le`：`|Kim| ≤ 2c₁ + C_K/(m−3)`。
-/

open Complex Set MeasureTheory intervalIntegral Filter Topology
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen
open scoped ComplexConjugate

namespace PaperVerify.IM1

variable {M Mt : Med} {μ Q K : ℝ} {m : ℕ}

lemma sym_int_Kf (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q) (t u a : ℝ) :
    ∫ k in (-a)..a, Kf M Mt t u k = 2 * I * ∫ k in (0:ℝ)..a, ((Kf M Mt t u k).im : ℂ) := by
  have hc := continuous_Kf hZ hZt t u
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have h1 : ∫ k in (-a)..0, Kf M Mt t u k = ∫ k in (0:ℝ)..a, -conj (Kf M Mt t u k) := by
    have e : ∫ k in (0:ℝ)..a, Kf M Mt t u (-k) = ∫ k in (-a)..0, Kf M Mt t u k := by
      rw [intervalIntegral.integral_comp_neg (fun k => Kf M Mt t u k), neg_zero]
    rw [← e]
    exact integral_congr fun k _ => Kf_neg hZ hZt t u k
  rw [h1, ← intervalIntegral.integral_add (f := fun k => -conj (Kf M Mt t u k))
    (g := fun k => Kf M Mt t u k) ((continuous_conj.comp hc).neg.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
  refine integral_congr fun k _ => ?_
  show -conj (Kf M Mt t u k) + Kf M Mt t u k = 2 * I * ((Kf M Mt t u k).im : ℂ)
  have := Complex.sub_conj (Kf M Mt t u k)
  push_cast at this
  linear_combination this

/-- 常数 `C_K = 2c₁C_d e^{2C_d}` -/
noncomputable def CKf (μ Q K : ℝ) (m : ℕ) : ℝ :=
  2 * c1D μ Q * Decay.Cdec μ Q K m * Real.exp (2 * Decay.Cdec μ Q K m)

/-- `Kim t u = ∫_0^∞ Im Kf` -/
noncomputable def Kim (M Mt : Med) (t u : ℝ) : ℝ := ∫ k in Ioi (0:ℝ), (Kf M Mt t u k).im

section bounds
variable (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q)
    (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
    (hqt : ContDiff ℝ (m + 1) Mt.q) (hKt : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i Mt.q x| ≤ K)
    (hm : 4 ≤ m) {t u : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1)
include hZ hZt hq hK hqt hKt hm ht hu

lemma im_Kf_rpow {k : ℝ} (hk : 1 ≤ k) :
    |(Kf M Mt t u k).im| ≤ CKf μ Q K m * k ^ ((2:ℝ) - m) := by
  have h := abs_im_Kf_le hZ hZt hq hK hqt hKt (by omega) ht hu (k := k) (by rw [abs_of_pos (by linarith)]; exact hk)
  rw [abs_of_pos (by linarith : (0:ℝ) < k)] at h
  have hk0 : 0 < k := by linarith
  have e : k ^ ((2:ℝ) - m) = (k ^ (m - 2))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hk0.le]
    congr 1
    push_cast [Nat.cast_sub (show 2 ≤ m by omega)]
    ring
  rw [e, ← div_eq_mul_inv]
  unfold CKf
  exact h

lemma CKf_nonneg : 0 ≤ CKf μ Q K m := by
  have h := (abs_nonneg _).trans (im_Kf_rpow hZ hZt hq hK hqt hKt hm ht hu (k := 1) le_rfl)
  rwa [Real.one_rpow, mul_one] at h

lemma integrableOn_im_Kf : IntegrableOn (fun k => (Kf M Mt t u k).im) (Ioi 0) := by
  have hc : Continuous fun k => (Kf M Mt t u k).im :=
    Complex.continuous_im.comp (continuous_Kf hZ hZt t u)
  have h1 : IntegrableOn (fun k => (Kf M Mt t u k).im) (Ioc 0 1) :=
    hc.integrableOn_Ioc
  have hm' : (2:ℝ) - m < -1 := by
    have : (4:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have h2 : IntegrableOn (fun k => (Kf M Mt t u k).im) (Ioi 1) := by
    refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt hm' one_pos).const_mul (CKf μ Q K m))
      hc.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun k hk => by
      rw [Real.norm_eq_abs]; exact im_Kf_rpow hZ hZt hq hK hqt hKt hm ht hu (le_of_lt hk)
  have := h1.union h2
  rwa [Ioc_union_Ioi_eq_Ioi zero_le_one] at this

/-- 尾部：`|∫_0^a Im Kf − Kim| ≤ C_K a^{3−m}/(m−3)` -/
lemma Kim_tail {a : ℝ} (ha : 1 ≤ a) :
    |(∫ k in (0:ℝ)..a, (Kf M Mt t u k).im) - Kim M Mt t u| ≤
      CKf μ Q K m * (a ^ ((3:ℝ) - m) / ((m:ℝ) - 3)) := by
  have hint := integrableOn_im_Kf hZ hZt hq hK hqt hKt hm ht hu
  have ha0 : 0 < a := by linarith
  have hm' : (2:ℝ) - m < -1 := by
    have : (4:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hsplit : Kim M Mt t u = (∫ k in Ioc 0 a, (Kf M Mt t u k).im) + ∫ k in Ioi a, (Kf M Mt t u k).im := by
    unfold Kim
    rw [← Ioc_union_Ioi_eq_Ioi ha0.le, setIntegral_union
      (Set.disjoint_left.2 fun x (hx : x ∈ Ioc (0:ℝ) a) (hx' : x ∈ Ioi a) => (not_lt.2 hx.2) hx')
      measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi ha0.le))]
  rw [hsplit, intervalIntegral.integral_of_le ha0.le]
  have e : (∫ k in Ioc 0 a, (Kf M Mt t u k).im) -
      ((∫ k in Ioc 0 a, (Kf M Mt t u k).im) + ∫ k in Ioi a, (Kf M Mt t u k).im) =
      -∫ k in Ioi a, (Kf M Mt t u k).im := by ring
  rw [e, abs_neg, ← Real.norm_eq_abs]
  have hg : IntegrableOn (fun k => CKf μ Q K m * k ^ ((2:ℝ) - m)) (Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt hm' ha0).const_mul _
  refine (MeasureTheory.norm_integral_le_of_norm_le hg ?_).trans (le_of_eq ?_)
  · rw [ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun k hk => by
      rw [Real.norm_eq_abs]
      exact im_Kf_rpow hZ hZt hq hK hqt hKt hm ht hu (ha.trans (le_of_lt hk))
  · rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt hm' ha0]
    have : (3:ℝ) - m = (2:ℝ) - m + 1 := by ring
    have hm3 : (m:ℝ) - 3 = -((2:ℝ) - m + 1) := by ring
    rw [this, hm3, div_neg, neg_div]

/-- `|Kim| ≤ 2c₁ + C_K/(m−3)` -/
lemma abs_Kim_le : |Kim M Mt t u| ≤ 2 * c1D μ Q + CKf μ Q K m / ((m:ℝ) - 3) := by
  have h := Kim_tail hZ hZt hq hK hqt hKt hm ht hu (a := 1) le_rfl
  rw [Real.one_rpow, one_div] at h
  have hc : Continuous fun k => (Kf M Mt t u k).im :=
    Complex.continuous_im.comp (continuous_Kf hZ hZt t u)
  have h01 : |∫ k in (0:ℝ)..1, (Kf M Mt t u k).im| ≤ 2 * c1D μ Q := by
    rw [← Real.norm_eq_abs]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (C := 2 * c1D μ Q) (f := fun k => (Kf M Mt t u k).im) fun k hk => by
        rw [Real.norm_eq_abs]
        have hk' : k ∈ Ioc (0:ℝ) 1 := by simpa using hk
        refine (Complex.abs_im_le_norm _).trans ((norm_Kf_le hZ hZt ht hu k).trans ?_)
        rw [abs_of_pos hk'.1]
        have : 0 ≤ c1D μ Q := c1D_nonneg hZ
        nlinarith [hk'.2]
    simpa using this
  have h3 : |Kim M Mt t u| ≤ |∫ k in (0:ℝ)..1, (Kf M Mt t u k).im| +
      |(∫ k in (0:ℝ)..1, (Kf M Mt t u k).im) - Kim M Mt t u| := by
    calc |Kim M Mt t u| = |(∫ k in (0:ℝ)..1, (Kf M Mt t u k).im) -
          ((∫ k in (0:ℝ)..1, (Kf M Mt t u k).im) - Kim M Mt t u)| := by ring_nf
      _ ≤ _ := abs_sub _ _
  rw [div_eq_mul_inv]
  linarith

/-- (eq:Bexact) 的极限：`|∫_{−a}^a Kf − 2i·Kim| ≤ 2C_K a^{3−m}/(m−3)` -/
lemma sym_int_tail {a : ℝ} (ha : 1 ≤ a) :
    ‖(∫ k in (-a)..a, Kf M Mt t u k) - 2 * I * (Kim M Mt t u : ℂ)‖ ≤
      2 * (CKf μ Q K m * (a ^ ((3:ℝ) - m) / ((m:ℝ) - 3))) := by
  rw [sym_int_Kf hZ hZt, intervalIntegral.integral_ofReal, ← mul_sub, ← ofReal_sub, norm_mul,
    Complex.norm_real, Real.norm_eq_abs]
  have : ‖(2 : ℂ) * I‖ = 2 := by simp
  rw [this]
  have := Kim_tail hZ hZt hq hK hqt hKt hm ht hu ha
  linarith

end bounds

end PaperVerify.IM1

#print axioms PaperVerify.IM1.Kim_tail
#print axioms PaperVerify.IM1.sym_int_tail
