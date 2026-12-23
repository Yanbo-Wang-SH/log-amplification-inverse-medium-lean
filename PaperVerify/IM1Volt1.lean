import PaperVerify.IM1Lp

/-!
# lem:volterra：L^p 先验估计

* `volt_gronwall`：`|f| ≤ a|h| + b∫₀ˣ|f|` ⇒ `∫₀ˣ|f| ≤ e^b a ∫₀¹|h|`；
* `volt_Lp`：同一假设下 `‖f‖_p ≤ a(1 + b e^b)‖h‖_p`（`1 ≤ p ≤ ∞`）；
* `volterra_Lp`：`μ f = g + ∫₀ˣ B(x,t) f(t) dt`，`μ ≥ μ_*`，`|B| ≤ B_*` ⇒ `‖f‖_p ≤ C_vol ‖g‖_p`。
-/

open Set MeasureTheory intervalIntegral
open scoped ENNReal

namespace PaperVerify.IM1

lemma volt_gronwall {f h : ℝ → ℝ} (hf : Continuous f) (hh : Continuous h) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hfh : ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ a * |h x| + b * ∫ t in (0:ℝ)..x, |f t|) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) :
    ∫ t in (0:ℝ)..x, |f t| ≤ Real.exp b * (a * ∫ t in (0:ℝ)..1, |h t|) := by
  have hfa : Continuous fun t => |f t| := continuous_abs.comp hf
  have hha : Continuous fun t => |h t| := continuous_abs.comp hh
  set Y : ℝ → ℝ := fun x => ∫ t in (0:ℝ)..x, |f t| with hY
  set H : ℝ → ℝ := fun x => ∫ t in (0:ℝ)..x, |h t| with hH
  set W : ℝ → ℝ := fun x => Real.exp (-b * x) * Y x - a * H x with hW
  have hYd : ∀ x, HasDerivAt Y (|f x|) x := fun x => (hfa.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hHd : ∀ x, HasDerivAt H (|h x|) x := fun x => (hha.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hEd : ∀ x, HasDerivAt (fun x => Real.exp (-b * x)) (Real.exp (-b * x) * (-b)) x := fun x => by
    have := ((hasDerivAt_id x).const_mul (-b)).exp
    simpa using this
  have hWd : ∀ x, HasDerivAt W
      (Real.exp (-b * x) * (-b) * Y x + Real.exp (-b * x) * |f x| - a * |h x|) x :=
    fun x => ((hEd x).mul (hYd x)).sub ((hHd x).const_mul a)
  have hWc : Continuous W := by
    have : Differentiable ℝ W := fun x => (hWd x).differentiableAt
    exact this.continuous
  have hanti : AntitoneOn W (Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hWc.continuousOn
      (fun x _ => (hWd x).hasDerivWithinAt) ?_
    intro y hy
    rw [interior_Icc] at hy
    have hy' : y ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self hy
    have h1 := hfh y hy'
    have he0 : 0 < Real.exp (-b * y) := Real.exp_pos _
    have he1 : Real.exp (-b * y) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by nlinarith [hy.1])
    have hah : 0 ≤ a * |h y| := mul_nonneg ha (abs_nonneg _)
    have k1 : Real.exp (-b * y) * (|f y| - a * |h y| - b * Y y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos he0.le (by simp only [hY]; linarith)
    have k2 : a * |h y| * (Real.exp (-b * y) - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hah (by linarith)
    nlinarith [k1, k2]
  have hW0 : W 0 = 0 := by simp [hW, hY, hH]
  have hWx : W x ≤ 0 := by
    have := hanti ⟨le_rfl, zero_le_one⟩ hx hx.1
    linarith
  have hHx : H x ≤ ∫ t in (0:ℝ)..1, |h t| :=
    intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (ae_of_all _ fun t => abs_nonneg (h t)) (hha.intervalIntegrable 0 1)
  have hex : Real.exp (b * x) ≤ Real.exp b := Real.exp_le_exp.2 (by nlinarith [hx.2])
  have hYx : Y x ≤ Real.exp (b * x) * (a * H x) := by
    have e : Real.exp (-b * x) * Real.exp (b * x) = 1 := by
      rw [← Real.exp_add]; simp
    have : Y x = Real.exp (b * x) * (Real.exp (-b * x) * Y x) := by
      rw [← mul_assoc, mul_comm (Real.exp (b * x)), e, one_mul]
    rw [this]
    exact mul_le_mul_of_nonneg_left (by simp only [hW] at hWx; linarith) (Real.exp_pos _).le
  have hH0 : 0 ≤ H x := intervalIntegral.integral_nonneg hx.1 fun t _ => abs_nonneg _
  show Y x ≤ _
  calc Y x ≤ Real.exp (b * x) * (a * H x) := hYx
    _ ≤ Real.exp b * (a * ∫ t in (0:ℝ)..1, |h t|) :=
      mul_le_mul hex (mul_le_mul_of_nonneg_left hHx ha) (mul_nonneg ha hH0) (Real.exp_pos _).le

lemma int01_le_eLpNorm {h : ℝ → ℝ} (hh : Continuous h) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∫ t in (0:ℝ)..1, |h t| ≤ (eLpNorm h p μ01).toReal := by
  have e := eLpNorm_toReal_eq hh (p := 1) le_rfl
  simp only [ENNReal.ofReal_one, div_one, Real.rpow_one] at e
  rw [← e]
  exact eLpNorm_mono_exp hh hp

lemma eLpNorm_absmul {h : ℝ → ℝ} (hh : Continuous h) (A : ℝ) (hA : 0 ≤ A) (p : ℝ≥0∞) :
    (eLpNorm (fun x => A * |h x|) p μ01).toReal = A * (eLpNorm h p μ01).toReal := by
  have e : eLpNorm (fun x => A * |h x|) p μ01 = eLpNorm (A • h) p μ01 :=
    eLpNorm_congr_norm_ae (by fun_prop) (hh.const_smul A).aestronglyMeasurable (ae_of_all _ fun x => by
      simp [Real.norm_eq_abs, abs_mul, abs_of_nonneg hA])
  rw [e, eLpNorm_const_smul, ENNReal.toReal_mul]
  simp [abs_of_nonneg hA]

lemma eLpNorm_le_pw {f h1 h2 : ℝ → ℝ} (hf : Continuous f) (h1c : Continuous h1)
    (h2c : Continuous h2) {A1 A2 B : ℝ} (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hB : 0 ≤ B)
    (hpw : ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ A1 * |h1 x| + A2 * |h2 x| + B) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (eLpNorm f p μ01).toReal ≤
      A1 * (eLpNorm h1 p μ01).toReal + A2 * (eLpNorm h2 p μ01).toReal + B := by
  set F : ℝ → ℝ := fun x => A1 * |h1 x| + A2 * |h2 x| + B with hF
  have hFc : Continuous F := by simp only [hF]; fun_prop
  have hFn : ∀ x, 0 ≤ F x := fun x =>
    add_nonneg (add_nonneg (mul_nonneg hA1 (abs_nonneg _)) (mul_nonneg hA2 (abs_nonneg _))) hB
  have hmono : eLpNorm f p μ01 ≤ eLpNorm F p μ01 := by
    refine eLpNorm_mono_ae hf.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ fun x hx => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hFn x)]
      exact hpw x (Ioc_subset_Icc_self hx)
  have i1 := ENNReal.toReal_mono (memLp_of_continuous hFc p).eLpNorm_lt_top.ne hmono
  have g1c : Continuous fun x => A1 * |h1 x| := by fun_prop
  have g2c : Continuous fun x => A2 * |h2 x| := by fun_prop
  have eF : F = (fun x => A1 * |h1 x|) - (-(fun x => A2 * |h2 x|)) - (fun _ => -B) := by
    funext x; simp only [hF, Pi.sub_apply, Pi.neg_apply]; ring
  rw [eF] at i1
  have t1 := eLpNorm_sub_toReal (f := (fun x => A1 * |h1 x|) - (-(fun x => A2 * |h2 x|)))
    (g := fun _ => -B) (g1c.sub g2c.neg) continuous_const hp
  have t2 := eLpNorm_sub_toReal (f := fun x => A1 * |h1 x|) (g := -(fun x => A2 * |h2 x|))
    g1c g2c.neg hp
  rw [eLpNorm_neg] at t2
  have t3 := eLpNorm_le_sup (continuous_const : Continuous fun _ : ℝ => -B) hB
    (fun x _ => by rw [abs_neg, abs_of_nonneg hB]) p
  have a1 := eLpNorm_absmul h1c A1 hA1 p
  have a2 := eLpNorm_absmul h2c A2 hA2 p
  linarith

theorem volt_Lp {f h : ℝ → ℝ} (hf : Continuous f) (hh : Continuous h) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hfh : ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ a * |h x| + b * ∫ t in (0:ℝ)..x, |f t|)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (eLpNorm f p μ01).toReal ≤ a * (1 + b * Real.exp b) * (eLpNorm h p μ01).toReal := by
  set N := (eLpNorm h p μ01).toReal with hNdef
  have hI := int01_le_eLpNorm hh hp
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hpw : ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ a * |h x| + 0 * |h x| + b * Real.exp b * a * N := by
    intro x hx
    have g := volt_gronwall hf hh ha hb hfh hx
    have : b * ∫ t in (0:ℝ)..x, |f t| ≤ b * Real.exp b * a * N := by
      calc b * ∫ t in (0:ℝ)..x, |f t|
          ≤ b * (Real.exp b * (a * ∫ t in (0:ℝ)..1, |h t|)) := mul_le_mul_of_nonneg_left g hb
        _ ≤ b * (Real.exp b * (a * N)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hI ha) (Real.exp_pos _).le) hb
        _ = b * Real.exp b * a * N := by ring
    linarith [hfh x hx]
  have hc0 : 0 ≤ b * Real.exp b * a * N :=
    mul_nonneg (mul_nonneg (mul_nonneg hb (Real.exp_pos b).le) ha) hN
  have := eLpNorm_le_pw hf hh hh ha le_rfl hc0 hpw hp
  have e : a * (1 + b * Real.exp b) * N = a * N + b * Real.exp b * a * N := by ring
  rw [e]; linarith

/-- Volterra 方程的常数 `C_vol = μ_*⁻¹ (1 + (B_*/μ_*) e^{B_*/μ_*})` -/
noncomputable def Cvol (μs Bs : ℝ) : ℝ := (1 / μs) * (1 + Bs / μs * Real.exp (Bs / μs))

lemma Cvol_pos {μs Bs : ℝ} (hμs : 0 < μs) (hBs : 0 ≤ Bs) : 0 < Cvol μs Bs := by
  unfold Cvol
  exact mul_pos (one_div_pos.2 hμs)
    (by have := mul_nonneg (div_nonneg hBs hμs.le) (Real.exp_pos (Bs / μs)).le; linarith)

/-- 逐点：`|f(x)| ≤ μ_*⁻¹|g(x)| + (B_*/μ_*)∫₀ˣ|f|` -/
lemma volterra_pw {f g μ : ℝ → ℝ} {B : ℝ → ℝ → ℝ} (hf : Continuous f)
    {μs Bs : ℝ} (hμs : 0 < μs) (hμ : ∀ x ∈ Icc (0:ℝ) 1, μs ≤ μ x)
    (hB : ∀ x ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) x, |B x t| ≤ Bs)
    (heq : ∀ x ∈ Icc (0:ℝ) 1, μ x * f x = g x + ∫ t in (0:ℝ)..x, B x t * f t) :
    ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ (1 / μs) * |g x| + Bs / μs * ∫ t in (0:ℝ)..x, |f t| := by
  intro x hx
  have hI : |∫ t in (0:ℝ)..x, B x t * f t| ≤ Bs * ∫ t in (0:ℝ)..x, |f t| := by
    have := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (f := fun t => B x t * f t) (g := fun t => Bs * |f t|) hx.1
      (ae_of_all _ fun t ht => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hB x hx t ⟨ht.1.le, ht.2⟩) (abs_nonneg _))
      ((continuous_const.mul (continuous_abs.comp hf)).intervalIntegrable _ _)
    rwa [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at this
  have h1 : μs * |f x| ≤ |g x| + Bs * ∫ t in (0:ℝ)..x, |f t| := by
    have e := heq x hx
    have : μs * |f x| ≤ |μ x * f x| := by
      rw [abs_mul, abs_of_pos (hμs.trans_le (hμ x hx))]
      exact mul_le_mul_of_nonneg_right (hμ x hx) (abs_nonneg _)
    rw [e] at this
    have ht := norm_add_le (g x) (∫ t in (0:ℝ)..x, B x t * f t)
    simp only [Real.norm_eq_abs] at ht
    linarith
  have h2 : |f x| ≤ (|g x| + Bs * ∫ t in (0:ℝ)..x, |f t|) / μs := by
    rw [le_div_iff₀ hμs, mul_comm]; linarith
  calc |f x| ≤ _ := h2
    _ = _ := by ring

/-- **lem:volterra**（先验估计）：`‖f‖_p ≤ C_vol ‖g‖_p` -/
theorem volterra_Lp {f g μ : ℝ → ℝ} {B : ℝ → ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {μs Bs : ℝ} (hμs : 0 < μs) (hBs : 0 ≤ Bs) (hμ : ∀ x ∈ Icc (0:ℝ) 1, μs ≤ μ x)
    (hB : ∀ x ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) x, |B x t| ≤ Bs)
    (heq : ∀ x ∈ Icc (0:ℝ) 1, μ x * f x = g x + ∫ t in (0:ℝ)..x, B x t * f t)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (eLpNorm f p μ01).toReal ≤ Cvol μs Bs * (eLpNorm g p μ01).toReal := by
  unfold Cvol
  exact volt_Lp hf hg (one_div_pos.2 hμs).le (div_nonneg hBs hμs.le)
    (volterra_pw hf hμs hμ hB heq) hp

end PaperVerify.IM1
