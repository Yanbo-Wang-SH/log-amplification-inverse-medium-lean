import PaperVerify.IM1Volt1
import PaperVerify.BaoStab

/-!
# 补齐（四）：lem:volterra 的一般陈述

`μ` 可测、`μ ≥ μ_* > 0`，`B` 在三角形上可测且 `|B| ≤ B_*`，`𝓑f(x) = ∫₀ˣ B(x,t)f(t)dt`（`Vop`）。
* `volt_apriori`：可积解满足 `|f(x)| ≤ |g(x)|/μ_* + a e^a ‖g‖₁/μ_*`（`a = B_*/μ_*`），
  证明：`Φ(x) = ∫₀ˣ|f|` 连续，`Φ ≤ ‖g‖₁/μ_* + a∫₀ˣΦ`，用 Gronwall；
* `volt_Lp_bound`：`‖f‖_p ≤ C‖g‖_p`（`1 ≤ p ≤ ∞`），`C = (1 + a e^a)/μ_*`；
* `volt_unique`：解唯一；
* `volt_exists`：`g ∈ L^p` 时存在可测解 `f ∈ L^p`（Picard 迭代，`|f_{n+1} − f_n| ≤ c₀aⁿxⁿ/n!`，
  极限方程用控制收敛定理）；
* `volt_stab`：`‖f₁ − f₂‖_p ≤ C(‖g₁ − g₂‖_p + (‖μ₁ − μ₂‖_∞ + ‖B₁ − B₂‖_∞)C‖g₂‖_p)`。
-/

open Real Set MeasureTheory Filter Topology
open scoped ENNReal Nat

namespace PaperVerify.IM1

/-- `𝓑f(x) = ∫₀ˣ B(x,t) f(t) dt` -/
noncomputable def Vop (B : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in Ioc 0 x, B x t * f t

lemma measurable_Vop {B : ℝ → ℝ → ℝ} (hB : Measurable (Function.uncurry B)) {f : ℝ → ℝ}
    (hf : Measurable f) : Measurable (Vop B f) := by
  set S : Set (ℝ × ℝ) := {z | 0 < z.2 ∧ z.2 ≤ z.1} with hSd
  have hS : MeasurableSet S := by
    rw [hSd, Set.setOf_and]
    exact (measurableSet_lt (measurable_const (a := (0:ℝ))) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  set F : ℝ → ℝ → ℝ := fun x t => S.indicator (fun z => B z.1 z.2 * f z.2) (x, t) with hF
  have hFm : StronglyMeasurable (Function.uncurry F) :=
    ((hB.mul (hf.comp measurable_snd)).indicator hS).stronglyMeasurable
  have h1 := hFm.integral_prod_right (ν := (volume : Measure ℝ))
  have e : Vop B f = fun x => ∫ t, F x t := by
    funext x
    unfold Vop
    rw [← integral_indicator measurableSet_Ioc]
    congr 1
    all_goals (funext t; simp only [hF, hSd, Set.indicator_apply, Set.mem_Ioc, Set.mem_setOf_eq])
  rw [e]; exact h1.measurable

section
variable {B : ℝ → ℝ → ℝ} {Bs : ℝ} (hB : Measurable (Function.uncurry B))
  (hBb : ∀ x ∈ Ioc (0:ℝ) 1, ∀ t ∈ Ioc (0:ℝ) x, |B x t| ≤ Bs)
include hB hBb

lemma integrableOn_Bf {f : ℝ → ℝ} (hfi : IntegrableOn f (Ioc 0 1)) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    IntegrableOn (fun t => B x t * f t) (Ioc 0 x) := by
  have hfx : IntegrableOn f (Ioc 0 x) := hfi.mono_set (Ioc_subset_Ioc_right hx.2)
  refine Integrable.bdd_mul (c := Bs) hfx ?_ ?_
  · exact (hB.of_uncurry_left (x := x)).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ fun t ht => by rw [Real.norm_eq_abs]; exact hBb x hx t ht

lemma abs_Vop_le {f : ℝ → ℝ} (hfi : IntegrableOn f (Ioc 0 1)) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    |Vop B f x| ≤ Bs * ∫ t in Ioc 0 x, |f t| := by
  have hfx : IntegrableOn f (Ioc 0 x) := hfi.mono_set (Ioc_subset_Ioc_right hx.2)
  unfold Vop
  calc |∫ t in Ioc 0 x, B x t * f t| ≤ ∫ t in Ioc 0 x, |B x t * f t| := abs_integral_le_integral_abs
    _ ≤ ∫ t in Ioc 0 x, Bs * |f t| := by
        refine setIntegral_mono_on (integrableOn_Bf hB hBb hfi hx).abs (hfx.abs.const_mul Bs)
          measurableSet_Ioc fun t ht => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hBb x hx t ht) (abs_nonneg _)
    _ = Bs * ∫ t in Ioc 0 x, |f t| := integral_const_mul _ _

lemma Vop_sub {f g : ℝ → ℝ} (hfi : IntegrableOn f (Ioc 0 1)) (hgi : IntegrableOn g (Ioc 0 1))
    {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) : Vop B f x - Vop B g x = Vop B (fun t => f t - g t) x := by
  unfold Vop
  rw [← integral_sub (integrableOn_Bf hB hBb hfi hx) (integrableOn_Bf hB hBb hgi hx)]
  congr 1; funext t; ring

end

/-- `∫_{(0,x]} |f| = ∫₀ˣ 1_{(0,1]}|f|`，`x ∈ [0,1]` -/
lemma setInt_eq_prim {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∫ t in Ioc 0 x, |f t| = ∫ t in (0:ℝ)..x, (Ioc (0:ℝ) 1).indicator (fun t => |f t|) t := by
  rw [intervalIntegral.integral_of_le hx.1]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  rw [Set.indicator_of_mem (show t ∈ Ioc (0:ℝ) 1 from ⟨ht.1, ht.2.trans hx.2⟩)]

/-- **先验估计** -/
theorem volt_apriori {B : ℝ → ℝ → ℝ} {Bs μs : ℝ} (hB : Measurable (Function.uncurry B))
    (hBb : ∀ x ∈ Ioc (0:ℝ) 1, ∀ t ∈ Ioc (0:ℝ) x, |B x t| ≤ Bs) (hBs : 0 ≤ Bs) (hμs : 0 < μs)
    {μ f G : ℝ → ℝ} (hμ : ∀ x ∈ Ioc (0:ℝ) 1, μs ≤ μ x) (hfi : IntegrableOn f (Ioc 0 1))
    (hGi : IntegrableOn G (Ioc 0 1)) (heq : ∀ x ∈ Ioc (0:ℝ) 1, μ x * f x = G x + Vop B f x) :
    ∀ x ∈ Ioc (0:ℝ) 1, |f x| ≤ |G x| / μs +
      Bs / μs * Real.exp (Bs / μs) * ((∫ t in Ioc 0 1, |G t|) / μs) := by
  set a := Bs / μs with ha
  have ha0 : 0 ≤ a := div_nonneg hBs hμs.le
  set γ := (∫ t in Ioc 0 1, |G t|) / μs with hγ
  have hγ0 : 0 ≤ γ := div_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ => abs_nonneg _) hμs.le
  set Ft := (Ioc (0:ℝ) 1).indicator (fun t => |f t|) with hFt
  set Gt := (Ioc (0:ℝ) 1).indicator (fun t => |G t|) with hGt
  have hFti : Integrable Ft := (integrable_indicator_iff measurableSet_Ioc).2 hfi.abs
  have hGti : Integrable Gt := (integrable_indicator_iff measurableSet_Ioc).2 hGi.abs
  set Φ : ℝ → ℝ := fun x => ∫ t in (0:ℝ)..x, Ft t with hΦ
  have hΦc : Continuous Φ := intervalIntegral.continuous_primitive (fun _ _ => hFti.intervalIntegrable) 0
  -- 逐点
  have hpt : ∀ x ∈ Ioc (0:ℝ) 1, |f x| ≤ |G x| / μs + a * Φ x := by
    intro x hx
    have hμx : 0 < μ x := lt_of_lt_of_le hμs (hμ x hx)
    have hfx : f x = (G x + Vop B f x) / μ x := by rw [← heq x hx]; field_simp
    have hV := abs_Vop_le hB hBb hfi hx
    rw [setInt_eq_prim ⟨hx.1.le, hx.2⟩] at hV
    rw [hfx, abs_div, abs_of_pos hμx, div_le_iff₀ hμx]
    have h1 : |G x + Vop B f x| ≤ |G x| + Bs * Φ x := (abs_add_le _ _).trans (by linarith)
    have hΦ0 : 0 ≤ Φ x := intervalIntegral.integral_nonneg hx.1.le fun t _ => by
      simp only [hFt]; exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
    have h2 : |G x| + Bs * Φ x ≤ (|G x| / μs + a * Φ x) * μ x := by
      have e : (|G x| / μs + a * Φ x) * μs = |G x| + Bs * Φ x := by rw [ha]; field_simp
      have h3 : 0 ≤ |G x| / μs + a * Φ x := by positivity
      nlinarith [mul_le_mul_of_nonneg_left (hμ x hx) h3]
    linarith
  -- Gronwall
  have hkey : ∀ x ∈ Icc (0:ℝ) 1, Φ x ≤ γ + a * ∫ t in (0:ℝ)..x, Φ t := by
    intro x hx
    have hle : ∀ t ∈ Icc (0:ℝ) x, Ft t ≤ Gt t / μs + a * Φ t := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with h0 | hpos
      · subst h0
        simp [hFt, hGt, hΦ]
      · have ht1 : t ∈ Ioc (0:ℝ) 1 := ⟨hpos, ht.2.trans hx.2⟩
        simp only [hFt, hGt, Set.indicator_of_mem ht1]
        exact hpt t ht1
    have hint1 : IntervalIntegrable (fun t => Gt t / μs + a * Φ t) volume 0 x :=
      (hGti.intervalIntegrable.div_const μs).add (hΦc.intervalIntegrable _ _ |>.const_mul a)
    have h1 : Φ x ≤ ∫ t in (0:ℝ)..x, (Gt t / μs + a * Φ t) :=
      intervalIntegral.integral_mono_on hx.1 hFti.intervalIntegrable hint1 hle
    rw [intervalIntegral.integral_add (hGti.intervalIntegrable.div_const μs)
      ((hΦc.intervalIntegrable _ _).const_mul a), intervalIntegral.integral_div,
      intervalIntegral.integral_const_mul] at h1
    have h2 : ∫ t in (0:ℝ)..x, Gt t ≤ ∫ t in Ioc 0 1, |G t| := by
      rw [intervalIntegral.integral_of_le hx.1]
      calc ∫ t in Ioc 0 x, Gt t ≤ ∫ t in Ioc 0 1, Gt t :=
            setIntegral_mono_set hGti.integrableOn
              (ae_of_all _ fun t => Set.indicator_nonneg (fun _ _ => abs_nonneg _) t)
              (ae_of_all _ (Ioc_subset_Ioc_right hx.2))
        _ = ∫ t in Ioc 0 1, |G t| := setIntegral_congr_fun measurableSet_Ioc fun t ht => by
            simp only [hGt, Set.indicator_of_mem ht]
    have h3 : (∫ t in (0:ℝ)..x, Gt t) / μs ≤ γ := div_le_div_of_nonneg_right h2 hμs.le
    linarith
  have hg := Bao.gronwall01 hΦc hγ0 ha0 hkey
  intro x hx
  have hΦx := hg x ⟨hx.1.le, hx.2⟩
  have hex : Real.exp (a * x) ≤ Real.exp a := Real.exp_le_exp.2 (by nlinarith [hx.2])
  have h4 : a * Φ x ≤ a * Real.exp a * γ := by
    have := mul_le_mul_of_nonneg_left (hΦx.trans (mul_le_mul_of_nonneg_left hex hγ0)) ha0
    linarith
  linarith [hpt x hx]

/-- **唯一性** -/
theorem volt_unique {B : ℝ → ℝ → ℝ} {Bs μs : ℝ} (hB : Measurable (Function.uncurry B))
    (hBb : ∀ x ∈ Ioc (0:ℝ) 1, ∀ t ∈ Ioc (0:ℝ) x, |B x t| ≤ Bs) (hBs : 0 ≤ Bs) (hμs : 0 < μs)
    {μ g f₁ f₂ : ℝ → ℝ} (hμ : ∀ x ∈ Ioc (0:ℝ) 1, μs ≤ μ x)
    (hf₁ : IntegrableOn f₁ (Ioc 0 1)) (hf₂ : IntegrableOn f₂ (Ioc 0 1))
    (h₁ : ∀ x ∈ Ioc (0:ℝ) 1, μ x * f₁ x = g x + Vop B f₁ x)
    (h₂ : ∀ x ∈ Ioc (0:ℝ) 1, μ x * f₂ x = g x + Vop B f₂ x) :
    ∀ x ∈ Ioc (0:ℝ) 1, f₁ x = f₂ x := by
  have hw : IntegrableOn (fun t => f₁ t - f₂ t) (Ioc 0 1) := hf₁.sub hf₂
  have heq : ∀ x ∈ Ioc (0:ℝ) 1, μ x * (f₁ x - f₂ x) = (fun _ => (0:ℝ)) x + Vop B (fun t => f₁ t - f₂ t) x :=
    fun x hx => by
      rw [← Vop_sub hB hBb hf₁ hf₂ hx, mul_sub, h₁ x hx, h₂ x hx]; ring
  have := volt_apriori hB hBb hBs hμs hμ hw integrableOn_zero heq
  intro x hx
  have h := this x hx
  have h' : |f₁ x - f₂ x| ≤ 0 := by simpa using h
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h')

/-- 常数 `C = (1 + a e^a)/μ_*` -/
noncomputable def CvolG (μs Bs : ℝ) : ℝ := (1 + Bs / μs * Real.exp (Bs / μs)) / μs

/-- **`L^p` 界** -/
theorem volt_Lp_bound {B : ℝ → ℝ → ℝ} {Bs μs : ℝ} (hB : Measurable (Function.uncurry B))
    (hBb : ∀ x ∈ Ioc (0:ℝ) 1, ∀ t ∈ Ioc (0:ℝ) x, |B x t| ≤ Bs) (hBs : 0 ≤ Bs) (hμs : 0 < μs)
    {μ f G : ℝ → ℝ} (hμ : ∀ x ∈ Ioc (0:ℝ) 1, μs ≤ μ x) (hfm : AEStronglyMeasurable f μ01)
    (hfi : IntegrableOn f (Ioc 0 1)) {p : ℝ≥0∞} (hp : 1 ≤ p) (hG : MemLp G p μ01)
    (heq : ∀ x ∈ Ioc (0:ℝ) 1, μ x * f x = G x + Vop B f x) :
    MemLp f p μ01 ∧ (eLpNorm f p μ01).toReal ≤ CvolG μs Bs * (eLpNorm G p μ01).toReal := by
  have hGi : IntegrableOn G (Ioc 0 1) := hG.integrable hp
  have hpt := volt_apriori hB hBb hBs hμs hμ hfi hGi heq
  set a := Bs / μs with ha
  set c := a * Real.exp a * ((∫ t in Ioc 0 1, |G t|) / μs) with hc
  have hc0 : 0 ≤ c := by
    have : 0 ≤ (∫ t in Ioc 0 1, |G t|) / μs :=
      div_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ => abs_nonneg _) hμs.le
    positivity
  set H : ℝ → ℝ := fun x => |G x| / μs + c with hH
  have hG1 : MemLp (fun x => |G x| / μs) p μ01 := by
    rw [show (fun x => |G x| / μs) = fun x => 1 / μs * ‖G x‖ from
      funext fun x => by rw [Real.norm_eq_abs]; ring]
    exact hG.norm.const_mul _
  have hG1m : AEStronglyMeasurable (fun x => |G x| / μs) μ01 := hG1.aestronglyMeasurable
  have hHm : MemLp H p μ01 := hG1.add (memLp_const c)
  have hfle : ∀ᵐ x ∂μ01, ‖f x‖ ≤ ‖H x‖ := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ fun x hx => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ H x)]
      exact hpt x hx
  have hfLp : MemLp f p μ01 := hHm.of_le hfm hfle
  refine ⟨hfLp, ?_⟩
  -- ‖f‖ ≤ ‖|G|/μs‖ + ‖c‖ ≤ ‖G‖/μs + c，且 ‖G‖₁ ≤ ‖G‖_p
  have h1 : eLpNorm f p μ01 ≤ eLpNorm H p μ01 := eLpNorm_mono_ae hfm hfle
  have h2 : eLpNorm H p μ01 ≤ eLpNorm (fun x => |G x| / μs) p μ01 + eLpNorm (fun _ => c) p μ01 :=
    eLpNorm_add_le (f := fun x => |G x| / μs) (g := fun _ => c) hp
  have h3 : eLpNorm (fun x => |G x| / μs) p μ01 = ENNReal.ofReal (1 / μs) * eLpNorm G p μ01 := by
    have e : (fun x => |G x| / μs) = (1 / μs) • (fun x => ‖G x‖) := by
      funext x; simp [Real.norm_eq_abs]; ring
    rw [e, eLpNorm_const_smul, eLpNorm_norm (f := G), Real.eNorm_eq_ofReal (by positivity)]
    all_goals first | exact hG.aestronglyMeasurable | exact hG.aestronglyMeasurable.norm
  have h4 : (eLpNorm (fun _ => c) p μ01).toReal ≤ c :=
    eLpNorm_le_sup continuous_const hc0 (fun x _ => by rw [abs_of_nonneg hc0]) p
  have hGfin := hG.eLpNorm_ne_top
  have hcfin : eLpNorm (fun _ => c) p μ01 ≠ ⊤ := (memLp_const c).eLpNorm_ne_top
  have hAfin : eLpNorm (fun x => |G x| / μs) p μ01 ≠ ⊤ := by
    rw [h3]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hGfin
  have h5 : (eLpNorm f p μ01).toReal ≤ (1 / μs) * (eLpNorm G p μ01).toReal + c := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hAfin, hcfin⟩) (h1.trans h2)
    rw [ENNReal.toReal_add hAfin hcfin, h3, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)] at this
    linarith
  -- ∫|G| ≤ ‖G‖_p
  have h6 : ∫ t in Ioc 0 1, |G t| ≤ (eLpNorm G p μ01).toReal := by
    have e : ∫ t in Ioc 0 1, |G t| = (eLpNorm G 1 μ01).toReal := by
      have := integral_norm_eq_lintegral_eNorm (μ := μ01) hG.aestronglyMeasurable
      simp only [Real.norm_eq_abs] at this
      rw [this, ← eLpNorm_one_eq_lintegral_eNorm]
      all_goals exact hG.aestronglyMeasurable
    rw [e]
    exact ENNReal.toReal_mono hGfin (eLpNorm_le_eLpNorm_of_exponent_le hp)
  have h7 : c ≤ a * Real.exp a * ((eLpNorm G p μ01).toReal / μs) := by
    rw [hc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h6 hμs.le) (by positivity)
  unfold CvolG
  rw [← ha]
  have e : (1 + a * Real.exp a) / μs * (eLpNorm G p μ01).toReal =
      1 / μs * (eLpNorm G p μ01).toReal + a * Real.exp a * ((eLpNorm G p μ01).toReal / μs) := by
    field_simp
  linarith

/-- Picard 迭代 `f₀ = g/μ`，`f_{n+1} = (g + 𝓑f_n)/μ`（都限制在 `(0,1]` 上） -/
noncomputable def picard (μ g : ℝ → ℝ) (B : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => (Ioc (0:ℝ) 1).indicator fun x => g x / μ x
  | n + 1 => (Ioc (0:ℝ) 1).indicator fun x => (g x + Vop B (picard μ g B n) x) / μ x

lemma picard_zero (μ g : ℝ → ℝ) (B : ℝ → ℝ → ℝ) :
    picard μ g B 0 = (Ioc (0:ℝ) 1).indicator fun x => g x / μ x := rfl

lemma picard_succ (μ g : ℝ → ℝ) (B : ℝ → ℝ → ℝ) (n : ℕ) :
    picard μ g B (n + 1) = (Ioc (0:ℝ) 1).indicator fun x => (g x + Vop B (picard μ g B n) x) / μ x := rfl

/-- **存在性** -/
theorem volt_exists {B : ℝ → ℝ → ℝ} {Bs μs : ℝ} (hB : Measurable (Function.uncurry B))
    (hBb : ∀ x ∈ Ioc (0:ℝ) 1, ∀ t ∈ Ioc (0:ℝ) x, |B x t| ≤ Bs) (hBs : 0 ≤ Bs) (hμs : 0 < μs)
    {μ g : ℝ → ℝ} (hμm : Measurable μ) (hgm : Measurable g) (hμ : ∀ x ∈ Ioc (0:ℝ) 1, μs ≤ μ x)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hg : MemLp g p μ01) :
    ∃ f : ℝ → ℝ, Measurable f ∧ IntegrableOn f (Ioc 0 1) ∧ MemLp f p μ01 ∧
      ∀ x ∈ Ioc (0:ℝ) 1, μ x * f x = g x + Vop B f x := by
  set P := picard μ g B with hPd
  have hgi : IntegrableOn g (Ioc 0 1) := hg.integrable hp
  set a := Bs / μs with ha
  have ha0 : 0 ≤ a := div_nonneg hBs hμs.le
  have hμx : ∀ x ∈ Ioc (0:ℝ) 1, 0 < μ x := fun x hx => lt_of_lt_of_le hμs (hμ x hx)
  have hPm : ∀ n, Measurable (P n) := by
    intro n
    induction n with
    | zero => rw [hPd, picard_zero]; exact (hgm.div hμm).indicator measurableSet_Ioc
    | succ n ih =>
      rw [hPd, picard_succ]
      exact ((hgm.add (measurable_Vop hB ih)).div hμm).indicator measurableSet_Ioc
  have hPi : ∀ n, IntegrableOn (P n) (Ioc 0 1) := by
    intro n
    induction n with
    | zero =>
      refine Integrable.mono' (hgi.abs.div_const μs) (hPm 0).aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine ae_of_all _ fun x hx => ?_
      rw [hPd, picard_zero, Set.indicator_of_mem hx, Real.norm_eq_abs, abs_div,
        abs_of_pos (hμx x hx)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hμs (hμ x hx)
    | succ n ih =>
      refine Integrable.mono' ((hgi.abs.div_const μs).add
        (integrable_const (a * ∫ t in Ioc 0 1, |P n t|))) (hPm (n + 1)).aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine ae_of_all _ fun x hx => ?_
      rw [hPd, picard_succ, Set.indicator_of_mem hx, Real.norm_eq_abs, abs_div,
        abs_of_pos (hμx x hx), div_le_iff₀ (hμx x hx)]
      have hV := abs_Vop_le hB hBb ih hx
      have hI : ∫ t in Ioc 0 x, |P n t| ≤ ∫ t in Ioc 0 1, |P n t| :=
        setIntegral_mono_set ih.abs (ae_of_all _ fun t => abs_nonneg _)
          (ae_of_all _ (Ioc_subset_Ioc_right hx.2))
      have hI0 : 0 ≤ ∫ t in Ioc 0 1, |P n t| := setIntegral_nonneg measurableSet_Ioc fun _ _ => abs_nonneg _
      have h1 : |g x + Vop B (P n) x| ≤ |g x| + Bs * ∫ t in Ioc 0 1, |P n t| :=
        (abs_add_le _ _).trans (by nlinarith)
      have h2 : |g x| + Bs * ∫ t in Ioc 0 1, |P n t| ≤
          (|g x| / μs + a * ∫ t in Ioc 0 1, |P n t|) * μ x := by
        have e : (|g x| / μs + a * ∫ t in Ioc 0 1, |P n t|) * μs = |g x| + Bs * ∫ t in Ioc 0 1, |P n t| := by
          rw [ha]; field_simp
        have h3 : 0 ≤ |g x| / μs + a * ∫ t in Ioc 0 1, |P n t| := by positivity
        nlinarith [mul_le_mul_of_nonneg_left (hμ x hx) h3]
      simp only [Pi.add_apply]
      linarith
  set c0 := a * ∫ t in Ioc 0 1, |P 0 t| with hc0d
  have hc0 : 0 ≤ c0 := mul_nonneg ha0 (setIntegral_nonneg measurableSet_Ioc fun _ _ => abs_nonneg _)
  -- 相邻两项之差
  have hd : ∀ n, ∀ x ∈ Ioc (0:ℝ) 1, |P (n + 1) x - P n x| ≤ c0 * a ^ n * x ^ n / n ! := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have e : P 1 x - P 0 x = Vop B (P 0) x / μ x := by
        rw [hPd, picard_succ, picard_zero, Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        field_simp; ring
      rw [e, abs_div, abs_of_pos (hμx x hx), div_le_iff₀ (hμx x hx)]
      have hV := abs_Vop_le hB hBb (hPi 0) hx
      have hI : ∫ t in Ioc 0 x, |P 0 t| ≤ ∫ t in Ioc 0 1, |P 0 t| :=
        setIntegral_mono_set (hPi 0).abs (ae_of_all _ fun t => abs_nonneg _)
          (ae_of_all _ (Ioc_subset_Ioc_right hx.2))
      have e2 : c0 * a ^ 0 * x ^ 0 / (0:ℕ)! * μ x = a * (∫ t in Ioc 0 1, |P 0 t|) * μ x := by
        rw [hc0d]; simp
      rw [e2]
      have h3 : Bs * ∫ t in Ioc 0 1, |P 0 t| ≤ a * (∫ t in Ioc 0 1, |P 0 t|) * μ x := by
        have : a * μs = Bs := by rw [ha]; field_simp
        have hI0 : 0 ≤ ∫ t in Ioc 0 1, |P 0 t| := setIntegral_nonneg measurableSet_Ioc fun _ _ => abs_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left (hμ x hx) (mul_nonneg ha0 hI0)]
      nlinarith
    | succ n ih =>
      intro x hx
      have hdi : IntegrableOn (fun t => P (n + 1) t - P n t) (Ioc 0 1) := (hPi (n + 1)).sub (hPi n)
      have e : P (n + 2) x - P (n + 1) x = Vop B (fun t => P (n + 1) t - P n t) x / μ x := by
        rw [← Vop_sub hB hBb (hPi (n + 1)) (hPi n) hx]
        rw [hPd, picard_succ, picard_succ μ g B n, Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        field_simp; ring
      rw [e, abs_div, abs_of_pos (hμx x hx), div_le_iff₀ (hμx x hx)]
      have hV := abs_Vop_le hB hBb hdi hx
      have hpoly : ∫ t in Ioc 0 x, c0 * a ^ n * t ^ n / n ! = c0 * a ^ n * x ^ (n + 1) / (n + 1) ! := by
        rw [← intervalIntegral.integral_of_le hx.1.le]
        have : (fun t : ℝ => c0 * a ^ n * t ^ n / n !) = fun t => (c0 * a ^ n / n !) * t ^ n := by
          funext t; ring
        rw [this, intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
        push_cast; field_simp; ring
      have hI : ∫ t in Ioc 0 x, |P (n + 1) t - P n t| ≤ ∫ t in Ioc 0 x, c0 * a ^ n * t ^ n / n ! := by
        refine setIntegral_mono_on (hdi.mono_set (Ioc_subset_Ioc_right hx.2)).abs ?_ measurableSet_Ioc
          fun t ht => ih t ⟨ht.1, ht.2.trans hx.2⟩
        exact (Continuous.integrableOn_Ioc (by fun_prop))
      rw [hpoly] at hI
      have hx0 : 0 ≤ x ^ (n + 1) := pow_nonneg hx.1.le _
      have h3 : Bs * (c0 * a ^ n * x ^ (n + 1) / (n + 1) !) ≤
          c0 * a ^ (n + 1) * x ^ (n + 1) / (n + 1) ! * μ x := by
        have : a * μs = Bs := by rw [ha]; field_simp
        have hq : 0 ≤ c0 * a ^ n * x ^ (n + 1) / (n + 1) ! := by positivity
        have e3 : c0 * a ^ (n + 1) * x ^ (n + 1) / (n + 1) ! * μ x =
            a * μ x * (c0 * a ^ n * x ^ (n + 1) / (n + 1) !) := by ring
        rw [e3, ← this]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hμ x hx) ha0) hq
      have h4 := mul_le_mul_of_nonneg_left hI hBs
      linarith
  have hd' : ∀ n x, |P (n + 1) x - P n x| ≤ c0 * (a ^ n / n !) := by
    intro n x
    by_cases hx : x ∈ Ioc (0:ℝ) 1
    · refine (hd n x hx).trans ?_
      have hxn : x ^ n ≤ 1 := pow_le_one₀ hx.1.le hx.2
      have : c0 * a ^ n * x ^ n / n ! ≤ c0 * a ^ n * 1 / n ! :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxn (by positivity)) (by positivity)
      rw [mul_one] at this; linarith [show c0 * a ^ n / n ! = c0 * (a ^ n / n !) by ring]
    · have h0 : ∀ k, P k x = 0 := fun k => by
        cases k with
        | zero => rw [hPd, picard_zero, Set.indicator_of_notMem hx]
        | succ k => rw [hPd, picard_succ, Set.indicator_of_notMem hx]
      rw [h0, h0, sub_self, abs_zero]; positivity
  have hsumm : Summable fun n => c0 * (a ^ n / n !) := (Real.summable_pow_div_factorial a).mul_left c0
  have hsum : ∀ x, Summable fun n => P (n + 1) x - P n x := fun x =>
    Summable.of_norm_bounded (g := fun n => c0 * (a ^ n / n !)) hsumm
      (fun n => by rw [Real.norm_eq_abs]; exact hd' n x)
  set f : ℝ → ℝ := fun x => P 0 x + ∑' n, (P (n + 1) x - P n x) with hfd
  have hPsum : ∀ n x, P n x = P 0 x + ∑ k ∈ Finset.range n, (P (k + 1) x - P k x) := fun n x => by
    rw [Finset.sum_range_sub (fun k => P k x)]; ring
  have htend : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 (f x)) := fun x => by
    have := ((hsum x).hasSum.tendsto_sum_nat).const_add (P 0 x)
    simp only [← hPsum] at this
    exact this
  have hfm : Measurable f := measurable_of_tendsto_metrizable hPm (tendsto_pi_nhds.2 htend)
  have hPb : ∀ n x, |P n x - P 0 x| ≤ c0 * Real.exp a := by
    intro n x
    rw [hPsum n x, add_sub_cancel_left]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => hd' k x).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg ha0 n) hc0
  have hfb : ∀ x, |f x - P 0 x| ≤ c0 * Real.exp a := fun x =>
    le_of_tendsto (((htend x).sub tendsto_const_nhds).abs) (Eventually.of_forall fun n => hPb n x)
  have hfi : IntegrableOn f (Ioc 0 1) := by
    refine Integrable.mono' ((hPi 0).abs.add (integrable_const (c0 * Real.exp a)))
      hfm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    have := hfb x
    have := abs_sub_abs_le_abs_sub (f x) (P 0 x)
    simp only [Pi.add_apply]; linarith
  have heq : ∀ x ∈ Ioc (0:ℝ) 1, μ x * f x = g x + Vop B f x := by
    intro x hx
    have hstep : ∀ n, μ x * P (n + 1) x = g x + Vop B (P n) x := fun n => by
      rw [hPd, picard_succ, Set.indicator_of_mem hx]; field_simp [(hμx x hx).ne']
    have hL : Tendsto (fun n => μ x * P (n + 1) x) atTop (𝓝 (μ x * f x)) :=
      ((htend x).comp (tendsto_add_atTop_nat 1)).const_mul _
    have hR : Tendsto (fun n => g x + Vop B (P n) x) atTop (𝓝 (g x + Vop B f x)) := by
      refine tendsto_const_nhds.add ?_
      unfold Vop
      refine tendsto_integral_of_dominated_convergence (fun t => Bs * (|P 0 t| + c0 * Real.exp a))
        (fun n => ((hB.of_uncurry_left (x := x)).mul (hPm n)).aestronglyMeasurable) ?_ ?_ ?_
      · exact (((hPi 0).mono_set (Ioc_subset_Ioc_right hx.2)).abs.add
          (integrable_const (c0 * Real.exp a))).const_mul Bs
      · intro n
        rw [ae_restrict_iff' measurableSet_Ioc]
        refine ae_of_all _ fun t ht => ?_
        rw [Real.norm_eq_abs, abs_mul]
        have h1 := hBb x hx t ht
        have h2 : |P n t| ≤ |P 0 t| + c0 * Real.exp a := by
          have := hPb n t; have := abs_sub_abs_le_abs_sub (P n t) (P 0 t); linarith
        exact mul_le_mul h1 h2 (abs_nonneg _) hBs
      · exact ae_of_all _ fun t => ((htend t).const_mul (B x t))
    have hL' : Tendsto (fun n => μ x * P (n + 1) x) atTop (𝓝 (g x + Vop B f x)) := by
      simp only [hstep]; exact hR
    exact tendsto_nhds_unique hL hL'
  exact ⟨f, hfm, hfi, (volt_Lp_bound hB hBb hBs hμs hμ hfm.aestronglyMeasurable hfi hp hg heq).1, heq⟩

lemma Vop_sub_kernel {B₁ B₂ : ℝ → ℝ → ℝ} {Bs : ℝ} (hB₁ : Measurable (Function.uncurry B₁))
    (hB₁b : ∀ x ∈ Ioc (0:ℝ) 1, ∀ t ∈ Ioc (0:ℝ) x, |B₁ x t| ≤ Bs) (hB₂ : Measurable (Function.uncurry B₂))
    (hB₂b : ∀ x ∈ Ioc (0:ℝ) 1, ∀ t ∈ Ioc (0:ℝ) x, |B₂ x t| ≤ Bs) {f : ℝ → ℝ}
    (hfi : IntegrableOn f (Ioc 0 1)) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    Vop B₁ f x - Vop B₂ f x = Vop (fun x t => B₁ x t - B₂ x t) f x := by
  unfold Vop
  rw [← integral_sub (integrableOn_Bf hB₁ hB₁b hfi hx) (integrableOn_Bf hB₂ hB₂b hfi hx)]
  congr 1; funext t; ring

/-- **稳定性**：`‖f₁ − f₂‖_p ≤ C(‖g₁ − g₂‖_p + (‖μ₁ − μ₂‖_∞ + ‖B₁ − B₂‖_∞) C‖g₂‖_p)` -/
theorem volt_stab {B₁ B₂ : ℝ → ℝ → ℝ} {Bs μs dμ dB : ℝ}
    (hB₁ : Measurable (Function.uncurry B₁)) (hB₂ : Measurable (Function.uncurry B₂))
    (hB₁b : ∀ x ∈ Ioc (0:ℝ) 1, ∀ t ∈ Ioc (0:ℝ) x, |B₁ x t| ≤ Bs)
    (hB₂b : ∀ x ∈ Ioc (0:ℝ) 1, ∀ t ∈ Ioc (0:ℝ) x, |B₂ x t| ≤ Bs) (hBs : 0 ≤ Bs) (hμs : 0 < μs)
    {μ₁ μ₂ g₁ g₂ f₁ f₂ : ℝ → ℝ} (hμ₁m : Measurable μ₁) (hμ₂m : Measurable μ₂)
    (hμ₁ : ∀ x ∈ Ioc (0:ℝ) 1, μs ≤ μ₁ x) (hμ₂ : ∀ x ∈ Ioc (0:ℝ) 1, μs ≤ μ₂ x)
    (hf₁m : Measurable f₁) (hf₂m : Measurable f₂)
    (hf₁ : IntegrableOn f₁ (Ioc 0 1)) (hf₂ : IntegrableOn f₂ (Ioc 0 1))
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hg₁ : MemLp g₁ p μ01) (hg₂ : MemLp g₂ p μ01)
    (h₁ : ∀ x ∈ Ioc (0:ℝ) 1, μ₁ x * f₁ x = g₁ x + Vop B₁ f₁ x)
    (h₂ : ∀ x ∈ Ioc (0:ℝ) 1, μ₂ x * f₂ x = g₂ x + Vop B₂ f₂ x)
    (hdμ : ∀ x ∈ Ioc (0:ℝ) 1, |μ₁ x - μ₂ x| ≤ dμ)
    (hdB : ∀ x ∈ Ioc (0:ℝ) 1, ∀ t ∈ Ioc (0:ℝ) x, |B₁ x t - B₂ x t| ≤ dB) (hdμ0 : 0 ≤ dμ) (hdB0 : 0 ≤ dB) :
    (eLpNorm (fun x => f₁ x - f₂ x) p μ01).toReal ≤
      CvolG μs Bs * ((eLpNorm (fun x => g₁ x - g₂ x) p μ01).toReal +
        (dμ + dB) * (CvolG μs Bs * (eLpNorm g₂ p μ01).toReal)) := by
  set C := CvolG μs Bs with hC
  have hC0 : 0 ≤ C := by rw [hC]; unfold CvolG; positivity
  -- `f₂` 的界
  obtain ⟨hf₂Lp, hf₂b⟩ := volt_Lp_bound hB₂ hB₂b hBs hμs hμ₂ hf₂m.aestronglyMeasurable hf₂ hp hg₂ h₂
  have hBd : Measurable (Function.uncurry fun x t => B₁ x t - B₂ x t) := hB₁.sub hB₂
  have hBdb : ∀ x ∈ Ioc (0:ℝ) 1, ∀ t ∈ Ioc (0:ℝ) x, |(fun x t => B₁ x t - B₂ x t) x t| ≤ dB := hdB
  set N₁ := ∫ t in Ioc 0 1, |f₂ t| with hN₁
  have hN₁0 : 0 ≤ N₁ := setIntegral_nonneg measurableSet_Ioc fun _ _ => abs_nonneg _
  -- 方程 `μ₁ w = G + 𝓑₁ w`
  set G : ℝ → ℝ := fun x => (g₁ x - g₂ x) + (μ₂ x - μ₁ x) * f₂ x +
    Vop (fun x t => B₁ x t - B₂ x t) f₂ x with hGd
  have heq : ∀ x ∈ Ioc (0:ℝ) 1, μ₁ x * (f₁ x - f₂ x) = G x + Vop B₁ (fun t => f₁ t - f₂ t) x := by
    intro x hx
    rw [← Vop_sub hB₁ hB₁b hf₁ hf₂ hx, hGd]
    simp only
    rw [← Vop_sub_kernel hB₁ hB₁b hB₂ hB₂b hf₂ hx]
    have e1 := h₁ x hx
    have e2 := h₂ x hx
    linarith
  -- `G ∈ L^p` 与 `‖G‖_p` 的界
  have hAm : MemLp (fun x => g₁ x - g₂ x) p μ01 := hg₁.sub hg₂
  have hBm' : AEStronglyMeasurable (fun x => (μ₂ x - μ₁ x) * f₂ x) μ01 :=
    ((hμ₂m.sub hμ₁m).mul hf₂m).aestronglyMeasurable
  have hBle : ∀ᵐ x ∂μ01, ‖(μ₂ x - μ₁ x) * f₂ x‖ ≤ ‖dμ * f₂ x‖ := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ fun x hx => ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hdμ0, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (hdμ x hx) (abs_nonneg _)
  have hBLp : MemLp (fun x => (μ₂ x - μ₁ x) * f₂ x) p μ01 := (hf₂Lp.const_mul dμ).of_le hBm' hBle
  have hVm : AEStronglyMeasurable (Vop (fun x t => B₁ x t - B₂ x t) f₂) μ01 :=
    (measurable_Vop hBd hf₂m).aestronglyMeasurable
  have hVle : ∀ᵐ x ∂μ01, ‖Vop (fun x t => B₁ x t - B₂ x t) f₂ x‖ ≤ ‖(fun _ : ℝ => dB * N₁) x‖ := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ fun x hx => ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hdB0 hN₁0)]
    refine (abs_Vop_le hBd hBdb hf₂ hx).trans (mul_le_mul_of_nonneg_left ?_ hdB0)
    exact setIntegral_mono_set hf₂.abs (ae_of_all _ fun t => abs_nonneg _)
      (ae_of_all _ (Ioc_subset_Ioc_right hx.2))
  have hVLp : MemLp (Vop (fun x t => B₁ x t - B₂ x t) f₂) p μ01 := (memLp_const _).of_le hVm hVle
  have hGLp : MemLp G p μ01 := (hAm.add hBLp).add hVLp
  have hw := (volt_Lp_bound hB₁ hB₁b hBs hμs hμ₁ (hf₁m.sub hf₂m).aestronglyMeasurable (hf₁.sub hf₂)
    hp hGLp heq).2
  -- 三角不等式
  have hT : eLpNorm G p μ01 ≤ eLpNorm (fun x => g₁ x - g₂ x) p μ01 +
      eLpNorm (fun x => (μ₂ x - μ₁ x) * f₂ x) p μ01 +
      eLpNorm (Vop (fun x t => B₁ x t - B₂ x t) f₂) p μ01 := by
    have h1 := eLpNorm_add_le (μ := μ01) (f := (fun x => g₁ x - g₂ x) + fun x => (μ₂ x - μ₁ x) * f₂ x)
      (g := Vop (fun x t => B₁ x t - B₂ x t) f₂) hp
    have h2 := eLpNorm_add_le (μ := μ01) (f := fun x => g₁ x - g₂ x) (g := fun x => (μ₂ x - μ₁ x) * f₂ x) hp
    calc eLpNorm G p μ01 ≤ eLpNorm ((fun x => g₁ x - g₂ x) + fun x => (μ₂ x - μ₁ x) * f₂ x) p μ01 +
          eLpNorm (Vop (fun x t => B₁ x t - B₂ x t) f₂) p μ01 := h1
      _ ≤ _ := add_le_add h2 le_rfl
  have hfinA := hAm.eLpNorm_ne_top
  have hfinB := hBLp.eLpNorm_ne_top
  have hfinV := hVLp.eLpNorm_ne_top
  have hTr : (eLpNorm G p μ01).toReal ≤ (eLpNorm (fun x => g₁ x - g₂ x) p μ01).toReal +
      (eLpNorm (fun x => (μ₂ x - μ₁ x) * f₂ x) p μ01).toReal +
      (eLpNorm (Vop (fun x t => B₁ x t - B₂ x t) f₂) p μ01).toReal := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hfinA, hfinB⟩, hfinV⟩) hT
    rwa [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hfinA, hfinB⟩) hfinV,
      ENNReal.toReal_add hfinA hfinB] at this
  have hBr : (eLpNorm (fun x => (μ₂ x - μ₁ x) * f₂ x) p μ01).toReal ≤ dμ * (eLpNorm f₂ p μ01).toReal := by
    have := ENNReal.toReal_mono (hf₂Lp.const_mul dμ).eLpNorm_ne_top (eLpNorm_mono_ae hBm' hBle)
    refine this.trans (le_of_eq ?_)
    have e : (fun x => dμ * f₂ x) = dμ • f₂ := rfl
    rw [e, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal hdμ0,
      ENNReal.toReal_ofReal hdμ0]
    all_goals exact hf₂Lp.aestronglyMeasurable
  have hVr : (eLpNorm (Vop (fun x t => B₁ x t - B₂ x t) f₂) p μ01).toReal ≤ dB * N₁ := by
    have := ENNReal.toReal_mono (memLp_const (μ := μ01) (p := p) (dB * N₁)).eLpNorm_ne_top
      (eLpNorm_mono_ae hVm hVle)
    exact this.trans (eLpNorm_le_sup continuous_const (mul_nonneg hdB0 hN₁0)
      (fun x _ => by rw [abs_of_nonneg (mul_nonneg hdB0 hN₁0)]) p)
  have hN₁p : N₁ ≤ (eLpNorm f₂ p μ01).toReal := by
    have e : N₁ = (eLpNorm f₂ 1 μ01).toReal := by
      have := integral_norm_eq_lintegral_eNorm (μ := μ01) hf₂m.aestronglyMeasurable
      simp only [Real.norm_eq_abs] at this
      rw [hN₁, this, ← eLpNorm_one_eq_lintegral_eNorm]
      all_goals exact hf₂m.aestronglyMeasurable
    rw [e]
    exact ENNReal.toReal_mono hf₂Lp.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hp)
  have hf₂0 : 0 ≤ (eLpNorm f₂ p μ01).toReal := ENNReal.toReal_nonneg
  have hG : (eLpNorm G p μ01).toReal ≤ (eLpNorm (fun x => g₁ x - g₂ x) p μ01).toReal +
      (dμ + dB) * (C * (eLpNorm g₂ p μ01).toReal) := by
    have k1 : dB * N₁ ≤ dB * (eLpNorm f₂ p μ01).toReal := mul_le_mul_of_nonneg_left hN₁p hdB0
    have k2 : (dμ + dB) * (eLpNorm f₂ p μ01).toReal ≤ (dμ + dB) * (C * (eLpNorm g₂ p μ01).toReal) :=
      mul_le_mul_of_nonneg_left hf₂b (by linarith)
    linarith
  have hw' : (eLpNorm (fun x => f₁ x - f₂ x) p μ01).toReal ≤ C * (eLpNorm G p μ01).toReal := hw
  exact hw'.trans (mul_le_mul_of_nonneg_left hG hC0)

end PaperVerify.IM1

#print axioms PaperVerify.IM1.volt_apriori
#print axioms PaperVerify.IM1.volt_unique
#print axioms PaperVerify.IM1.volt_Lp_bound
#print axioms PaperVerify.IM1.volt_exists
#print axioms PaperVerify.IM1.volt_stab
