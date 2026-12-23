import PaperVerify.IM1Binom
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# lem:onesided：磨光函数

* `phi`：`C^∞`、非负、支集在 `(1/4, 3/4)`、`∫₀¹ phi = 1`（论文的 `φ`）；
* `Phi x = ∫₀ˣ phi`：`x ≤ 1/4` 时为 0，`x ≥ 3/4` 时为 1，取值在 `[0,1]`；
* `Phi_deriv_bound`：`r ≤ s` 阶导数一致有界（常数只依赖 `s`）；
* `phat θ = ∫₀¹ phi(u) e^{iθu} du`：`‖phat‖ ≤ 1`，`‖phat θ − 1‖ ≤ |θ|`。
-/

open Real Set MeasureTheory intervalIntegral Complex
open scoped ContDiff

namespace PaperVerify.IM1

/-- 中心 `1/2`、外半径 `1/4` 的光滑鼓包 -/
noncomputable def bump0 : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- 论文的 `φ` -/
noncomputable def phi : ℝ → ℝ := bump0.normed volume

lemma phi_nonneg (x : ℝ) : 0 ≤ phi x := bump0.nonneg_normed x

lemma phi_contDiff : ContDiff ℝ ∞ phi := bump0.contDiff_normed

lemma continuous_phi : Continuous phi := bump0.continuous_normed

lemma phi_eq_zero {x : ℝ} (hx : x ≤ 1 / 4 ∨ 3 / 4 ≤ x) : phi x = 0 := by
  by_contra hne
  have hmem : x ∈ Function.support phi := hne
  have hs : Function.support phi = Metric.ball (1 / 2 : ℝ) bump0.rOut := bump0.support_normed_eq
  rw [hs, Metric.mem_ball, Real.dist_eq, show bump0.rOut = 1 / 4 from rfl, abs_lt] at hmem
  rcases hx with h | h <;> linarith [hmem.1, hmem.2]

lemma integral_phi : ∫ u in (0:ℝ)..1, phi u = 1 := by
  rw [intervalIntegral.integral_of_le zero_le_one,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)]
  · exact bump0.integral_normed
  · apply phi_eq_zero
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with h | h
    · left; linarith
    · right; linarith

/-- `Φ(x) = ∫₀ˣ φ` -/
noncomputable def Phi (x : ℝ) : ℝ := ∫ u in (0:ℝ)..x, phi u

lemma hasDerivAt_Phi (x : ℝ) : HasDerivAt Phi (phi x) x :=
  intervalIntegral.integral_hasDerivAt_right (continuous_phi.intervalIntegrable _ _)
    (continuous_phi.stronglyMeasurableAtFilter _ _) continuous_phi.continuousAt

lemma deriv_Phi : deriv Phi = phi := funext fun x => (hasDerivAt_Phi x).deriv

lemma Phi_contDiff (n : ℕ) : ContDiff ℝ n Phi := by
  have h : ContDiff ℝ ((n : ℕ∞) + 1 : ℕ∞) Phi := by
    rw [show (((n : ℕ∞) + 1 : ℕ∞) : WithTop ℕ∞) = ((n : ℕ∞) : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_deriv]
    refine ⟨fun x => (hasDerivAt_Phi x).differentiableAt, by simp, ?_⟩
    rw [deriv_Phi]
    exact phi_contDiff.of_le (by exact_mod_cast le_top)
  exact h.of_le (by exact_mod_cast le_self_add)

lemma Phi_eq_zero {x : ℝ} (hx : x ≤ 1 / 4) : Phi x = 0 := by
  unfold Phi
  rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun u hu => ?_]
  · simp
  · apply phi_eq_zero; left
    have := hu.2
    rcases le_total 0 x with h | h
    · rw [max_eq_right h] at this; linarith
    · rw [max_eq_left h] at this; linarith

lemma Phi_one : Phi 1 = 1 := integral_phi

lemma Phi_eq_one {x : ℝ} (hx : 3 / 4 ≤ x) : Phi x = 1 := by
  unfold Phi
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1)
    (continuous_phi.intervalIntegrable _ _) (continuous_phi.intervalIntegrable _ _), integral_phi,
    intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun u hu => ?_]
  · simp
  · apply phi_eq_zero; right
    have := hu.1
    rcases le_total 1 x with h | h
    · rw [min_eq_left h] at this; linarith
    · rw [min_eq_right h] at this; linarith

lemma Phi_mem (x : ℝ) : 0 ≤ Phi x ∧ Phi x ≤ 1 := by
  rcases le_total x 0 with h0 | h0
  · rw [Phi_eq_zero (by linarith)]; norm_num
  rcases le_total x 1 with h1 | h1
  · constructor
    · exact intervalIntegral.integral_nonneg h0 fun u _ => phi_nonneg u
    · have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := 0) (b := x) (c := 1)
        (continuous_phi.intervalIntegrable _ _) (continuous_phi.intervalIntegrable _ _)
      rw [integral_phi] at h
      have : 0 ≤ ∫ u in x..1, phi u := intervalIntegral.integral_nonneg h1 fun u _ => phi_nonneg u
      unfold Phi; linarith
  · rw [Phi_eq_one (by linarith)]; norm_num

lemma iteratedDeriv_succ_Phi (j : ℕ) : iteratedDeriv (j + 1) Phi = iteratedDeriv j phi := by
  rw [iteratedDeriv_succ', deriv_Phi]

/-- `Φ` 的 `0..s` 阶导数一致有界。 -/
lemma Phi_deriv_bound (s : ℕ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ r ≤ s, ∀ x, |iteratedDeriv r Phi x| ≤ B := by
  have hb : ∀ j : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedDeriv j phi x‖ ≤ C := by
    intro j
    obtain ⟨C, hC⟩ := (phi_contDiff.continuous_iteratedFDeriv (m := j)
      (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (bump0.hasCompactSupport_normed.iteratedFDeriv j)
    exact ⟨C, fun x => by rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hC x⟩
  choose C hC using hb
  refine ⟨1 + ∑ j ∈ Finset.range (s + 1), |C j|, ?_, fun r hr x => ?_⟩
  · have : 0 ≤ ∑ j ∈ Finset.range (s + 1), |C j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith
  · have hS : 0 ≤ ∑ j ∈ Finset.range (s + 1), |C j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    rcases r with _ | j
    · rw [iteratedDeriv_zero, abs_le]
      have := Phi_mem x
      constructor <;> linarith [this.1, this.2]
    · rw [iteratedDeriv_succ_Phi, ← Real.norm_eq_abs]
      have h1 : |C j| ≤ ∑ j ∈ Finset.range (s + 1), |C j| :=
        Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _)
          (Finset.mem_range.2 (by omega))
      linarith [hC j x, le_abs_self (C j)]

/-- `φ̂(θ) = ∫₀¹ φ(u) e^{iθu} du` -/
noncomputable def phat (θ : ℝ) : ℂ := ∫ u in (0:ℝ)..1, (phi u : ℂ) * cexp (I * θ * u)

lemma continuous_phat_integrand (θ : ℝ) :
    Continuous fun u : ℝ => (phi u : ℂ) * cexp (I * θ * u) :=
  (continuous_ofReal.comp continuous_phi).mul
    (Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal))

lemma norm_phi_exp (θ u : ℝ) : ‖(phi u : ℂ) * cexp (I * θ * u)‖ = phi u := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (phi_nonneg u), Complex.norm_exp]
  simp

lemma norm_phat_le (θ : ℝ) : ‖phat θ‖ ≤ 1 := by
  rw [phat]
  exact (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (ae_of_all _ fun u _ => (norm_phi_exp θ u).le) (continuous_phi.intervalIntegrable _ _)).trans
    (le_of_eq integral_phi)

lemma norm_phat_sub_one (θ : ℝ) : ‖phat θ - 1‖ ≤ |θ| := by
  have h1 : ∫ u in (0:ℝ)..1, (phi u : ℂ) = 1 := by
    rw [intervalIntegral.integral_ofReal, integral_phi]; simp
  have e : phat θ - 1 = ∫ u in (0:ℝ)..1, (phi u : ℂ) * (cexp (I * θ * u) - 1) := by
    rw [intervalIntegral.integral_congr (g := fun u => (phi u : ℂ) * cexp (I * θ * u) - (phi u : ℂ))
      (fun u _ => mul_sub_one _ _),
      intervalIntegral.integral_sub (f := fun u => (phi u : ℂ) * cexp (I * θ * u))
        (g := fun u => (phi u : ℂ)) ((continuous_phat_integrand θ).intervalIntegrable _ _)
      ((continuous_ofReal.comp continuous_phi).intervalIntegrable _ _), h1, phat]
  rw [e]
  have hb : ∀ u ∈ Ioc (0:ℝ) 1, ‖(phi u : ℂ) * (cexp (I * θ * u) - 1)‖ ≤ |θ| * phi u := by
    intro u hu
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (phi_nonneg u)]
    have h := norm_exp_sub_one_le_abs (θ * u)
    rw [show I * ((θ * u : ℝ) : ℂ) = I * θ * u by push_cast; ring, abs_mul,
      abs_of_pos hu.1] at h
    have : |θ| * u ≤ |θ| := by nlinarith [abs_nonneg θ, hu.2]
    nlinarith [phi_nonneg u]
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one (ae_of_all _ hb)
    ((continuous_phi.const_mul _).intervalIntegrable _ _)).trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, integral_phi, mul_one]

end PaperVerify.IM1

#print axioms PaperVerify.IM1.Phi_deriv_bound
#print axioms PaperVerify.IM1.norm_phat_sub_one
