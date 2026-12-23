import PaperVerify.ChenObs10
import Mathlib.Analysis.Calculus.Deriv.Star
import PaperVerify.BaoStab

/-!
# Symmetry `p(x,-k) = conj p(x,k)` of a truncated solution with symmetric data

This follows from uniqueness for the (linearised) Riccati equation.
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory
open PaperVerify.RLM PaperVerify.Bao
open scoped ComplexConjugate Real

namespace PaperVerify.Chen

/-- uniqueness: if `(f-g)' = c (f-g)` on `(0,1)` with `c` continuous and `f 0 = g 0`, then `f = g` -/
theorem uniq_lin {f g F G c : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (hc : Continuous c)
    (h0 : f 0 = g 0) (hfd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f (F x) x)
    (hgd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt g (G x) x)
    (hFG : ∀ x ∈ Ioo (0:ℝ) 1, F x - G x = c x * (f x - g x)) :
    ∀ x ∈ Icc (0:ℝ) 1, f x = g x := by
  set w := fun x => f x - g x with hw
  have hwc : Continuous w := hf.sub hg
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  have key : ∀ x ∈ Icc (0:ℝ) 1, ‖w x‖ ≤ 0 + C * ∫ t in (0:ℝ)..x, ‖w t‖ := by
    intro x hx
    have hd : ∀ t ∈ Ioo 0 x, HasDerivAt w (c t * w t) t := by
      intro t ht
      have := (hfd t ⟨ht.1, ht.2.trans_le hx.2⟩).sub (hgd t ⟨ht.1, ht.2.trans_le hx.2⟩)
      rw [hFG t ⟨ht.1, ht.2.trans_le hx.2⟩] at this; exact this
    have hFTC := integral_eq_sub_of_hasDerivAt_of_le hx.1 hwc.continuousOn hd
      ((hc.mul hwc).intervalIntegrable 0 x)
    have hw0 : w 0 = 0 := by simp [hw, h0]
    rw [hw0, sub_zero] at hFTC
    rw [← hFTC, zero_add]
    refine (intervalIntegral.norm_integral_le_integral_norm hx.1).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hx.1 ((hc.mul hwc).norm.intervalIntegrable _ _)
      ((continuous_const.mul hwc.norm).intervalIntegrable _ _) fun t ht => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC t ⟨ht.1, ht.2.trans hx.2⟩) (norm_nonneg _)
  have G := gronwall01 hwc.norm le_rfl hC0 key
  intro x hx
  have := G x hx
  rw [zero_mul] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- a truncated solution with symmetric data `d(-k) = conj d(k)` is symmetric -/
theorem symm_of_data {k0 : ℝ} (T : TS k0) (hsym : ∀ k, T.d (-k) = conj (T.d k)) : Symm T := by
  have cp : ∀ k, Continuous fun x => T.p x k := fun k =>
    T.cp.comp (continuous_id.prodMk continuous_const)
  have cpm : ∀ k, Continuous fun x => T.pm x k := fun k =>
    T.cpm.comp (continuous_id.prodMk continuous_const)
  refine ⟨fun x hx k => ?_, fun x hx k => ?_⟩
  · refine uniq_lin (f := fun x => T.p x (-k)) (g := fun x => conj (T.p x k))
      (c := fun x => I * k * (T.p x (-k) + conj (T.p x k)))
      (cp (-k)) (continuous_conj.comp (cp k))
      (continuous_const.mul ((cp (-k)).add (continuous_conj.comp (cp k))))
      (by simp only [T.init, hsym]) (fun x hx => T.ric (-k) x hx)
      (fun x hx => (T.ric k x hx).star) (fun x hx => ?_) x hx
    simp only [star_def, map_sub, map_mul, map_add, map_one, conj_I, conj_ofReal, map_pow,
      ofReal_neg]
    ring
  · refine uniq_lin (f := fun x => T.pm x (-k)) (g := fun x => conj (T.pm x k))
      (c := fun x => -(I * k * (T.pm x (-k) + conj (T.pm x k))))
      (cpm (-k)) (continuous_conj.comp (cpm k))
      ((continuous_const.mul ((cpm (-k)).add (continuous_conj.comp (cpm k)))).neg)
      (by simp only [T.initm, map_one]) (fun x hx => T.ricm (-k) x hx)
      (fun x hx => (T.ricm k x hx).star) (fun x hx => ?_) x hx
    simp only [star_def, map_sub, map_mul, map_add, map_neg, map_one, conj_I, conj_ofReal, map_pow,
      ofReal_neg]
    ring

end PaperVerify.Chen
