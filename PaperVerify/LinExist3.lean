import PaperVerify.LinExist2

/-!
# Existence of the solution of the linearized truncated system (eq:lin), continued
-/

open MeasureTheory Set Filter Topology Complex intervalIntegral
open PaperVerify.Bao
open scoped Real ComplexConjugate

namespace PaperVerify.Chen

namespace Lin

variable {k0 : ℝ} (M : TS k0) {e : ℝ → ℂ}

lemma cont_Kker : Continuous fun z : ℝ × ℝ => Kker M M z.1 z.2 := by
  have : Continuous (Function.uncurry fun (z : ℝ × ℝ) (k : ℝ) =>
      (k : ℂ) * (cexp (-Ap M M z.2 z.1 k) + cexp (Am M M z.2 z.1 k))) := by
    have h1 : Continuous fun w : (ℝ × ℝ) × ℝ => Ap M M w.1.2 w.1.1 w.2 :=
      cont_Ap_comp M M (continuous_snd.comp continuous_fst) (continuous_fst.comp continuous_fst)
        continuous_snd
    have h2 : Continuous fun w : (ℝ × ℝ) × ℝ => Am M M w.1.2 w.1.1 w.2 :=
      cont_Am_comp M M (continuous_snd.comp continuous_fst) (continuous_fst.comp continuous_fst)
        continuous_snd
    exact (continuous_ofReal.comp continuous_snd).mul
      ((Complex.continuous_exp.comp h1.neg).add (Complex.continuous_exp.comp h2))
  exact continuous_parametric_intervalIntegral_of_continuous' (μ := volume) this _ _

/-- an integral over `[-a,a]` of a function with `F(-k) = conj F(k)` is real -/
lemma im_int_symm {F : ℝ → ℂ} (hF : ∀ k, F (-k) = conj (F k)) (a : ℝ) :
    (∫ k in -a..a, F k).im = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -a) (b := a) F
  simp only [neg_neg] at h
  have h2 : ∫ k in -a..a, F k = conj (∫ k in -a..a, F k) := by
    calc ∫ k in -a..a, F k = ∫ k in -a..a, F (-k) := h.symm
      _ = ∫ k in -a..a, conj (F k) := integral_congr fun k _ => hF k
      _ = _ := iconj _ _ _
  exact Complex.conj_eq_iff_im.1 h2.symm

variable (hS : Symm M)
include hS

lemma Kker_real {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    (2 * I / π * Kker M M s t).im = 0 := by
  unfold Kker
  rw [← intervalIntegral.integral_const_mul]
  refine im_int_symm (fun k => ?_) k0
  rw [Ap_neg M M hS hS ht hs, Am_neg M M hS hS ht hs]
  simp only [map_mul, map_add, map_div₀, conj_I, conj_ofReal, map_ofNat, ← Complex.exp_conj,
    map_neg, ofReal_neg]
  ring

lemma EdE_real (he : ∀ k, e (-k) = conj (e k)) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (2 / π * EdE M M e x).im = 0 := by
  unfold EdE
  rw [← intervalIntegral.integral_const_mul]
  refine im_int_symm (fun k => ?_) k0
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hJ : ∫ s in (0:ℝ)..x, cexp (-Ap M M 0 s (-k)) = conj (∫ s in (0:ℝ)..x, cexp (-Ap M M 0 s k)) := by
    rw [← iconj]
    refine integral_congr fun s hs => ?_
    rw [uIcc_of_le hx.1] at hs
    rw [Ap_neg M M hS hS h0 ⟨hs.1, hs.2.trans hx.2⟩, ← Complex.exp_conj, map_neg]
  rw [hJ, he]
  simp only [map_mul, map_div₀, conj_ofReal, map_ofNat]

end Lin

end PaperVerify.Chen
