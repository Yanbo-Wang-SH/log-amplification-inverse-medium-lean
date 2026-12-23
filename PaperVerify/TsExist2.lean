import PaperVerify.TsExist1

/-!
# Existence of the truncated solution, step 2: the Riccati solution with given data
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory
open scoped ComplexConjugate Real

namespace PaperVerify.Chen

namespace Ex

/-- the reflected coefficient `t ↦ q(1-t)` -/
def rq (q : ℝ → ℝ) (t : ℝ) : ℝ := q (1 - t)

/-- the two fundamental solutions, with data `(1, -i)` and `(1, i)` at `x = 0` -/
noncomputable def U1 (q : ℝ → ℝ) (k x : ℝ) : ℂ := psi (rq q) (k : ℂ) (1 - x)
noncomputable def W1 (q : ℝ → ℝ) (k x : ℝ) : ℂ := -chi (rq q) (k : ℂ) (1 - x)
noncomputable def U2 (q : ℝ → ℝ) (k x : ℝ) : ℂ := psi (rq q) (-(k : ℂ)) (1 - x)
noncomputable def W2 (q : ℝ → ℝ) (k x : ℝ) : ℂ := chi (rq q) (-(k : ℂ)) (1 - x)
/-- the solution with data `(1, id)` -/
noncomputable def UU (q : ℝ → ℝ) (d : ℂ) (k x : ℝ) : ℂ := (1 - d) / 2 * U1 q k x + (1 + d) / 2 * U2 q k x
noncomputable def WW (q : ℝ → ℝ) (d : ℂ) (k x : ℝ) : ℂ := (1 - d) / 2 * W1 q k x + (1 + d) / 2 * W2 q k x
/-- the Riccati solution with `p(0) = d` -/
noncomputable def pR (q : ℝ → ℝ) (d : ℂ) (k x : ℝ) : ℂ := WW q d k x / (I * UU q d k x)

lemma rq_cont {q : ℝ → ℝ} (hq : Continuous q) : Continuous (rq q) := hq.comp (continuous_const.sub continuous_id)
lemma rq_N {q : ℝ → ℝ} {N : ℝ} (hqN : ∀ t, |1 + q t| ≤ N) : ∀ t, |1 + rq q t| ≤ N := fun t => hqN (1 - t)

variable {q : ℝ → ℝ} {N : ℝ} (hq : Continuous q) (hN : 1 ≤ N) (hqN : ∀ t, |1 + q t| ≤ N)


lemma UU_zero (d : ℂ) (k : ℝ) : UU q d k 0 = 1 := by
  simp only [UU, U1, U2, sub_zero, psi_one]; ring
lemma WW_zero (d : ℂ) (k : ℝ) : WW q d k 0 = I * d := by
  simp only [WW, W1, W2, sub_zero, chi_one]; ring

include hq hN hqN

lemma hasDerivAt_UU (d : ℂ) (k : ℝ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (UU q d k) (k * WW q d k x) x := by
  have h1x : 1 - x < 1 := by linarith [hx.1]
  have hr := rq_cont hq
  have a1 := (hasDerivAt_psi hr hN (rq_N hqN) (k : ℂ) h1x).comp_const_sub 1 x
  have a2 := (hasDerivAt_psi hr hN (rq_N hqN) (-(k : ℂ)) h1x).comp_const_sub 1 x
  have h := (a1.const_mul ((1 - d) / 2)).add (a2.const_mul ((1 + d) / 2))
  refine h.congr_deriv ?_
  simp only [WW, W1, W2]; ring

lemma hasDerivAt_WW (d : ℂ) (k : ℝ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (WW q d k) (-(k * (((1 + q x : ℝ) : ℂ) * UU q d k x))) x := by
  have h1x : 1 - x < 1 := by linarith [hx.1]
  have hr := rq_cont hq
  have a1 := (hasDerivAt_chi hr hN (rq_N hqN) (k : ℂ) h1x).comp_const_sub 1 x
  have a2 := (hasDerivAt_chi hr hN (rq_N hqN) (-(k : ℂ)) h1x).comp_const_sub 1 x
  have h := (a1.neg.const_mul ((1 - d) / 2)).add (a2.const_mul ((1 + d) / 2))
  refine h.congr_deriv ?_
  have e : rq q (1 - x) = q x := by simp [rq]
  simp only [UU, U1, U2, e]; ring

lemma cont_UU (d : ℂ) (k : ℝ) : ContinuousOn (UU q d k) (Icc 0 1) := by
  have hr := rq_cont hq
  have h1 := continuousOn_psi_x hr hN (rq_N hqN) (k : ℂ)
  have h2 := continuousOn_psi_x hr hN (rq_N hqN) (-(k : ℂ))
  have hm : MapsTo (fun x : ℝ => 1 - x) (Icc 0 1) (Icc 0 1) := fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  exact (continuousOn_const.mul (h1.comp (continuous_const.sub continuous_id).continuousOn hm)).add
    (continuousOn_const.mul (h2.comp (continuous_const.sub continuous_id).continuousOn hm))

lemma cont_WW (d : ℂ) (k : ℝ) : ContinuousOn (WW q d k) (Icc 0 1) := by
  have hr := rq_cont hq
  have h1 := continuousOn_chi_x hr hN (rq_N hqN) (k : ℂ)
  have h2 := continuousOn_chi_x hr hN (rq_N hqN) (-(k : ℂ))
  have hm : MapsTo (fun x : ℝ => 1 - x) (Icc 0 1) (Icc 0 1) := fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  exact (continuousOn_const.mul (h1.comp (continuous_const.sub continuous_id).continuousOn hm).neg).add
    (continuousOn_const.mul (h2.comp (continuous_const.sub continuous_id).continuousOn hm))

/-- the flux: `Im(conj U · W) = Re d` -/
lemma flux_UU (d : ℂ) (k : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (conj (UU q d k x) * WW q d k x).im = d.re := by
  have h := flux_const (n := fun t => 1 + q t) (cont_UU hq hN hqN d k) (cont_WW hq hN hqN d k)
    (continuous_const.add hq) (fun y hy => hasDerivAt_UU hq hN hqN d k hy)
    (fun y hy => by have := hasDerivAt_WW hq hN hqN d k hy; push_cast at this ⊢; exact this) x hx
  rw [h, UU_zero, WW_zero]; simp

lemma UU_ne (d : ℂ) (hd : 0 < d.re) (k : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : UU q d k x ≠ 0 := by
  intro h0
  have := flux_UU hq hN hqN d k hx
  rw [h0] at this; simp at this; linarith

lemma pR_re (d : ℂ) (hd : 0 < d.re) (k : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (pR q d k x).re = d.re / ‖UU q d k x‖ ^ 2 := by
  have h := UU_ne hq hN hqN d hd k hx
  have hn : (‖UU q d k x‖ : ℂ) ^ 2 = conj (UU q d k x) * UU q d k x := by
    rw [mul_comm, Complex.mul_conj']
  have e : pR q d k x = (conj (UU q d k x) * WW q d k x) * (-I) / ((‖UU q d k x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; rw [hn, pR]
    have hc : conj (UU q d k x) ≠ 0 := by simpa using h
    field_simp
    linear_combination (WW q d k x) * Complex.I_sq
  rw [e, Complex.div_ofReal_re, ← flux_UU hq hN hqN d k hx]; simp

lemma hasDerivAt_pR (d : ℂ) (hd : 0 < d.re) (k : ℝ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (pR q d k) (I * k * ((1 + q x : ℝ) : ℂ) - I * k * pR q d k x ^ 2) x := by
  have hU := UU_ne hq hN hqN d hd k (Ioo_subset_Icc_self hx)
  have h := (hasDerivAt_WW hq hN hqN d k hx).div ((hasDerivAt_UU hq hN hqN d k hx).const_mul I)
    (mul_ne_zero I_ne_zero hU)
  refine h.congr_deriv ?_
  simp only [pR]
  field_simp
  linear_combination (-((k : ℂ) * ((1 + q x : ℝ) : ℂ) * UU q d k x ^ 2)) * Complex.I_sq

lemma pR_zero (d : ℂ) (k : ℝ) : pR q d k 0 = d := by
  simp only [pR, UU_zero, WW_zero]; field_simp

end Ex

end PaperVerify.Chen
