import PaperVerify.TsExist2

/-!
# Existence of the truncated solution, step 3: the impedances `p₊`, `p₋` for a given `q`
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory
open scoped ComplexConjugate Real

namespace PaperVerify.Chen

namespace Ex

/-- `x ↦ x` clamped to `[0,1]` -/
noncomputable def cl (x : ℝ) : ℝ := (projIcc 0 1 zero_le_one x : ℝ)

lemma cl_mem (x : ℝ) : cl x ∈ Icc (0:ℝ) 1 := (projIcc 0 1 zero_le_one x).2
lemma cl_cont : Continuous cl := continuous_subtype_val.comp continuous_projIcc
lemma cl_of_mem {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : cl x = x := by
  simp [cl, projIcc_of_mem zero_le_one hx]

/-- `p₊` for the coefficient `q` and data `d` -/
noncomputable def pE (q : ℝ → ℝ) (d : ℝ → ℂ) (x k : ℝ) : ℂ := pR q (d k) k (cl x)
/-- `p₋` for the coefficient `q`: data `1`, frequency `-k` -/
noncomputable def pmE (q : ℝ → ℝ) (x k : ℝ) : ℂ := pE q (fun _ => 1) x (-k)

variable {q : ℝ → ℝ} {N : ℝ} (hq : Continuous q) (hN : 1 ≤ N) (hqN : ∀ t, |1 + q t| ≤ N)
  {d : ℝ → ℂ} (hd : Continuous d) (hdre : ∀ k, 0 < (d k).re)
include hq hN hqN

lemma pE_zero (k : ℝ) : pE q d 0 k = d k := by
  simp [pE, cl_of_mem (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl, zero_le_one⟩), pR_zero hq hN hqN]

include hdre

lemma ric_pE (k : ℝ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => pE q d x k) (I * k * (1 + q x) - I * k * pE q d x k ^ 2) x := by
  have hxI := Ioo_subset_Icc_self hx
  have h := hasDerivAt_pR hq hN hqN (d k) (hdre k) k hx
  have e : ∀ y ∈ Icc (0:ℝ) 1, pE q d y k = pR q (d k) k y := fun y hy => by simp [pE, cl_of_mem hy]
  rw [e x hxI]
  push_cast at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy using e y hy

lemma pE_re_pos (x k : ℝ) : 0 < (pE q d x k).re := by
  rw [pE, pR_re hq hN hqN (d k) (hdre k) k (cl_mem x)]
  have := UU_ne hq hN hqN (d k) (hdre k) k (cl_mem x)
  exact div_pos (hdre k) (pow_pos (norm_pos_iff.2 this) 2)

include hd

lemma cont_pE : Continuous (Function.uncurry (pE q d)) := by
  have hr := rq_cont hq
  have hψ := continuousOn_psi hr hN (rq_N hqN)
  have hχ := continuousOn_chi hr hN (rq_N hqN)
  have hmem : ∀ z : ℝ × ℝ, (1 - cl z.1, ((z.2 : ℝ) : ℂ)) ∈ Icc (0:ℝ) 1 ×ˢ (univ : Set ℂ) :=
    fun z => ⟨⟨by linarith [(cl_mem z.1).2], by linarith [(cl_mem z.1).1]⟩, trivial⟩
  have hmem' : ∀ z : ℝ × ℝ, (1 - cl z.1, -((z.2 : ℝ) : ℂ)) ∈ Icc (0:ℝ) 1 ×ˢ (univ : Set ℂ) :=
    fun z => ⟨⟨by linarith [(cl_mem z.1).2], by linarith [(cl_mem z.1).1]⟩, trivial⟩
  have hm1 : Continuous fun z : ℝ × ℝ => (1 - cl z.1, ((z.2 : ℝ) : ℂ)) :=
    (continuous_const.sub (cl_cont.comp continuous_fst)).prodMk (continuous_ofReal.comp continuous_snd)
  have hm2 : Continuous fun z : ℝ × ℝ => (1 - cl z.1, -((z.2 : ℝ) : ℂ)) :=
    (continuous_const.sub (cl_cont.comp continuous_fst)).prodMk (continuous_ofReal.comp continuous_snd).neg
  have u1 := hψ.comp_continuous hm1 hmem
  have u2 := hψ.comp_continuous hm2 hmem'
  have w1 := hχ.comp_continuous hm1 hmem
  have w2 := hχ.comp_continuous hm2 hmem'
  have hdk : Continuous fun z : ℝ × ℝ => d z.2 := hd.comp continuous_snd
  have hU : Continuous fun z : ℝ × ℝ => UU q (d z.2) z.2 (cl z.1) :=
    (((continuous_const.sub hdk).div_const 2).mul u1).add (((continuous_const.add hdk).div_const 2).mul u2)
  have hW : Continuous fun z : ℝ × ℝ => WW q (d z.2) z.2 (cl z.1) :=
    (((continuous_const.sub hdk).div_const 2).mul w1.neg).add (((continuous_const.add hdk).div_const 2).mul w2)
  exact hW.div (continuous_const.mul hU) fun z =>
    mul_ne_zero I_ne_zero (UU_ne hq hN hqN (d z.2) (hdre z.2) z.2 (cl_mem z.1))

omit hd hdre in
/-- symmetry `p(x,-k) = conj p(x,k)` for symmetric data -/
lemma pE_neg (hsym : ∀ k, d (-k) = conj (d k)) (x k : ℝ) : pE q d x (-k) = conj (pE q d x k) := by
  have h1x : 1 - cl x ∈ Icc (0:ℝ) 1 := ⟨by linarith [(cl_mem x).2], by linarith [(cl_mem x).1]⟩
  have hr := rq_cont hq
  obtain ⟨a1, b1⟩ := psi_neg hr hN (rq_N hqN) k h1x
  have hU : UU q (d (-k)) (-k) (cl x) = conj (UU q (d k) k (cl x)) := by
    simp only [UU, U1, U2, hsym]
    push_cast
    rw [neg_neg, a1]
    simp only [map_div₀, map_mul, map_add, map_sub, map_one, map_ofNat, conj_conj]
  have hW : WW q (d (-k)) (-k) (cl x) = -conj (WW q (d k) k (cl x)) := by
    simp only [WW, W1, W2, hsym]
    push_cast
    rw [neg_neg, b1]
    simp only [map_div₀, map_mul, map_add, map_sub, map_neg, map_one, map_ofNat, conj_conj]
    ring
  simp only [pE, pR]
  rw [hU, hW, map_div₀, map_mul, conj_I]
  ring

end Ex

end PaperVerify.Chen
