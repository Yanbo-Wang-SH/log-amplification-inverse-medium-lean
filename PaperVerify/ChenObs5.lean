import PaperVerify.ChenObs4

/-!
# Proposition 2.4: the estimates for `ℓ = log(1+q_a) - log(1+q)` and `h = q_a - q`
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory
open PaperVerify.RLM PaperVerify.Bao
open scoped ComplexConjugate Real

namespace PaperVerify.Chen

namespace Obs

variable {a : ℝ} (T : TS a) (M : Med) {μ Q : ℝ} (hZ : M.InZ μ Q)

/-- `ℓ = log(1+q_a) - log(1+q)` -/
noncomputable def ell (x : ℝ) : ℝ := Real.log (1 + T.q x) - Real.log (1 + M.q x)
/-- `ℓ'` -/
noncomputable def ell' (x : ℝ) : ℝ := (2 / π * FT T x).re - M.q1 x / (1 + M.q x)

include hZ

lemma onepq_pos (x : ℝ) : 0 < 1 + M.q x := lt_of_lt_of_le hZ.hμ (hZ.lb x)

lemma ell_zero : ell T M 0 = 0 := by simp [ell, T_q0, M.h0 0 (by simp)]

lemma hasDerivAt_ell {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt (ell T M) (ell' T M x) x := by
  have h1 := (hasDerivAt_logT T hx).1
  have h2 := ((M.hd x).const_add 1).log (onepq_pos M hZ x).ne'
  exact h1.sub h2

lemma cont_ell : ContinuousOn (ell T M) (Icc 0 1) :=
  ((continuous_const.add T.cq).continuousOn.log fun x hx => (T.pos x hx).ne').sub
    ((continuous_const.add M.qc).continuousOn.log fun x _ => (onepq_pos M hZ x).ne')

lemma cont_ell' : Continuous (ell' T M) :=
  (Complex.continuous_re.comp (continuous_const.mul (continuous_FT T))).sub
    (M.hc1.div (continuous_const.add M.qc) fun x => (onepq_pos M hZ x).ne')

/-- `h = (1+q)(e^ℓ - 1)` -/
lemma hh_eq {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : hh T M x = (1 + M.q x) * (Real.exp (ell T M x) - 1) := by
  simp only [hh, ell, Real.exp_sub, Real.exp_log (T.pos x hx), Real.exp_log (onepq_pos M hZ x)]
  field_simp [(onepq_pos M hZ x).ne']; ring

lemma hh_le {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hl : |ell T M x| ≤ 1) : |hh T M x| ≤ 2 * (1 + Q) * |ell T M x| := by
  rw [hh_eq T M hZ hx, abs_mul, abs_of_pos (onepq_pos M hZ x)]
  have h1 : 1 + M.q x ≤ 1 + Q := by linarith [(abs_le.1 (hZ.b0 x hx)).2]
  have h2 := Real.abs_exp_sub_one_le hl
  have h3 := onepq_pos M hZ x
  calc (1 + M.q x) * |Real.exp (ell T M x) - 1| ≤ (1 + Q) * (2 * |ell T M x|) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
    _ = _ := by ring

/-- `h' = (1+q_a)ℓ' + q' h/(1+q)` -/
lemma hasDerivAt_hh' {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (hh T M) ((1 + T.q x) * ell' T M x + M.q1 x * hh T M x / (1 + M.q x)) x := by
  refine (hasDerivAt_hh T M hx).congr_deriv ?_
  simp only [ell', hh]
  field_simp [(onepq_pos M hZ x).ne']; ring

lemma hh'_le {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hl : |ell T M x| ≤ 1) :
    |(1 + T.q x) * ell' T M x + M.q1 x * hh T M x / (1 + M.q x)| ≤
      3 * (1 + Q) * |ell' T M x| + Q / μ * |hh T M x| := by
  have hT : 1 + T.q x = (1 + M.q x) * Real.exp (ell T M x) := by
    simp only [ell, Real.exp_sub, Real.exp_log (T.pos x hx), Real.exp_log (onepq_pos M hZ x)]
    field_simp [(onepq_pos M hZ x).ne']
  have h1 : 1 + M.q x ≤ 1 + Q := by linarith [(abs_le.1 (hZ.b0 x hx)).2]
  have h3 := onepq_pos M hZ x
  have he : Real.exp (ell T M x) ≤ 3 := by
    have := Real.exp_le_exp.2 (le_of_abs_le hl)
    have := Real.exp_one_lt_d9; linarith
  have hT3 : |1 + T.q x| ≤ 3 * (1 + Q) := by
    rw [hT, abs_mul, abs_of_pos h3, abs_of_pos (Real.exp_pos _)]
    nlinarith [Real.exp_pos (ell T M x)]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_right hT3 (abs_nonneg _)
  · rw [abs_div, abs_mul, abs_of_pos h3, mul_comm (|M.q1 x|), mul_div_assoc]
    have : |M.q1 x| / (1 + M.q x) ≤ Q / μ := div_le_div₀ hZ.hQ (hZ.b1 x hx) hZ.hμ (hZ.lb x)
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right this (abs_nonneg _)

end Obs

end PaperVerify.Chen
