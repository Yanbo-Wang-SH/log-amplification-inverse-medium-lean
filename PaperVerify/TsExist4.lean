import PaperVerify.FixPt

/-!
# Existence of the truncated solution, step 4: the Riccati pair driven by `q_ℓ = (1+q)e^ℓ - 1`
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory
open PaperVerify.RLM PaperVerify.Bao
open scoped ComplexConjugate Real

namespace PaperVerify.Chen

namespace Ex

variable (M : Med)

/-- the exact data `d(k) = p₊(0,k)` -/
noncomputable def dM (k : ℝ) : ℂ := pz M.q k 0
/-- `q_ℓ = (1+q) e^{ℓ} - 1` -/
noncomputable def qL (ℓ : ℝ → ℝ) (x : ℝ) : ℝ := (1 + M.q x) * Real.exp (ℓ (cl x)) - 1

variable {M} {μ Q : ℝ} (hZ : M.InZ μ Q)
include hZ

lemma onepq_le (x : ℝ) : 1 + M.q x ≤ 1 + Q := by
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · linarith [(abs_le.1 (hZ.b0 x hx)).2]
  · have : M.q x = 0 := M.h0 x fun h => hx (Ioo_subset_Icc_self h)
    linarith [hZ.hQ]

lemma onepq_pos' (x : ℝ) : 0 < 1 + M.q x := lt_of_lt_of_le hZ.hμ (hZ.lb x)

lemma cont_dM : Continuous (dM M) := by
  have h := (continuous_pzE hZ).comp (continuous_id.prodMk (continuous_const (y := (0:ℝ))))
  refine h.congr fun k => ?_
  show pzE M.q k 0 = pz M.q k 0
  exact pzE_eq k (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl, zero_le_one⟩)

lemma dM_re (k : ℝ) : 0 < (dM M k).re :=
  lt_of_lt_of_le (div_pos hZ.hμ (Obs.Ebar_pos hZ)) (pz_bound_real hZ k ⟨le_rfl, zero_le_one⟩).2

lemma dM_neg (k : ℝ) : dM M (-k) = conj (dM M k) := by
  simp only [dM]; push_cast
  exact pz_neg M.qc (UHP.hN hZ) (UHP.hqN hZ) k ⟨le_rfl, zero_le_one⟩

variable {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ) (hb : ∀ x, |ℓ x| ≤ 1 / 2)
include hℓ

lemma cont_qL : Continuous (qL M ℓ) :=
  ((continuous_const.add M.qc).mul (Real.continuous_exp.comp (hℓ.comp cl_cont))).sub continuous_const

lemma qL_pos (x : ℝ) : 0 < 1 + qL M ℓ x := by
  simp only [qL]; have := onepq_pos' hZ x; have := Real.exp_pos (ℓ (cl x)); nlinarith

include hb

lemma qL_N (x : ℝ) : |1 + qL M ℓ x| ≤ 2 * (1 + Q) := by
  rw [abs_of_pos (qL_pos hZ hℓ x)]
  simp only [qL, add_sub_cancel]
  have h1 := onepq_le hZ x
  have h2 : Real.exp (ℓ (cl x)) ≤ 2 := by
    have := Real.exp_le_exp.2 (le_of_abs_le (hb (cl x)))
    have := Real.exp_one_lt_d9
    have e : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  have := onepq_pos' hZ x
  nlinarith [Real.exp_pos (ℓ (cl x))]

lemma N_ge : 1 ≤ 2 * (1 + Q) := by linarith [hZ.hQ]

lemma qL_nonneg (x : ℝ) : 0 ≤ 1 + qL M ℓ x := (qL_pos hZ hℓ x).le

lemma test_cp : Continuous (Function.uncurry (pE (qL M ℓ) (dM M))) :=
  cont_pE (cont_qL hZ hℓ) (N_ge hZ hℓ hb) (qL_N hZ hℓ hb) (cont_dM hZ) (dM_re hZ)

lemma test_cpm : Continuous (Function.uncurry (pmE (qL M ℓ))) := by
  have h := cont_pE (cont_qL hZ hℓ) (N_ge hZ hℓ hb) (qL_N hZ hℓ hb) (d := fun _ => (1:ℂ))
    continuous_const (fun _ => by norm_num)
  have h3 := h.comp (continuous_fst.prodMk continuous_snd.neg)
  refine h3.congr fun z => ?_
  obtain ⟨x, k⟩ := z
  show pE (qL M ℓ) (fun _ => 1) x (-k) = pmE (qL M ℓ) x k
  rfl

lemma test_ric (k x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => pE (qL M ℓ) (dM M) x k)
      (I * k * (1 + (qL M ℓ x : ℂ)) - I * k * pE (qL M ℓ) (dM M) x k ^ 2) x :=
  ric_pE (cont_qL hZ hℓ) (N_ge hZ hℓ hb) (qL_N hZ hℓ hb) (dM_re hZ) k hx

lemma test_ricm (k x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => pmE (qL M ℓ) x k)
      (-(I * k * (1 + (qL M ℓ x : ℂ))) + I * k * pmE (qL M ℓ) x k ^ 2) x := by
  have := ric_pE (cont_qL hZ hℓ) (N_ge hZ hℓ hb) (qL_N hZ hℓ hb) (d := fun _ => (1:ℂ))
    (fun _ => by norm_num) (-k) hx
  refine this.congr_deriv ?_
  simp only [pmE]; push_cast; ring

lemma test_init (k : ℝ) : pE (qL M ℓ) (dM M) 0 k = dM M k :=
  pE_zero (cont_qL hZ hℓ) (N_ge hZ hℓ hb) (qL_N hZ hℓ hb) k

lemma test_initm (k : ℝ) : pmE (qL M ℓ) 0 k = 1 :=
  pE_zero (cont_qL hZ hℓ) (N_ge hZ hℓ hb) (qL_N hZ hℓ hb) (d := fun _ => (1:ℂ)) (-k)

/-- the Riccati pair driven by `q_ℓ` -/
noncomputable def rsL (a : ℝ) : RS a :=
  ⟨pE (qL M ℓ) (dM M), pmE (qL M ℓ), qL M ℓ, dM M, test_cp hZ hℓ hb, test_cpm hZ hℓ hb,
    cont_qL hZ hℓ, test_ric hZ hℓ hb, test_ricm hZ hℓ hb, test_init hZ hℓ hb, test_initm hZ hℓ hb⟩

end Ex

end PaperVerify.Chen
