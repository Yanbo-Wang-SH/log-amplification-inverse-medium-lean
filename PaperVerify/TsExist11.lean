import PaperVerify.TsExist10

/-!
# Existence of the truncated solution for `m ≥ 4`: the fixed point
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory
open PaperVerify.RLM PaperVerify.Bao
open scoped ComplexConjugate Real

namespace PaperVerify.Chen

namespace Ex

variable {M : Med} {μ Q : ℝ} (hZ : M.InZ μ Q)
  {K : ℝ} {m : ℕ} (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
include hZ hq hK

omit hq hK in
lemma Psi_cont {a : ℝ} {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ) (hb : ∀ x, |ℓ x| ≤ 1 / 2) :
    Continuous (Psi M a ℓ) := by
  have h1 := cont_Fl hZ (a := a) hℓ hb
  exact (continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun _ s => (Fl M ℓ a s).re) ((Complex.continuous_re.comp h1).comp continuous_snd)
    continuous_id)).sub ((continuous_const.add M.qc).log fun x => (onepq_pos' hZ x).ne')

omit hq hK in
lemma Psi_hasDerivAt {a : ℝ} {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ) (hb : ∀ x, |ℓ x| ≤ 1 / 2) (x : ℝ) :
    HasDerivAt (Psi M a ℓ) (gF M a ℓ x) x := by
  have h1 := cont_Fl hZ (a := a) hℓ hb
  have hc : Continuous fun s => (Fl M ℓ a s).re := Complex.continuous_re.comp h1
  have hI := (hc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hL : HasDerivAt (fun s => Real.log (1 + M.q s)) (M.q1 x / (1 + M.q x)) x :=
    ((M.hd x).const_add 1).log (onepq_pos' hZ x).ne'
  exact (hI.const_mul (2 / π)).sub hL

omit hq hK in
lemma Psi_zero {a : ℝ} (ℓ : ℝ → ℝ) : Psi M a ℓ 0 = 0 := by
  simp [Psi, M.h0 0 (by simp)]

lemma phiL_proj (a : ℝ) (t : ℝ) :
    phiL μ Q K m a (projIcc (0:ℝ) 1 zero_le_one t) = phiL μ Q K m a t := by
  simp only [phiL]
  congr 2
  rw [cl_of_mem (projIcc (0:ℝ) 1 zero_le_one t).2]; rfl

/-- **Existence of the truncated solution, `m ≥ 4`** -/
theorem ts_exists4 (hm : 4 ≤ m) {a : ℝ} (ha6 : a6 μ Q K m ≤ a) :
    ∃ T : TS a, ∀ k, T.d k = pz M.q k 0 := by
  have ha : a5 μ Q K m ≤ a := (le_max_left _ _).trans ha6
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha
  have hap : 0 < a := by linarith
  have hhalf := phiL_le_half hZ hq hK hm ha
  obtain ⟨ℓ, hc, hφ, hfix⟩ := fixed_point_tube_good (cont_phiL μ Q K m a) (phiL_nonneg hZ hq hK hap)
    (phiL_proj hZ hq hK a) (Psi M a)
    (fun ℓ hℓ hφ => (Psi_cont hZ hℓ fun x => (hφ x).trans (hhalf x)).continuousOn)
    (Good μ Q K m a)
    ⟨continuous_const, fun x => by simpa using phiL_nonneg hZ hq hK hap x, rfl,
      fun _ => 0, continuous_const, fun x _ => hasDerivAt_const x (0:ℝ), fun x _ => by
        simpa using mul_nonneg (lam0_pos hZ hq hK).le (phiL_nonneg hZ hq hK hap x)⟩
    (fun ℓ hG x hx => (psi_inv4 hZ hq hK hm ha6 hG x hx).1)
    (fun ℓ hG => by
      have hℓ := hG.1
      have hb : ∀ x, |ℓ x| ≤ 1 / 2 := fun x => (hG.2.1 x).trans (hhalf x)
      refine ⟨(Psi_cont hZ hℓ hb).comp (continuous_subtype_val.comp continuous_projIcc),
        fun t => ?_, ?_, gF M a ℓ, ?_, fun x hx => ?_, fun x hx => ?_⟩
      · rw [← phiL_proj hZ hq hK a t]
        exact (psi_inv4 hZ hq hK hm ha6 hG _ (projIcc (0:ℝ) 1 zero_le_one t).2).1
      · show Psi M a ℓ (projIcc (0:ℝ) 1 zero_le_one 0 : ℝ) = 0
        rw [projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩]; exact Psi_zero hZ ℓ
      · have h1 := cont_Fl hZ (a := a) hℓ hb
        exact (continuous_const.mul (Complex.continuous_re.comp h1)).sub
          (M.hc1.div (continuous_const.add M.qc) fun s => (onepq_pos' hZ s).ne')
      · refine (Psi_hasDerivAt hZ hℓ hb x).congr_of_eventuallyEq ?_
        filter_upwards [Icc_mem_nhds hx.1 hx.2] with s hs
        show Psi M a ℓ (projIcc (0:ℝ) 1 zero_le_one s : ℝ) = Psi M a ℓ s
        rw [projIcc_of_mem zero_le_one hs]
      · exact (psi_inv4 hZ hq hK hm ha6 hG x hx).2)
    (L := Lc μ Q a) (by have := hZ.hQ; unfold Lc; positivity)
    (fun ℓ1 ℓ2 h1 h1φ h2 h2φ => psi_lip hZ hq hK hm ha h1 h1φ h2 h2φ)
  have hb : ∀ x, |ℓ x| ≤ 1 / 2 := fun x => (hφ x).trans (hhalf x)
  have hqc := cont_qL hZ hc
  refine ⟨⟨pE (qL M ℓ) (dM M), pmE (qL M ℓ), qL M ℓ, dM M, test_cp hZ hc hb, test_cpm hZ hc hb,
    hqc, test_ric hZ hc hb, test_ricm hZ hc hb, test_init hZ hc hb, test_initm hZ hc hb,
    fun x _ => qL_pos hZ hc x, fun x hx => ?_⟩, fun k => rfl⟩
  -- the trace formula
  have h1 : Real.log (1 + qL M ℓ x) = Real.log (1 + M.q x) + ℓ x := by
    simp only [qL, cl_of_mem hx, add_sub_cancel]
    rw [Real.log_mul (onepq_pos' hZ x).ne' (Real.exp_pos _).ne', Real.log_exp]
  have h2 : ℓ x = Psi M a ℓ x := hfix x hx
  have h3 : Real.log (1 + qL M ℓ x) = 2 / π * ∫ s in (0:ℝ)..x, (Fl M ℓ a s).re := by
    rw [h1, h2, Psi]; ring
  have h4 : (∫ s in (0:ℝ)..x, ∫ k in -a..a, (pE (qL M ℓ) (dM M) s k - pmE (qL M ℓ) s k)) =
      ((∫ s in (0:ℝ)..x, (Fl M ℓ a s).re : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine integral_congr fun s _ => ?_
    have := Fl_real hZ hc hb (a := a) s
    show Fl M ℓ a s = ((Fl M ℓ a s).re : ℂ)
    apply Complex.ext
    · simp
    · simp [this]
  rw [h4, h3]; push_cast; ring

end Ex

end PaperVerify.Chen
