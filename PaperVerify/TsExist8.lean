import PaperVerify.TsExist7

/-!
# Existence of the truncated solution, step 8: the fixed point and the truncated solution

For `m ≥ 6` and `a ≥ a₅(μ,Q,K,m)` the truncated observable problem with the exact data
`d(k) = p₊(0,k)` has a solution `T : TS a`.
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory
open PaperVerify.RLM PaperVerify.Bao
open scoped ComplexConjugate Real

namespace PaperVerify.Chen

namespace Ex

variable {M : Med} {μ Q : ℝ} (hZ : M.InZ μ Q)
include hZ

lemma cont_Fl {a : ℝ} {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ) (hb : ∀ x, |ℓ x| ≤ 1 / 2) :
    Continuous (Fl M ℓ a) := by
  obtain ⟨T, hT⟩ : ∃ T : RS a, T = rsL hZ hℓ hb a := ⟨_, rfl⟩
  have hp : ∀ x k, T.p x k = pE (qL M ℓ) (dM M) x k := fun _ _ => by subst hT; rfl
  have hm : ∀ x k, T.pm x k = pmE (qL M ℓ) x k := fun _ _ => by subst hT; rfl
  have h : Continuous fun s => ∫ k in (-a)..a, (T.p s k - T.pm s k) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (T.cp.sub T.cpm) _ _
  exact h.congr fun s => by simp only [Fl, hp, hm]

lemma Fl_real {a : ℝ} {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ) (hb : ∀ x, |ℓ x| ≤ 1 / 2) (s : ℝ) :
    (Fl M ℓ a s).im = 0 := by
  have hc := cont_qL hZ hℓ
  have hN := N_ge hZ hℓ hb
  have hqN := qL_N hZ hℓ hb
  unfold Fl
  refine Lin.im_int_symm (fun k => ?_) a
  have h1 := pE_neg hc hN hqN (dM_neg hZ) s k
  have h2 := pE_neg hc hN hqN (d := fun _ => (1:ℂ)) (fun _ => by simp) s (-k)
  rw [neg_neg] at h2
  simp only [pmE, neg_neg, map_sub, h1, h2, conj_conj]

variable {K : ℝ} {m : ℕ} (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
include hq hK

/-- **Existence of the truncated solution** with the exact data -/
theorem ts_exists (hm : 6 ≤ m) {a : ℝ} (ha : a5 μ Q K m ≤ a) :
    ∃ T : TS a, ∀ k, T.d k = pz M.q k 0 := by
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha
  have hap : 0 < a := by linarith
  have hhalf := phiL_le_half hZ hq hK (by omega) ha
  obtain ⟨ℓ, hc, hφ, hfix⟩ := fixed_point_tube (cont_phiL μ Q K m a) (phiL_nonneg hZ hq hK hap)
    (Psi M a)
    (fun ℓ hℓ hφ => by
      have hb : ∀ x, |ℓ x| ≤ 1 / 2 := fun x => (hφ x).trans (hhalf x)
      have h1 := cont_Fl hZ (a := a) hℓ hb
      refine (Continuous.continuousOn ?_)
      exact (continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun _ s => (Fl M ℓ a s).re) ((Complex.continuous_re.comp h1).comp continuous_snd)
        continuous_id)).sub
        ((continuous_const.add M.qc).log fun x => (onepq_pos' hZ x).ne'))
    (fun ℓ hℓ hφ => psi_inv hZ hq hK hm ha hℓ hφ)
    (L := Lc μ Q a) (by have := hZ.hQ; unfold Lc; positivity)
    (fun ℓ1 ℓ2 h1 h1φ h2 h2φ => psi_lip hZ hq hK (by omega) ha h1 h1φ h2 h2φ)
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
