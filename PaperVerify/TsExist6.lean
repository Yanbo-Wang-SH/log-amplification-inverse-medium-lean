import PaperVerify.TsExist5

/-!
# Existence of the truncated solution, step 6: the invariance estimate
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory
open PaperVerify.RLM PaperVerify.Bao
open scoped ComplexConjugate Real

namespace PaperVerify.Chen

namespace Ex

variable {M : Med} {μ Q : ℝ} (hZ : M.InZ μ Q)
  {K : ℝ} {m : ℕ} (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
include hZ hq hK

/-- `log(1+q(x)) = ∫₀ˣ q'/(1+q)` -/
lemma log_int {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + M.q x) = ∫ s in (0:ℝ)..x, M.q1 s / (1 + M.q s) := by
  have hpos := onepq_pos' hZ
  have hd : ∀ s, HasDerivAt (fun s => Real.log (1 + M.q s)) (M.q1 s / (1 + M.q s)) s := fun s =>
    ((M.hd s).const_add 1).log (hpos s).ne'
  have hc : Continuous fun s => M.q1 s / (1 + M.q s) :=
    M.hc1.div (continuous_const.add M.qc) fun s => (hpos s).ne'
  rw [integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable _ _)]
  simp [M.h0 0 (by simp)]

theorem psi_inv (hm : 6 ≤ m) {a : ℝ} (ha : a5 μ Q K m ≤ a) {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ)
    (hφ : ∀ x, |ℓ x| ≤ phiL μ Q K m a x) :
    ∀ x ∈ Icc (0:ℝ) 1, |Psi M a ℓ x| ≤ phiL μ Q K m a x := by
  -- constants
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha
  have hap : 0 < a := by linarith
  have haG : 4 * (Med.Ebar μ Q ^ 2 / μ) * Gc μ Q K m ≤ a :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans ha
  have haG2 : 8 / π * (Med.Ebar μ Q ^ 2 / μ) * Gc μ Q K m ^ 2 ≤ a :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans ha
  have hb : ∀ x, |ℓ x| ≤ 1 / 2 := fun x => (hφ x).trans (phiL_le_half hZ hq hK (by omega) ha x)
  have hQ := hZ.hQ
  have hμ := hZ.hμ
  have hT := Obs.cTr_nonneg hZ hq hK
  have hl := lam0_pos hZ hq hK
  have hcA := Obs.cA_pos hZ hq hK
  set E2 := Med.Ebar μ Q ^ 2 / μ with hE2
  have hE2p : 0 < E2 := div_pos (pow_pos (Obs.Ebar_pos hZ) 2) hμ
  set s0 := a ^ (m - 1) with hs0
  have hs5 : a ^ 5 ≤ s0 := pow_le_pow_right₀ ha1 (by omega)
  have hs0p : 0 < s0 := by positivity
  set l0 := lam0 μ Q K m
  set P0 := Phi0 μ Q K m a with hP0
  have hP0e : P0 = 4 * (Obs.cTr μ Q K m + 1) / s0 := rfl
  have hP0p : 0 < P0 := by rw [hP0e]; positivity
  set H := Hc μ Q K m a with hH_def
  have hHp : 0 < H := by simp only [H, Hc]; positivity
  set η := 2 * E2 * a * H with hη_def
  have hηG : η = Gc μ Q K m * a / s0 := by
    simp only [η, H, Hc, Gc, P0, Phi0, hE2]; ring
  have hGp : 0 < Gc μ Q K m := by simp only [Gc]; positivity
  have hsmall : E2 * a * (2 * E2 * a * H) ≤ 1 / 4 := by
    show E2 * a * η ≤ 1 / 4
    rw [hηG]
    have key : 4 * (E2 * Gc μ Q K m * a ^ 2) ≤ s0 := by
      calc 4 * (E2 * Gc μ Q K m * a ^ 2) = (4 * E2 * Gc μ Q K m) * a ^ 2 := by ring
        _ ≤ a * a ^ 2 := by gcongr
        _ = a ^ 3 := by ring
        _ ≤ a ^ 5 := pow_le_pow_right₀ ha1 (by norm_num)
        _ ≤ s0 := hs5
    rw [show E2 * a * (Gc μ Q K m * a / s0) = (E2 * Gc μ Q K m * a ^ 2) / s0 by ring,
      div_le_iff₀ hs0p]
    linarith
  have hη0 : 0 ≤ η := by positivity
  obtain ⟨T, hT_def⟩ : ∃ T : RS a, T = rsL hZ hℓ hb a := ⟨_, rfl⟩
  have hTp : ∀ x k, T.p x k = pE (qL M ℓ) (dM M) x k := fun _ _ => by subst hT_def; rfl
  have hTpm : ∀ x k, T.pm x k = pmE (qL M ℓ) x k := fun _ _ => by subst hT_def; rfl
  have hTd : ∀ k, T.d k = pz M.q k 0 := fun _ => by subst hT_def; rfl
  have hTq : ∀ x, T.q x = qL M ℓ x := fun _ => by subst hT_def; rfl
  have hhh : ∀ t ∈ Icc (0:ℝ) 1, |RObs.hh T M t| ≤ 2 * (1 + Q) * |ℓ t| := by
    intro t ht
    show |T.q t - M.q t| ≤ _
    rw [hTq, qL, cl_of_mem ht]
    rw [show (1 + M.q t) * Real.exp (ℓ t) - 1 - M.q t = (1 + M.q t) * (Real.exp (ℓ t) - 1) by ring,
      abs_mul, abs_of_pos (onepq_pos' hZ t)]
    have h2 := Real.abs_exp_sub_one_le (x := ℓ t) (by linarith [hb t])
    calc (1 + M.q t) * |Real.exp (ℓ t) - 1| ≤ (1 + Q) * (2 * |ℓ t|) :=
          mul_le_mul (onepq_le hZ t) h2 (abs_nonneg _) (by linarith)
      _ = 2 * (1 + Q) * |ℓ t| := by ring
  have hφx : ∀ t ∈ Icc (0:ℝ) 1, phiL μ Q K m a t = P0 * Real.exp (l0 * t) := fun t ht => by
    simp only [phiL, cl_of_mem ht]; rfl
  have hHb : ∀ t ∈ Icc (0:ℝ) 1, |RObs.hh T M t| ≤ H := by
    intro t ht
    refine (hhh t ht).trans ?_
    have h1 := hφ t
    rw [hφx t ht] at h1
    have h2 : Real.exp (l0 * t) ≤ Real.exp l0 := Real.exp_le_exp.2 (by nlinarith [ht.1, ht.2])
    simp only [H, Hc]
    calc 2 * (1 + Q) * |ℓ t| ≤ 2 * (1 + Q) * (P0 * Real.exp (l0 * t)) := by gcongr
      _ ≤ 2 * (1 + Q) * P0 * Real.exp l0 := by
          rw [mul_assoc (2 * (1 + Q)) P0]; gcongr
  have Hbox : ∀ t ∈ Icc (0:ℝ) 1, ∀ k ∈ Icc (-a) a,
      ‖RObs.epE T (M := M) k t‖ ≤ η ∧ ‖RObs.emE T (M := M) k t‖ ≤ η := by
    intro t ht k hk
    have hk' : |k| ≤ a := abs_le.2 hk
    rw [RObs.epE_eq T hZ ht, RObs.emE_eq T hZ ht]
    exact ⟨RObs.ep_crude T hZ hHp hHb hsmall hap hk' (hTd k) t ht,
      RObs.em_crude T hZ hHp hHb hsmall hap hk' t ht⟩
  -- the derivative of `Ψ`
  set g : ℝ → ℝ := fun s => 2 / π * (Fl M ℓ a s).re - M.q1 s / (1 + M.q s) with hg
  have hFc : Continuous fun s => Fl M ℓ a s := by
    have h : Continuous fun s => ∫ k in (-a)..a, (T.p s k - T.pm s k) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (T.cp.sub T.cpm) _ _
    refine h.congr fun s => ?_
    simp only [Fl, hTp, hTpm]
  have hgc : Continuous g :=
    (continuous_const.mul (Complex.continuous_re.comp hFc)).sub
      (M.hc1.div (continuous_const.add M.qc) fun s => (onepq_pos' hZ s).ne')
  have hPsi : ∀ x ∈ Icc (0:ℝ) 1, Psi M a ℓ x = ∫ s in (0:ℝ)..x, g s := by
    intro x hx
    simp only [Psi, log_int hZ hq hK hx.1, hg]
    rw [intervalIntegral.integral_sub (f := fun s => 2 / π * (Fl M ℓ a s).re)
      (g := fun s => M.q1 s / (1 + M.q s))
      ((continuous_const.mul (Complex.continuous_re.comp hFc)).intervalIntegrable _ _)
      ((M.hc1.div (continuous_const.add M.qc) fun s => (onepq_pos' hZ s).ne').intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
  -- pointwise bound for `g`
  set Bq := 2 / π * (4 * a ^ 2 * E2 * η ^ 2) + Obs.cTr μ Q K m / s0 with hBq
  have hBq : Bq ≤ P0 / 4 := by
    have h1 : 2 / π * (4 * a ^ 2 * E2 * η ^ 2) ≤ 1 / s0 := by
      rw [hηG]
      have key : 8 / π * E2 * Gc μ Q K m ^ 2 * a ^ 4 ≤ s0 := by
        calc 8 / π * E2 * Gc μ Q K m ^ 2 * a ^ 4 ≤ a * a ^ 4 := by gcongr
          _ = a ^ 5 := by ring
          _ ≤ s0 := hs5
      rw [show 2 / π * (4 * a ^ 2 * E2 * (Gc μ Q K m * a / s0) ^ 2) =
        (8 / π * E2 * Gc μ Q K m ^ 2 * a ^ 4) / s0 / s0 by field_simp; ring]
      calc (8 / π * E2 * Gc μ Q K m ^ 2 * a ^ 4) / s0 / s0 ≤ s0 / s0 / s0 := by gcongr
        _ = 1 / s0 := by rw [div_self hs0p.ne']
    rw [hP0e]
    have : (Obs.cTr μ Q K m + 1) / s0 = Obs.cTr μ Q K m / s0 + 1 / s0 := by ring
    linarith [show 4 * (Obs.cTr μ Q K m + 1) / s0 / 4 = (Obs.cTr μ Q K m + 1) / s0 by ring]
  have hgb : ∀ s ∈ Icc (0:ℝ) 1, |g s| ≤ Obs.cA μ Q K m * (∫ t in (0:ℝ)..s, |ℓ t|) + Bq := by
    intro s hs
    set S := ∫ k in (-a)..a, (RObs.epE T (M := M) k s - RObs.emE T (M := M) k s)
    set R := ∫ k in (-a)..a, fTr M s (k : ℂ)
    have hsplit : Fl M ℓ a s = S + R := by
      have hep := (RObs.cont_epE T hZ).comp (continuous_id.prodMk (continuous_const (y := s)))
      have hem := (RObs.cont_emE T hZ).comp (continuous_id.prodMk (continuous_const (y := s)))
      have hp1 := (continuous_pzE hZ).comp (continuous_id.prodMk (continuous_const (y := s)))
      have hp2 := (continuous_pzE hZ.refl).comp (continuous_id.prodMk (continuous_const (y := 1 - s)))
      have e1 : Fl M ℓ a s = ∫ k in (-a)..a, ((RObs.epE T (M := M) k s - RObs.emE T (M := M) k s) +
          (pzE M.q k s - pzE (Med.refl M).q k (1 - s))) := by
        unfold Fl; refine integral_congr fun k _ => ?_
        simp only [RObs.epE, RObs.emE, hTp, hTpm]; ring
      rw [e1, intervalIntegral.integral_add (f := fun k => RObs.epE T (M := M) k s - RObs.emE T (M := M) k s)
        (g := fun k => pzE M.q k s - pzE (Med.refl M).q k (1 - s))
        ((hep.sub hem).intervalIntegrable _ _) ((hp1.sub hp2).intervalIntegrable _ _)]
      rw [show (∫ k in (-a)..a, (pzE M.q k s - pzE (Med.refl M).q k (1 - s))) = R from
        integral_congr fun k _ => by simp only [fTr, pm, pzE_eq k hs, pzE_eq k (mem_refl hs)]]
    have hS := RObs.sum_bound T hZ hq hK (by omega) ha1 (fun k _ => hTd k) le_rfl hη0 Hbox hs
    have hR := trace_trunc hZ hq hK (by omega : 2 ≤ m) hs ha1
    have e : g s = (2 / π * S).re + (2 / π * R - ((M.q1 s / (1 + M.q s) : ℝ) : ℂ)).re := by
      have hre : ∀ z : ℂ, (2 / (π : ℂ) * z).re = 2 / π * z.re := fun z => by
        rw [show (2 / (π : ℂ)) = ((2 / π : ℝ) : ℂ) by push_cast; ring, re_ofReal_mul]
      simp only [hg, hsplit, sub_re, ofReal_re, add_re]
      rw [hre, hre]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have hpi : 0 < 2 / π := by positivity
    have h1 : |(2 / π * S).re| ≤ 2 / π * ‖S‖ := by
      refine (abs_re_le_norm _).trans (le_of_eq ?_)
      rw [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
    have h2 : |(2 / π * R - ((M.q1 s / (1 + M.q s) : ℝ) : ℂ)).re| ≤ Obs.cTr μ Q K m / s0 := by
      refine (abs_re_le_norm _).trans ?_
      rw [norm_sub_rev]; exact hR
    have hint : (∫ t in (0:ℝ)..s, |RObs.hh T M t|) ≤ 2 * (1 + Q) * ∫ t in (0:ℝ)..s, |ℓ t| := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hs.1 ((T.cq.sub M.qc).abs.intervalIntegrable _ _)
        ((continuous_const.mul hℓ.abs).intervalIntegrable _ _)
        fun t ht => hhh t ⟨ht.1, ht.2.trans hs.2⟩
    have hc7 := Obs.c7_nonneg hZ hq hK
    have h3 : ‖S‖ ≤ c7 μ Q K m * (2 * (1 + Q) * ∫ t in (0:ℝ)..s, |ℓ t|) + 4 * a ^ 2 * E2 * η ^ 2 :=
      hS.trans (by gcongr)
    have := mul_le_mul_of_nonneg_left h3 hpi.le
    simp only [Obs.cA, hBq]
    nlinarith
  -- the exponential bound
  intro x hx
  rw [hPsi x hx, hφx x hx]
  have hA0 : 0 ≤ Obs.cA μ Q K m * P0 / l0 + P0 / 4 := by positivity
  have hgexp : ∀ s ∈ Icc 0 x, |g s| ≤ (Obs.cA μ Q K m * P0 / l0 + P0 / 4) * Real.exp (l0 * s) := by
    intro s hs
    have hs1 : s ∈ Icc (0:ℝ) 1 := ⟨hs.1, hs.2.trans hx.2⟩
    have hin : |(∫ t in (0:ℝ)..s, |ℓ t|)| ≤ P0 * Real.exp (l0 * s) / l0 :=
      int_le_exp hl hP0p.le hs.1 fun t ht => by
        rw [abs_abs]
        have := hφ t; rwa [hφx t ⟨ht.1, ht.2.trans hs1.2⟩] at this
    have he1 : 1 ≤ Real.exp (l0 * s) := Real.one_le_exp (by nlinarith [hs.1])
    calc |g s| ≤ Obs.cA μ Q K m * (∫ t in (0:ℝ)..s, |ℓ t|) + Bq := hgb s hs1
      _ ≤ Obs.cA μ Q K m * (P0 * Real.exp (l0 * s) / l0) + P0 / 4 := by
          gcongr; exact (le_abs_self _).trans hin
      _ ≤ (Obs.cA μ Q K m * P0 / l0 + P0 / 4) * Real.exp (l0 * s) := by
          rw [add_mul]
          have : P0 / 4 ≤ P0 / 4 * Real.exp (l0 * s) := le_mul_of_one_le_right (by positivity) he1
          have e : Obs.cA μ Q K m * (P0 * Real.exp (l0 * s) / l0) =
            Obs.cA μ Q K m * P0 / l0 * Real.exp (l0 * s) := by ring
          linarith
  refine (int_le_exp (g := g) hl hA0 hx.1 hgexp).trans ?_
  have hl1 : 1 ≤ l0 := by simp only [l0, lam0]; linarith
  have hcl : Obs.cA μ Q K m / l0 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; simp only [l0, lam0]; linarith
  rw [div_le_iff₀ hl]
  have : (Obs.cA μ Q K m * P0 / l0 + P0 / 4) ≤ P0 * l0 := by
    have h1 : Obs.cA μ Q K m * P0 / l0 ≤ 1 / 2 * P0 := by
      rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right hcl hP0p.le
    have h2 : P0 ≤ P0 * l0 := le_mul_of_one_le_right hP0p.le hl1
    linarith
  have hE := Real.exp_pos (l0 * x)
  nlinarith

end Ex

end PaperVerify.Chen
