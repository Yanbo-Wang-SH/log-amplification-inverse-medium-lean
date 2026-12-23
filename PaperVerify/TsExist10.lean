import PaperVerify.TsExist8
import PaperVerify.RsIbp
import PaperVerify.FixPt2

/-!
# Existence of the truncated solution for `m ≥ 4`

For `ℓ` with `ℓ(0) = 0` and `|ℓ'| ≤ λ₀φ`, the error `h = q_ℓ - q` is `C¹` and the integration by
parts bound (`RsIbp.lean`) gives `|e±| ≤ 2C_e(H,H') = O(a^{-(m-1)})` without the factor `a` of the
crude bound; then the quadratic term in the trace identity is `O(a²/a^{2(m-1)})`, which is
`≤ a^{-(m-1)}` as soon as `m ≥ 4`.  The fixed point is obtained with `fixed_point_tube_good`, the
good set being the `ℓ` above (the Picard iterates are `C¹`).
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory
open PaperVerify.RLM PaperVerify.Bao
open scoped ComplexConjugate Real

namespace PaperVerify.Chen

namespace Ex

/-- `Ψ'` -/
noncomputable def gF (M : Med) (a : ℝ) (ℓ : ℝ → ℝ) (s : ℝ) : ℝ :=
  2 / π * (Fl M ℓ a s).re - M.q1 s / (1 + M.q s)

/-- constants of the integration by parts (times `a^{m-1}`) -/
noncomputable def Hn (μ Q K : ℝ) (m : ℕ) : ℝ :=
  2 * (1 + Q) * (4 * (Obs.cTr μ Q K m + 1)) * Real.exp (lam0 μ Q K m)
noncomputable def Hn' (μ Q K : ℝ) (m : ℕ) : ℝ :=
  (2 * Q + 2 * (1 + Q) * lam0 μ Q K m) * (4 * (Obs.cTr μ Q K m + 1)) * Real.exp (lam0 μ Q K m)
noncomputable def Cg (μ Q K : ℝ) (m : ℕ) : ℝ := Obs.Ce μ Q (Hn μ Q K m) (Hn' μ Q K m)
noncomputable def a6 (μ Q K : ℝ) (m : ℕ) : ℝ :=
  max (a5 μ Q K m) (max (8 * (Med.Ebar μ Q ^ 2 / μ) * Cg μ Q K m)
    (32 / π * (Med.Ebar μ Q ^ 2 / μ) * Cg μ Q K m ^ 2))

/-- the good set: `C¹`, `ℓ(0) = 0`, `|ℓ| ≤ φ`, `|ℓ'| ≤ λ₀φ` -/
def Good (μ Q K : ℝ) (m : ℕ) (a : ℝ) (ℓ : ℝ → ℝ) : Prop :=
  Continuous ℓ ∧ (∀ x, |ℓ x| ≤ phiL μ Q K m a x) ∧ ℓ 0 = 0 ∧
    ∃ ℓ' : ℝ → ℝ, Continuous ℓ' ∧ (∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt ℓ (ℓ' x) x) ∧
      ∀ x ∈ Icc (0:ℝ) 1, |ℓ' x| ≤ lam0 μ Q K m * phiL μ Q K m a x

variable {M : Med} {μ Q : ℝ} (hZ : M.InZ μ Q)
  {K : ℝ} {m : ℕ} (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
include hZ hq hK

omit hq hK in
lemma Ce_pos {H H' : ℝ} (hH : 0 < H) (hH' : 0 ≤ H') : 0 < Obs.Ce μ Q H H' := by
  have hE := Obs.Ebar_pos (M := M) hZ
  have hb : 0 < μ / Med.Ebar μ Q := div_pos hZ.hμ hE
  have hHb : 0 ≤ Med.Hbar μ Q :=
    (norm_nonneg _).trans (M.Yp_le hZ (k := 1) one_ne_zero ⟨le_rfl, zero_le_one⟩)
  have hN := Med.Nbar_pos hZ.hQ
  have hE2 : 0 ≤ Med.Ebar μ Q ^ 2 / μ := div_nonneg (sq_nonneg _) hZ.hμ.le
  unfold Obs.Ce
  have h1 : 0 < H / (2 * (μ / Med.Ebar μ Q)) := by positivity
  have h2 : 0 ≤ H' / (2 * (μ / Med.Ebar μ Q)) + H * (Med.Hbar μ Q * (Med.Nbar Q + Med.Ebar μ Q)) /
      (2 * (μ / Med.Ebar μ Q) ^ 2) := by positivity
  have := mul_nonneg hE2 h2
  linarith

set_option maxHeartbeats 800000 in
/-- **invariance on the good set** (`m ≥ 4`): `|Ψℓ| ≤ φ` and `|Ψ'ℓ| ≤ λ₀φ` -/
theorem psi_inv4 (hm : 4 ≤ m) {a : ℝ} (ha6 : a6 μ Q K m ≤ a) {ℓ : ℝ → ℝ}
    (hG : Good μ Q K m a ℓ) :
    ∀ x ∈ Icc (0:ℝ) 1, |Psi M a ℓ x| ≤ phiL μ Q K m a x ∧
      |gF M a ℓ x| ≤ lam0 μ Q K m * phiL μ Q K m a x := by
  obtain ⟨hℓ, hφ, hℓ0, ℓ', hℓ'c, hℓd, hℓ'b⟩ := hG
  have ha : a5 μ Q K m ≤ a := (le_max_left _ _).trans ha6
  -- constants
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha
  have hap : 0 < a := by linarith
  have hb : ∀ x, |ℓ x| ≤ 1 / 2 := fun x => (hφ x).trans (phiL_le_half hZ hq hK (by omega) ha x)
  have hQ := hZ.hQ
  have hμ := hZ.hμ
  have hT := Obs.cTr_nonneg hZ hq hK
  have hl := lam0_pos hZ hq hK
  have hcA := Obs.cA_pos hZ hq hK
  set E2 := Med.Ebar μ Q ^ 2 / μ with hE2
  have hE2p : 0 < E2 := div_pos (pow_pos (Obs.Ebar_pos hZ) 2) hμ
  set s0 := a ^ (m - 1) with hs0
  have hs3 : a ^ 3 ≤ s0 := pow_le_pow_right₀ ha1 (by omega)
  have hs0p : 0 < s0 := by positivity
  set l0 := lam0 μ Q K m
  set P0 := Phi0 μ Q K m a with hP0
  have hP0e : P0 = 4 * (Obs.cTr μ Q K m + 1) / s0 := rfl
  have hP0p : 0 < P0 := by rw [hP0e]; positivity
  set H := Hc μ Q K m a with hH_def
  have hHp : 0 < H := by simp only [H, Hc]; positivity
  set H' := (2 * Q + 2 * (1 + Q) * l0) * P0 * Real.exp l0 with hH'_def
  have hH'p : 0 ≤ H' := by positivity
  have hHn : H = Hn μ Q K m / s0 := by simp only [H, Hc, Hn, P0, Phi0]; ring
  have hHn' : H' = Hn' μ Q K m / s0 := by simp only [H', Hn', P0, Phi0, l0]; ring
  have hCg : Obs.Ce μ Q H H' = Cg μ Q K m / s0 := by
    rw [hHn, hHn', Obs.Ce_div hμ hs0p]; rfl
  have hCgp : 0 < Cg μ Q K m := Ce_pos hZ
    (by unfold Hn; exact mul_pos (mul_pos (by linarith) (by linarith)) (Real.exp_pos _))
    (by unfold Hn'; exact mul_nonneg (mul_nonneg (by nlinarith) (by linarith)) (Real.exp_pos _).le)
  set η := 2 * Obs.Ce μ Q H H' with hη_def
  have hηG : η = 2 * Cg μ Q K m / s0 := by rw [hη_def, hCg]; ring
  have ha8 : 8 * E2 * Cg μ Q K m ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans ha6
  have ha32 : 32 / π * E2 * Cg μ Q K m ^ 2 ≤ a := ((le_max_right _ _).trans (le_max_right _ _)).trans ha6
  have hsm : E2 * a * (2 * Obs.Ce μ Q H H') ≤ 1 / 4 := by
    rw [← hη_def, hηG]
    have key : 8 * E2 * Cg μ Q K m * a ≤ s0 := by
      calc 8 * E2 * Cg μ Q K m * a ≤ a * a := by gcongr
        _ = a ^ 2 := by ring
        _ ≤ a ^ 3 := pow_le_pow_right₀ ha1 (by norm_num)
        _ ≤ s0 := hs3
    rw [show E2 * a * (2 * Cg μ Q K m / s0) = (8 * E2 * Cg μ Q K m * a) / s0 / 4 by ring,
      div_le_iff₀ (by norm_num : (0:ℝ) < 4), div_le_iff₀ hs0p]
    linarith
  have hη0 : 0 ≤ η := by rw [hη_def]; linarith [Ce_pos (Q := Q) hZ hHp hH'p]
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
  have hφe : ∀ t ∈ Icc (0:ℝ) 1, phiL μ Q K m a t ≤ P0 * Real.exp l0 := fun t ht => by
    rw [hφx t ht]
    have : Real.exp (l0 * t) ≤ Real.exp l0 := Real.exp_le_exp.2 (by nlinarith [ht.1, ht.2])
    gcongr
  have hHb : ∀ t ∈ Icc (0:ℝ) 1, |RObs.hh T M t| ≤ H := by
    intro t ht
    refine (hhh t ht).trans ?_
    simp only [H, Hc]
    calc 2 * (1 + Q) * |ℓ t| ≤ 2 * (1 + Q) * (P0 * Real.exp l0) := by
          gcongr; exact (hφ t).trans (hφe t ht)
      _ = 2 * (1 + Q) * P0 * Real.exp l0 := by ring
  -- the derivative of `h`
  set hh' : ℝ → ℝ := fun t => M.q1 t * (Real.exp (ℓ t) - 1) + (1 + M.q t) * Real.exp (ℓ t) * ℓ' t
    with hh'_def
  have hhd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (RObs.hh T M) (hh' t) t := by
    intro t ht
    have h1 := (((M.hd t).const_add 1).mul (hℓd t ht).exp).sub_const 1 |>.sub (M.hd t)
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv (by simp only [hh']; ring)
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    show T.q s - M.q s = _
    rw [hTq, qL, cl_of_mem hs]
    rfl
  have hh'c : ContinuousOn hh' (Icc 0 1) :=
    ((M.hc1.mul (Real.continuous_exp.comp hℓ |>.sub continuous_const)).add
      (((continuous_const.add M.qc).mul (Real.continuous_exp.comp hℓ)).mul hℓ'c)).continuousOn
  have hh0 : RObs.hh T M 0 = 0 := by
    show T.q 0 - M.q 0 = 0
    rw [hTq, qL, cl_of_mem ⟨le_rfl, zero_le_one⟩, hℓ0, Real.exp_zero]; ring
  have hHb' : ∀ t ∈ Icc (0:ℝ) 1, |hh' t| ≤ H' := by
    intro t ht
    have e2 : Real.exp (ℓ t) ≤ 2 := by
      have := Real.exp_le_exp.2 (le_of_abs_le (hb t))
      have := Real.exp_one_lt_d9
      have e : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    have e1 := Real.abs_exp_sub_one_le (x := ℓ t) (by linarith [hb t])
    have hq1 := hZ.b1 t ht
    have hφt := (hφ t).trans (hφe t ht)
    have hℓ't := (hℓ'b t ht).trans (mul_le_mul_of_nonneg_left (hφe t ht) hl.le)
    have h1 : |M.q1 t * (Real.exp (ℓ t) - 1)| ≤ Q * (2 * (P0 * Real.exp l0)) := by
      rw [abs_mul]
      exact mul_le_mul hq1 (e1.trans (by linarith)) (abs_nonneg _) hQ
    have h2 : |(1 + M.q t) * Real.exp (ℓ t) * ℓ' t| ≤ (1 + Q) * 2 * (l0 * (P0 * Real.exp l0)) := by
      rw [abs_mul, abs_mul, abs_of_pos (onepq_pos' hZ t), abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (mul_le_mul (onepq_le hZ t) e2 (Real.exp_pos _).le (by linarith)) hℓ't
        (abs_nonneg _) (by positivity)
    refine (abs_add_le _ _).trans ?_
    simp only [H']
    nlinarith
  -- the sharp bounds for `e±`
  have Hbox : ∀ t ∈ Icc (0:ℝ) 1, ∀ k ∈ Icc (-a) a,
      ‖RObs.epE T (M := M) k t‖ ≤ η ∧ ‖RObs.emE T (M := M) k t‖ ≤ η := by
    intro t ht k hk
    have hk' : |k| ≤ a := abs_le.2 hk
    have hCe := Ce_pos (Q := Q) hZ hHp hH'p
    exact ⟨RObs.ep_sharp T hZ hhd hh'c hh0 hHb hHb' hCe hsm hk' (hTd k) t ht,
      RObs.em_sharp T hZ hhd hh'c hh0 hHb hHb' hCe hsm hk' t ht⟩
  -- the derivative of `Ψ`
  set g : ℝ → ℝ := gF M a ℓ with hg
  have hFc : Continuous fun s => Fl M ℓ a s := by
    have h : Continuous fun s => ∫ k in (-a)..a, (T.p s k - T.pm s k) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (T.cp.sub T.cpm) _ _
    refine h.congr fun s => ?_
    simp only [Fl, hTp, hTpm]
  have hPsi : ∀ x ∈ Icc (0:ℝ) 1, Psi M a ℓ x = ∫ s in (0:ℝ)..x, g s := by
    intro x hx
    simp only [Psi, log_int hZ hq hK hx.1, hg, gF]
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
      have key : 32 / π * E2 * Cg μ Q K m ^ 2 * a ^ 2 ≤ s0 := by
        calc 32 / π * E2 * Cg μ Q K m ^ 2 * a ^ 2 ≤ a * a ^ 2 := by gcongr
          _ = a ^ 3 := by ring
          _ ≤ s0 := hs3
      rw [show 2 / π * (4 * a ^ 2 * E2 * (2 * Cg μ Q K m / s0) ^ 2) =
        (32 / π * E2 * Cg μ Q K m ^ 2 * a ^ 2) / s0 / s0 by field_simp; ring]
      calc (32 / π * E2 * Cg μ Q K m ^ 2 * a ^ 2) / s0 / s0 ≤ s0 / s0 / s0 := by gcongr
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
    have hS := RObs.sum_bound T hZ hq hK hm ha1 (fun k _ => hTd k) le_rfl hη0 Hbox hs
    have hR := trace_trunc hZ hq hK (by omega : 2 ≤ m) hs ha1
    have e : g s = (2 / π * S).re + (2 / π * R - ((M.q1 s / (1 + M.q s) : ℝ) : ℂ)).re := by
      have hre : ∀ z : ℂ, (2 / (π : ℂ) * z).re = 2 / π * z.re := fun z => by
        rw [show (2 / (π : ℂ)) = ((2 / π : ℝ) : ℂ) by push_cast; ring, re_ofReal_mul]
      simp only [hg, gF, hsplit, sub_re, ofReal_re, add_re]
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
    linarith
  -- the exponential bound
  have hA0 : 0 ≤ Obs.cA μ Q K m * P0 / l0 + P0 / 4 := by positivity
  have hl1 : 1 ≤ l0 := by simp only [l0, lam0]; linarith
  have hcl : Obs.cA μ Q K m / l0 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; simp only [l0, lam0]; linarith
  have hAl : Obs.cA μ Q K m * P0 / l0 + P0 / 4 ≤ P0 * l0 := by
    have h1 : Obs.cA μ Q K m * P0 / l0 ≤ 1 / 2 * P0 := by
      rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right hcl hP0p.le
    have h2 : P0 ≤ P0 * l0 := le_mul_of_one_le_right hP0p.le hl1
    linarith
  have hgexp : ∀ s ∈ Icc (0:ℝ) 1, |g s| ≤ (Obs.cA μ Q K m * P0 / l0 + P0 / 4) * Real.exp (l0 * s) := by
    intro s hs1
    have hin : |(∫ t in (0:ℝ)..s, |ℓ t|)| ≤ P0 * Real.exp (l0 * s) / l0 :=
      int_le_exp hl hP0p.le hs1.1 fun t ht => by
        rw [abs_abs]
        have := hφ t; rwa [hφx t ⟨ht.1, ht.2.trans hs1.2⟩] at this
    have he1 : 1 ≤ Real.exp (l0 * s) := Real.one_le_exp (by nlinarith [hs1.1])
    calc |g s| ≤ Obs.cA μ Q K m * (∫ t in (0:ℝ)..s, |ℓ t|) + Bq := hgb s hs1
      _ ≤ Obs.cA μ Q K m * (P0 * Real.exp (l0 * s) / l0) + P0 / 4 := by
          gcongr; exact (le_abs_self _).trans hin
      _ ≤ (Obs.cA μ Q K m * P0 / l0 + P0 / 4) * Real.exp (l0 * s) := by
          rw [add_mul]
          have : P0 / 4 ≤ P0 / 4 * Real.exp (l0 * s) := le_mul_of_one_le_right (by positivity) he1
          have e : Obs.cA μ Q K m * (P0 * Real.exp (l0 * s) / l0) =
            Obs.cA μ Q K m * P0 / l0 * Real.exp (l0 * s) := by ring
          linarith
  intro x hx
  constructor
  · rw [hPsi x hx, hφx x hx]
    refine (int_le_exp (g := g) hl hA0 hx.1 fun s hs => hgexp s ⟨hs.1, hs.2.trans hx.2⟩).trans ?_
    rw [div_le_iff₀ hl]
    have hE := Real.exp_pos (l0 * x)
    nlinarith
  · rw [hφx x hx]
    refine (hgexp x hx).trans ?_
    have hE := Real.exp_pos (l0 * x)
    nlinarith

end Ex

end PaperVerify.Chen
