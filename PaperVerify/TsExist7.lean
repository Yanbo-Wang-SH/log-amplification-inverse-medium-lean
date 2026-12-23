import PaperVerify.TsExist6

/-!
# Existence of the truncated solution, step 7: the Lipschitz estimate for `Ψ`
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory
open PaperVerify.RLM PaperVerify.Bao
open scoped ComplexConjugate Real

namespace PaperVerify.Chen

namespace Ex

variable {M : Med} {μ Q : ℝ} (hZ : M.InZ μ Q)
  {K : ℝ} {m : ℕ} (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
include hZ hq hK

/-- the impedances driven by an admissible `ℓ` are bounded by `Ē + 1` -/
theorem p_bounds (hm : 4 ≤ m) {a : ℝ} (ha : a5 μ Q K m ≤ a) {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ)
    (hφ : ∀ x, |ℓ x| ≤ phiL μ Q K m a x) :
    ∀ t ∈ Icc (0:ℝ) 1, ∀ k ∈ Icc (-a) a,
      ‖pE (qL M ℓ) (dM M) t k‖ ≤ Med.Ebar μ Q + 1 ∧ ‖pmE (qL M ℓ) t k‖ ≤ Med.Ebar μ Q + 1 := by
  -- constants
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha
  have hap : 0 < a := by linarith
  have haG : 4 * (Med.Ebar μ Q ^ 2 / μ) * Gc μ Q K m ≤ a :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans ha
  have haG2 : 8 / π * (Med.Ebar μ Q ^ 2 / μ) * Gc μ Q K m ^ 2 ≤ a :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans ha
  have hb : ∀ x, |ℓ x| ≤ 1 / 2 := fun x => (hφ x).trans (phiL_le_half hZ hq hK hm ha x)
  have hQ := hZ.hQ
  have hμ := hZ.hμ
  have hT := Obs.cTr_nonneg hZ hq hK
  have hl := lam0_pos hZ hq hK
  have hcA := Obs.cA_pos hZ hq hK
  set E2 := Med.Ebar μ Q ^ 2 / μ with hE2
  have hE2p : 0 < E2 := div_pos (pow_pos (Obs.Ebar_pos hZ) 2) hμ
  set s0 := a ^ (m - 1) with hs0
  have hs5 : a ^ 3 ≤ s0 := pow_le_pow_right₀ ha1 (by omega)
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
  have hη1 : η ≤ 1 := by
    have hμ1 : μ ≤ 1 := by have := hZ.lb 0; rw [M.h0 0 (by simp)] at this; linarith
    have hE2 : 1 ≤ E2 := by
      have hE : 2 ≤ Med.Ebar μ Q := by
        unfold Med.Ebar; have := Real.one_le_exp (div_nonneg hQ hμ.le); linarith
      rw [hE2, le_div_iff₀ hμ]; nlinarith
    have : E2 * a * η ≤ 1 / 4 := hsmall
    have h1 : 1 * 1 * η ≤ E2 * a * η := by gcongr
    linarith
  intro t ht k hk
  have hk' : |k| ≤ a := abs_le.2 hk
  have h1 := RObs.ep_crude T hZ hHp hHb hsmall hap hk' (hTd k) t ht
  have h2 := RObs.em_crude T hZ hHp hHb hsmall hap hk' t ht
  have b1 := (pz_bound_real hZ k ht).1
  have b2 := (pm_bound_real hZ k ht).1
  simp only [RObs.ep, RObs.em, hTp, hTpm] at h1 h2
  constructor
  · calc ‖pE (qL M ℓ) (dM M) t k‖ = ‖(pE (qL M ℓ) (dM M) t k - pz M.q k t) + pz M.q k t‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ ≤ Med.Ebar μ Q + 1 := by linarith
  · calc ‖pmE (qL M ℓ) t k‖ = ‖(pmE (qL M ℓ) t k - pm M k t) + pm M k t‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ ≤ Med.Ebar μ Q + 1 := by linarith

/-- the Lipschitz constant -/
noncomputable def Lc (μ Q : ℝ) (a : ℝ) : ℝ :=
  2 / π * (2 * a * (2 * (Real.exp (a * (2 * (Med.Ebar μ Q + 1))) * a)) * (4 * (1 + Q)))

lemma qL_lip {ℓ1 ℓ2 : ℝ → ℝ} (h1 : ∀ x, |ℓ1 x| ≤ 1 / 2) (h2 : ∀ x, |ℓ2 x| ≤ 1 / 2) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) : |qL M ℓ1 t - qL M ℓ2 t| ≤ 4 * (1 + Q) * |ℓ1 t - ℓ2 t| := by
  simp only [qL, cl_of_mem ht]
  rw [show (1 + M.q t) * Real.exp (ℓ1 t) - 1 - ((1 + M.q t) * Real.exp (ℓ2 t) - 1) =
    (1 + M.q t) * Real.exp (ℓ2 t) * (Real.exp (ℓ1 t - ℓ2 t) - 1) by
      rw [Real.exp_sub]; field_simp; ring]
  rw [abs_mul, abs_mul, abs_of_pos (onepq_pos' hZ t), abs_of_pos (Real.exp_pos _)]
  have hd : |ℓ1 t - ℓ2 t| ≤ 1 := by
    have := abs_sub (ℓ1 t) (ℓ2 t); linarith [h1 t, h2 t]
  have e1 := Real.abs_exp_sub_one_le hd
  have e2 : Real.exp (ℓ2 t) ≤ 2 := by
    have := Real.exp_le_exp.2 (le_of_abs_le (h2 t))
    have := Real.exp_one_lt_d9
    have e : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  have hq1 := onepq_le hZ t
  have hq0 := onepq_pos' hZ t
  have hA : (1 + M.q t) * Real.exp (ℓ2 t) ≤ (1 + Q) * 2 :=
    mul_le_mul hq1 e2 (Real.exp_pos _).le (by linarith)
  calc (1 + M.q t) * Real.exp (ℓ2 t) * |Real.exp (ℓ1 t - ℓ2 t) - 1|
      ≤ (1 + Q) * 2 * (2 * |ℓ1 t - ℓ2 t|) :=
        mul_le_mul hA e1 (abs_nonneg _) (by linarith)
    _ = 4 * (1 + Q) * |ℓ1 t - ℓ2 t| := by ring

theorem psi_lip (hm : 4 ≤ m) {a : ℝ} (ha : a5 μ Q K m ≤ a) {ℓ1 ℓ2 : ℝ → ℝ}
    (h1c : Continuous ℓ1) (h1φ : ∀ x, |ℓ1 x| ≤ phiL μ Q K m a x)
    (h2c : Continuous ℓ2) (h2φ : ∀ x, |ℓ2 x| ≤ phiL μ Q K m a x) :
    ∀ x ∈ Icc (0:ℝ) 1, |Psi M a ℓ1 x - Psi M a ℓ2 x| ≤ Lc μ Q a * ∫ t in (0:ℝ)..x, |ℓ1 t - ℓ2 t| := by
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha
  have hap : 0 < a := by linarith
  have hb1 : ∀ x, |ℓ1 x| ≤ 1 / 2 := fun x => (h1φ x).trans (phiL_le_half hZ hq hK hm ha x)
  have hb2 : ∀ x, |ℓ2 x| ≤ 1 / 2 := fun x => (h2φ x).trans (phiL_le_half hZ hq hK hm ha x)
  have hQ := hZ.hQ
  obtain ⟨T1, hT1⟩ : ∃ T : RS a, T = rsL hZ h1c hb1 a := ⟨_, rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ T : RS a, T = rsL hZ h2c hb2 a := ⟨_, rfl⟩
  have hp1 : ∀ x k, T1.p x k = pE (qL M ℓ1) (dM M) x k := fun _ _ => by subst hT1; rfl
  have hp2 : ∀ x k, T2.p x k = pE (qL M ℓ2) (dM M) x k := fun _ _ => by subst hT2; rfl
  have hm1 : ∀ x k, T1.pm x k = pmE (qL M ℓ1) x k := fun _ _ => by subst hT1; rfl
  have hm2 : ∀ x k, T2.pm x k = pmE (qL M ℓ2) x k := fun _ _ => by subst hT2; rfl
  have hq1 : ∀ x, T1.q x = qL M ℓ1 x := fun _ => by subst hT1; rfl
  have hq2 : ∀ x, T2.q x = qL M ℓ2 x := fun _ => by subst hT2; rfl
  have hd : ∀ k, T1.d k = T2.d k := fun _ => by subst hT1 hT2; rfl
  have B1 := p_bounds hZ hq hK hm ha h1c h1φ
  have B2 := p_bounds hZ hq hK hm ha h2c h2φ
  set B := Med.Ebar μ Q + 1
  set C := Real.exp (a * (2 * B)) * a
  have hC : 0 ≤ C := by positivity
  set D := ∫ t in (0:ℝ)..(1:ℝ), (0:ℝ)
  -- `F₁ - F₂`
  have hFc : ∀ (T : RS a), Continuous fun s => ∫ k in (-a)..a, (T.p s k - T.pm s k) := fun T =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (T.cp.sub T.cpm) _ _
  have hFl1 : ∀ s, Fl M ℓ1 a s = ∫ k in (-a)..a, (T1.p s k - T1.pm s k) := fun s => by
    simp only [Fl, hp1, hm1]
  have hFl2 : ∀ s, Fl M ℓ2 a s = ∫ k in (-a)..a, (T2.p s k - T2.pm s k) := fun s => by
    simp only [Fl, hp2, hm2]
  have hqd : ∀ s ∈ Icc (0:ℝ) 1, (∫ t in (0:ℝ)..s, |T1.q t - T2.q t|) ≤
      4 * (1 + Q) * ∫ t in (0:ℝ)..s, |ℓ1 t - ℓ2 t| := by
    intro s hs
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hs.1 ((T1.cq.sub T2.cq).abs.intervalIntegrable _ _)
      ((continuous_const.mul (h1c.sub h2c).abs).intervalIntegrable _ _) fun t ht => ?_
    rw [hq1, hq2]; exact qL_lip hZ hq hK hb1 hb2 ⟨ht.1, ht.2.trans hs.2⟩
  have hFdiff : ∀ s ∈ Icc (0:ℝ) 1, ‖Fl M ℓ1 a s - Fl M ℓ2 a s‖ ≤
      2 * a * (2 * C * (4 * (1 + Q) * ∫ t in (0:ℝ)..s, |ℓ1 t - ℓ2 t|)) := by
    intro s hs
    have c1 : Continuous fun k => T1.p s k - T1.pm s k :=
      (T1.cp.comp (continuous_const.prodMk continuous_id)).sub (T1.cpm.comp (continuous_const.prodMk continuous_id))
    have c2 : Continuous fun k => T2.p s k - T2.pm s k :=
      (T2.cp.comp (continuous_const.prodMk continuous_id)).sub (T2.cpm.comp (continuous_const.prodMk continuous_id))
    rw [hFl1, hFl2, ← intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
    set Iq := ∫ t in (0:ℝ)..s, |ℓ1 t - ℓ2 t|
    have hIq : 0 ≤ Iq := intervalIntegral.integral_nonneg hs.1 fun t _ => abs_nonneg _
    have hpt : ∀ k ∈ Set.uIoc (-a) a, ‖(T1.p s k - T1.pm s k) - (T2.p s k - T2.pm s k)‖ ≤
        2 * C * (4 * (1 + Q) * Iq) := by
      intro k hk
      have hk' : |k| ≤ a := by
        rw [uIoc_of_le (by linarith)] at hk; exact abs_le.2 ⟨hk.1.le, hk.2⟩
      have l1 := RObs.p_lip T1 T2 hd (B := B) (fun t ht k hk => by rw [hp1]; exact (B1 t ht k hk).1)
        (fun t ht k hk => by rw [hp2]; exact (B2 t ht k hk).1) hk' hs
      have l2 := RObs.pm_lip T1 T2 (B := B) (fun t ht k hk => by rw [hm1]; exact (B1 t ht k hk).2)
        (fun t ht k hk => by rw [hm2]; exact (B2 t ht k hk).2) hk' hs
      have hq := hqd s hs
      have e : (T1.p s k - T1.pm s k) - (T2.p s k - T2.pm s k) =
          (T1.p s k - T2.p s k) - (T1.pm s k - T2.pm s k) := by ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      have : Real.exp (a * (2 * B)) * (a * ∫ t in (0:ℝ)..s, |T1.q t - T2.q t|) ≤ C * (4 * (1 + Q) * Iq) := by
        simp only [C]; rw [mul_assoc]; gcongr
      linarith
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans (le_of_eq ?_)
    rw [show a - -a = 2 * a by ring, abs_of_pos (by linarith : (0:ℝ) < 2 * a)]; ring
  -- `Ψ₁ - Ψ₂`
  intro x hx
  have e : Psi M a ℓ1 x - Psi M a ℓ2 x =
      2 / π * ∫ s in (0:ℝ)..x, ((Fl M ℓ1 a s).re - (Fl M ℓ2 a s).re) := by
    have i1 : IntervalIntegrable (fun s => (Fl M ℓ1 a s).re) volume 0 x :=
      ((Complex.continuous_re.comp (hFc T1)).congr fun s => by simp [hFl1]).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun s => (Fl M ℓ2 a s).re) volume 0 x :=
      ((Complex.continuous_re.comp (hFc T2)).congr fun s => by simp [hFl2]).intervalIntegrable _ _
    simp only [Psi]
    rw [intervalIntegral.integral_sub i1 i2]; ring
  rw [e]
  set J := ∫ t in (0:ℝ)..x, |ℓ1 t - ℓ2 t|
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg hx.1 fun t _ => abs_nonneg _
  have hpt : ∀ s ∈ Set.uIoc (0:ℝ) x, ‖(Fl M ℓ1 a s).re - (Fl M ℓ2 a s).re‖ ≤
      2 * a * (2 * C * (4 * (1 + Q) * J)) := by
    intro s hs
    rw [uIoc_of_le hx.1] at hs
    have hs1 : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le, hs.2.trans hx.2⟩
    rw [Real.norm_eq_abs, ← sub_re]
    refine (abs_re_le_norm _).trans ((hFdiff s hs1).trans ?_)
    have hmono : (∫ t in (0:ℝ)..s, |ℓ1 t - ℓ2 t|) ≤ J := by
      have := intervalIntegral.integral_interval_sub_left (a := 0) (b := x) (c := s)
        (f := fun t => |ℓ1 t - ℓ2 t|)
        ((h1c.sub h2c).abs.intervalIntegrable (μ := volume) _ _)
        ((h1c.sub h2c).abs.intervalIntegrable _ _)
      have h0 : 0 ≤ ∫ t in s..x, |ℓ1 t - ℓ2 t| := intervalIntegral.integral_nonneg hs.2 fun t _ => abs_nonneg _
      linarith
    gcongr
  have := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [sub_zero, abs_of_nonneg hx.1] at this
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 / π)]
  have h3 : ‖∫ s in (0:ℝ)..x, ((Fl M ℓ1 a s).re - (Fl M ℓ2 a s).re)‖ ≤ 2 * a * (2 * C * (4 * (1 + Q) * J)) :=
    this.trans (mul_le_of_le_one_right (by positivity) hx.2)
  rw [Real.norm_eq_abs] at h3
  simp only [Lc, C] at h3 ⊢
  have := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ 2 / π)
  exact this.trans (le_of_eq (by ring))

end Ex

end PaperVerify.Chen
