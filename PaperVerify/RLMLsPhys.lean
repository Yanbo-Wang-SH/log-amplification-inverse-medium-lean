import PaperVerify.RLMLiouville
import PaperVerify.RLMLsCore

/-! # paper2, thm:ls in the original variables — the change of variables

With `g(s) = h(X s)/ν(X s)²`: `DF(q)h(k) = -ik/ψ(0)² ∫₀^{T₁} g ψ²` (lem:fourier, first
identity, in the physical variables) and `‖h‖²_{L²(0,1)} = ∫₀^{T₁} ν(X s)³ g(s)² ds`. -/

open MeasureTheory Set Filter Topology intervalIntegral Complex
open scoped Real


namespace PaperVerify.TransOp

variable {V : ℝ → ℝ} {T A : ℝ}

/-- `k ↦ m̃(τ,k)` is continuous -/
lemma continuous_mt_k (hA0 : 0 ≤ A) (hV : Measurable V) (hA : ∀ t, |V t| ≤ A) {τ : ℝ} (hτ : τ ≤ T) :
    Continuous fun k : ℝ => mt V T k τ := by
  unfold mt
  refine continuous_const.add ?_
  have hBm : Measurable fun y => Bfun V T τ y :=
    (measurable_Bfun (T := T) hA0 hV hA).comp (measurable_const.prodMk measurable_id)
  refine MeasureTheory.continuous_of_dominated (bound := fun _ => A * (T - τ) * Real.exp (A * (T - τ) ^ 2))
    (fun k => ((Complex.measurable_ofReal.comp hBm).mul (by fun_prop)).aestronglyMeasurable)
    (fun k => (ae_restrict_mem measurableSet_Ioc).mono fun y hy => ?_) (integrable_const _)
    (Eventually.of_forall fun y => by fun_prop)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := abs_Bfun_le (T := T) hA0 hV hA (τ := τ) (w := y) hy.1.le le_rfl (by linarith)
  have h2 : ‖Complex.exp (2 * Complex.I * k * y)‖ = 1 := by
    rw [Complex.norm_exp]; simp
  rw [h2, mul_one]; exact h1

end PaperVerify.TransOp

namespace PaperVerify.RLM

namespace Med

variable (M : Med)

/-- `g = h(X)/ν(X)²` -/
noncomputable def gfun (h : ℝ → ℝ) (s : ℝ) : ℝ := h (M.X s) / nu M.q (M.X s) ^ 2

lemma w_zero : M.w 0 = 1 := M.w_eq_one (by simp)

lemma Psi_zero (k : ℝ) : M.psi k 0 = cexp (-(I * k * (1 - M.T1))) * jost M.q k 0 := by
  simp [psi, Psi, M.X_zero, M.w_zero]

/-- `𝓔(x) = ψ(τ x)²/(ν(x) ψ(0)²)` -/
lemma Ef_eq {k : ℝ} (hk : k ≠ 0) (x : ℝ) :
    Ef M.q k x = M.psi k (M.tau x) ^ 2 / ((nu M.q x : ℂ) * M.psi k 0 ^ 2) := by
  have h0 := jost_ne_zero M.hμ0 M.hd M.hc1 M.h0 M.hμ hk 0
  have hw := M.w_pos x
  have hwc : (M.w x : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have hc : cexp (-(I * k * (1 - M.T1))) ≠ 0 := Complex.exp_ne_zero _
  rw [← M.Psi_eq_psi_tau, M.Psi_zero, Ef, Psi, M.nu_eq_w2]
  push_cast
  field_simp

lemma gfun_continuous {h : ℝ → ℝ} (hh : Continuous h) : Continuous (M.gfun h) :=
  (hh.comp M.X_continuous).div ((M.nu_cont.comp M.X_continuous).pow 2) fun s => by
    have := M.nu_pos (M.X s); positivity

lemma gfun_zero {h : ℝ → ℝ} (hh0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → h t = 0) {s : ℝ} (hs : s ∉ Ioo 0 M.T1) :
    M.gfun h s = 0 := by
  have : M.X s ∉ Ioo (0:ℝ) 1 := by
    intro hx
    apply hs
    have h1 := M.tau_strictMono hx.1
    have h2 := M.tau_strictMono hx.2
    rw [M.tau_X, M.tau_zero] at h1
    rw [M.tau_X] at h2
    exact ⟨h1, h2⟩
  simp [gfun, hh0 _ this]

/-- change of variables `x = X(s)` -/
lemma integral_tau {G : ℝ → ℂ} (hG : Continuous G) :
    ∫ x in (0:ℝ)..1, G (M.tau x) * (nu M.q x : ℂ) = ∫ s in (0:ℝ)..M.T1, G s := by
  have hc1 : Continuous fun x => G (M.tau x) * (nu M.q x : ℂ) :=
    (hG.comp M.tau_continuous).mul (Complex.continuous_ofReal.comp M.nu_cont)
  have hi1 : IntervalIntegrable (fun x => G (M.tau x) * (nu M.q x : ℂ)) volume 0 1 :=
    hc1.intervalIntegrable _ _
  have hi2 : IntervalIntegrable G volume 0 M.T1 := hG.intervalIntegrable _ _
  have hre := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1) (f := M.tau)
    (f' := fun x => nu M.q x) (g := fun s => (G s).re) (fun x _ => M.hasDerivAt_tau x)
    M.nu_cont.continuousOn (Complex.continuous_re.comp hG)
  have him := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1) (f := M.tau)
    (f' := fun x => nu M.q x) (g := fun s => (G s).im) (fun x _ => M.hasDerivAt_tau x)
    M.nu_cont.continuousOn (Complex.continuous_im.comp hG)
  rw [M.tau_zero, show M.tau 1 = M.T1 from rfl] at hre him
  apply Complex.ext
  · have e1 := (Complex.reCLM.intervalIntegral_comp_comm hi1)
    have e2 := (Complex.reCLM.intervalIntegral_comp_comm hi2)
    simp only [Complex.reCLM_apply] at e1 e2
    rw [← e1, ← e2, ← hre]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp [Complex.re_mul_ofReal]
  · have e1 := (Complex.imCLM.intervalIntegral_comp_comm hi1)
    have e2 := (Complex.imCLM.intervalIntegral_comp_comm hi2)
    simp only [Complex.imCLM_apply] at e1 e2
    rw [← e1, ← e2, ← him]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp [Complex.im_mul_ofReal]

/-- **DF in the travel-time variable** -/
theorem DF_repr {h : ℝ → ℝ} (hh : Continuous h) {k : ℝ} (hk : k ≠ 0) :
    DF M.q h k = -(I * k) / M.psi k 0 ^ 2 *
      ∫ s in (0:ℝ)..M.T1, (M.gfun h s : ℂ) * M.psi k s ^ 2 := by
  have h0 : M.psi k 0 ≠ 0 := by
    rw [M.Psi_zero]; exact mul_ne_zero (Complex.exp_ne_zero _)
      (jost_ne_zero M.hμ0 M.hd M.hc1 M.h0 M.hμ hk 0)
  have hG : Continuous fun s => (M.gfun h s : ℂ) * M.psi k s ^ 2 :=
    (Complex.continuous_ofReal.comp (M.gfun_continuous hh)).mul ((M.continuous_psi k).pow 2)
  rw [← M.integral_tau hG, DF]
  have e : ∫ t in (0:ℝ)..1, (h t : ℂ) * Ef M.q k t = (M.psi k 0 ^ 2)⁻¹ *
      ∫ x in (0:ℝ)..1, (M.gfun h (M.tau x) : ℂ) * M.psi k (M.tau x) ^ 2 * (nu M.q x : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [gfun, M.X_tau, M.Ef_eq hk]
    have hn := M.nu_pos x
    have hnc : (nu M.q x : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast
    field_simp
  rw [e]
  field_simp

/-- `‖h‖²_{L²(0,1)} = ∫₀^{T₁} ν(X)³ g²` -/
theorem norm_sq_h {h : ℝ → ℝ} (hh : Continuous h) :
    ∫ x in (0:ℝ)..1, h x ^ 2 = ∫ s in (0:ℝ)..M.T1, nu M.q (M.X s) ^ 3 * M.gfun h s ^ 2 := by
  have hc : Continuous fun s => ((nu M.q (M.X s) ^ 3 * M.gfun h s ^ 2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (((M.nu_cont.comp M.X_continuous).pow 3).mul
      ((M.gfun_continuous hh).pow 2))
  have h1 := M.integral_tau hc
  have e1 : ∫ x in (0:ℝ)..1, ((nu M.q (M.X (M.tau x)) ^ 3 * M.gfun h (M.tau x) ^ 2 : ℝ) : ℂ) *
      (nu M.q x : ℂ) = ∫ x in (0:ℝ)..1, ((h x ^ 2 : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [gfun, M.X_tau]
    have hn := M.nu_pos x
    push_cast
    field_simp
  rw [e1, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal] at h1
  exact_mod_cast h1

end Med

namespace Med

variable (M : Med)

/-- the kernel `L` of eq:sq, cut off outside `τ ∈ [0,T₁]` -/
noncomputable def Ltr (τ θ : ℝ) : ℝ :=
  (Icc 0 M.T1).indicator (fun τ => PaperVerify.TransOp.Lsq M.Vg M.T1 τ θ) τ

lemma Ltr_measurable : Measurable (Function.uncurry M.Ltr) := by
  obtain ⟨A, hA0, hA⟩ := M.Vg_bound
  have h := PaperVerify.TransOp.measurable_Lsq (T := M.T1) hA0 M.Vg_measurable hA
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Icc 0 M.T1} := measurableSet_Icc.preimage measurable_fst
  have e : Function.uncurry M.Ltr = fun p : ℝ × ℝ =>
      if p.1 ∈ Icc 0 M.T1 then Function.uncurry (PaperVerify.TransOp.Lsq M.Vg M.T1) p else 0 := by
    funext p
    simp only [Function.uncurry, Ltr, Set.indicator]
  rw [e]; exact Measurable.ite hs h measurable_const

lemma Ltr_bound : ∃ Λ, 0 < Λ ∧ ∀ τ θ, |M.Ltr τ θ| ≤ Λ := by
  obtain ⟨A, hA0, hA⟩ := M.Vg_bound
  refine ⟨4 * (A * M.T1 * Real.exp (A * M.T1 ^ 2) / 2) +
    4 * M.T1 * (A * M.T1 * Real.exp (A * M.T1 ^ 2) / 2) ^ 2 + 1,
    by have := M.T1_pos; positivity, fun τ θ => ?_⟩
  by_cases hτ : τ ∈ Icc 0 M.T1
  · rw [Ltr, indicator_of_mem hτ]
    have := PaperVerify.TransOp.abs_L_le (T := M.T1) hA0 M.Vg_measurable hA hτ.1 hτ.2 θ
    unfold PaperVerify.TransOp.Lsq; linarith
  · rw [Ltr, indicator_of_notMem hτ, abs_zero]; have := M.T1_pos; positivity

lemma psi2_sq {k : ℝ} (hk : k ≠ 0) {τ : ℝ} (hτ : τ ∈ Ioc 0 M.T1) :
    (cexp (I * k * τ) * PaperVerify.TransOp.mt M.Vg M.T1 k τ) ^ 2 =
      cexp (2 * I * k * τ) + ∫ θ in Ioc τ (2 * M.T1), (M.Ltr τ θ : ℂ) * cexp (2 * I * k * θ) := by
  obtain ⟨A, hA0, hA⟩ := M.Vg_bound
  rw [PaperVerify.TransOp.cor_sq hA0 M.Vg_measurable hA k hτ.1.le hτ.2]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
  simp [Ltr, indicator_of_mem (show τ ∈ Icc 0 M.T1 from ⟨hτ.1.le, hτ.2⟩),
    PaperVerify.TransOp.Lsq]

lemma norm_psi0_sq_le {B : ℝ} (hB : ∫ s in (0:ℝ)..1, 2 * |nu' M.q M.q1 s| / nu M.q s ≤ B)
    {k : ℝ} (hk : k ≠ 0) : ‖M.psi k 0‖ ^ 2 ≤ 2 * Real.exp B / M.μ0 := by
  have hb := (lem_basic M.hμ0 M.hd M.hc1 M.h0 M.hμ hB hk (x := 0) ⟨le_rfl, zero_le_one⟩).2.1
  rw [M.Psi_zero, norm_mul, show -(I * (k:ℂ) * (1 - M.T1)) = ((-(k * (1 - M.T1)) : ℝ) : ℂ) * I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  have := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rwa [Real.sq_sqrt (by have := M.hμ0; positivity)] at this

lemma psi0_ne {k : ℝ} (hk : k ≠ 0) : M.psi k 0 ≠ 0 := by
  rw [M.Psi_zero]
  exact mul_ne_zero (Complex.exp_ne_zero _) (jost_ne_zero M.hμ0 M.hd M.hc1 M.h0 M.hμ hk 0)

/-- `D(k) = ψ(0)² DF(k)/(-ik)` -/
lemma D_eq {h : ℝ → ℝ} (hh : Continuous h) {k : ℝ} (hk : k ≠ 0) :
    ∫ τ in Ioc 0 M.T1, (M.gfun h τ : ℂ) * (cexp (I * k * τ) *
      PaperVerify.TransOp.mt M.Vg M.T1 k τ) ^ 2 = M.psi k 0 ^ 2 * DF M.q h k / (-(I * k)) := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have h0 := M.psi0_ne hk
  rw [M.DF_repr hh hk, intervalIntegral.integral_of_le M.T1_pos.le]
  have e : ∫ τ in Ioc 0 M.T1, (M.gfun h τ : ℂ) * (cexp (I * k * τ) *
      PaperVerify.TransOp.mt M.Vg M.T1 k τ) ^ 2 = ∫ τ in Ioc 0 M.T1, (M.gfun h τ : ℂ) * M.psi k τ ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioc fun τ hτ => by
      rw [M.psi_eq_mt hk ⟨hτ.1.le, hτ.2⟩]
  rw [e]
  field_simp

end Med

namespace Med

variable (M : Med)

/-- `J(k) = ∫₀^{T₁} g (e^{iks} m̃)²` -/
noncomputable def Jk (h : ℝ → ℝ) (k : ℝ) : ℂ :=
  ∫ s in Ioc 0 M.T1, (M.gfun h s : ℂ) * (cexp (I * k * s) * PaperVerify.TransOp.mt M.Vg M.T1 k s) ^ 2

lemma continuous_Jk {h : ℝ → ℝ} (hh : Continuous h) : Continuous (M.Jk h) := by
  obtain ⟨A, hA0, hA⟩ := M.Vg_bound
  obtain ⟨G, hG⟩ := (isCompact_Icc (a := (0:ℝ)) (b := M.T1)).exists_bound_of_continuousOn
    (M.gfun_continuous hh).continuousOn
  set Mt := 1 + (M.T1 - 0) * (A * (M.T1 - 0) * Real.exp (A * (M.T1 - 0) ^ 2))
  unfold Jk
  refine MeasureTheory.continuous_of_dominated (bound := fun _ => G * Mt ^ 2) (fun k => ?_)
    (fun k => (ae_restrict_mem measurableSet_Ioc).mono fun s hs => ?_) (integrable_const _)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => ?_)
  · exact ((Complex.measurable_ofReal.comp (M.gfun_continuous hh).measurable).mul
      (((by fun_prop : Measurable fun s : ℝ => cexp (I * k * s)).mul
        (PaperVerify.TransOp.measurable_mt hA0 M.Vg_measurable hA k)).pow_const 2)).aestronglyMeasurable
  · have h1 := PaperVerify.TransOp.norm_mt_le (T := M.T1) hA0 M.Vg_measurable hA k
      (a := 0) (τ := s) ⟨hs.1.le, hs.2⟩
    have h2 : ‖cexp (I * k * s)‖ = 1 := by
      rw [show I * (k:ℂ) * (s:ℂ) = ((k * s : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_pow, norm_mul, h2, one_mul, Complex.norm_real]
    exact mul_le_mul (hG s ⟨hs.1.le, hs.2⟩) (pow_le_pow_left₀ (norm_nonneg _) h1 2)
      (by positivity) ((norm_nonneg _).trans (hG s ⟨hs.1.le, hs.2⟩))
  · exact continuous_const.mul (((by fun_prop : Continuous fun k : ℝ => cexp (I * k * s)).mul
      (PaperVerify.TransOp.continuous_mt_k hA0 M.Vg_measurable hA hs.2)).pow 2)

lemma psi0_eq_mt {k : ℝ} (hk : k ≠ 0) : M.psi k 0 = PaperVerify.TransOp.mt M.Vg M.T1 k 0 := by
  rw [M.psi_eq_mt hk ⟨le_rfl, M.T1_pos.le⟩]; simp

lemma DF_eq_Jk {h : ℝ → ℝ} (hh : Continuous h) {k : ℝ} (hk : k ≠ 0) :
    DF M.q h k = -(I * k) / PaperVerify.TransOp.mt M.Vg M.T1 k 0 ^ 2 * M.Jk h k := by
  rw [M.DF_repr hh hk, ← M.psi0_eq_mt hk, Jk, intervalIntegral.integral_of_le M.T1_pos.le]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs => by rw [M.psi_eq_mt hk ⟨hs.1.le, hs.2⟩]

lemma continuousOn_DF {h : ℝ → ℝ} (hh : Continuous h) :
    ContinuousOn (fun k => DF M.q h k) (Ioi 0) := by
  obtain ⟨A, hA0, hA⟩ := M.Vg_bound
  have hm := PaperVerify.TransOp.continuous_mt_k hA0 M.Vg_measurable hA (T := M.T1) M.T1_pos.le
  have hc : ContinuousOn (fun k : ℝ => -(I * k) / PaperVerify.TransOp.mt M.Vg M.T1 k 0 ^ 2 * M.Jk h k)
      (Ioi 0) := by
    refine (((by fun_prop : Continuous fun k : ℝ => -(I * k)).continuousOn).div
      (hm.pow 2).continuousOn fun k hk => ?_).mul (M.continuous_Jk hh).continuousOn
    simp only [Pi.pow_apply]
    rw [← M.psi0_eq_mt (ne_of_gt hk)]; exact pow_ne_zero _ (M.psi0_ne (ne_of_gt hk))
  exact hc.congr fun k hk => M.DF_eq_Jk hh (ne_of_gt hk)

/-- **thm:ls** (original variables; the tail bound of lem:tail as hypothesis):
`(1-λ₀)‖h‖² ≤ K (∫_1^{k_n} |DF(q)h|²/k² + C_t² k_n^{-3})`. -/
theorem thm_ls_of_tail :
    ∃ l0 K : ℝ, 0 ≤ l0 ∧ l0 < 1 ∧ 0 ≤ K ∧ ∀ h : ℝ → ℝ, Continuous h →
      (∀ t, t ∉ Ioo (0:ℝ) 1 → h t = 0) → ∀ kn Ct : ℝ, 1 ≤ kn →
      (∀ k, kn ≤ k → ‖DF M.q h k‖ ≤ Ct / k) →
      (1 - l0) * ∫ x in (0:ℝ)..1, h x ^ 2 ≤
        K * ((∫ k in (1:ℝ)..kn, ‖DF M.q h k‖ ^ 2 / k ^ 2) + Ct ^ 2 * kn ^ (-3 : ℝ)) := by
  obtain ⟨Λ, hΛ, hLb⟩ := M.Ltr_bound
  obtain ⟨l0, hl0, hl1, hT⟩ := ls_transformed M.T1_pos hΛ
  set B := ∫ s in (0:ℝ)..1, 2 * |nu' M.q M.q1 s| / nu M.q s
  set ρ := 2 * Real.exp B / M.μ0
  have hρ : 0 ≤ ρ := by have := M.hμ0; positivity
  obtain ⟨N, hN⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    M.nu_cont.continuousOn
  set N' := max N 0
  have hN' : ∀ x ∈ Icc (0:ℝ) 1, nu M.q x ≤ N' := fun x hx =>
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hN x hx).trans (le_max_left _ _))
  set E4 := Real.exp (4 * Λ * M.T1)
  refine ⟨l0, N' ^ 3 * (2 * E4) * ρ ^ 2 / π, hl0, hl1, by positivity, fun h hh hh0 kn Ct hkn htail => ?_⟩
  have hkn0 : 0 < kn := by linarith
  set g := M.gfun h
  have hgc := M.gfun_continuous hh
  -- tail for `D`
  have htD : ∀ k, kn ≤ k → ‖∫ τ in Ioc 0 M.T1, (g τ : ℂ) * (cexp (I * k * τ) *
      PaperVerify.TransOp.mt M.Vg M.T1 k τ) ^ 2‖ ≤ (ρ * Ct) * k ^ (-2 : ℝ) := by
    intro k hk
    have hk0 : 0 < k := by linarith
    rw [M.D_eq hh hk0.ne', norm_div, norm_mul, norm_pow, norm_neg, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk0]
    have hp := M.norm_psi0_sq_le (B := B) le_rfl hk0.ne'
    have ht := htail k hk
    have hCt : 0 ≤ Ct / k := (norm_nonneg _).trans ht
    rw [Real.rpow_neg hk0.le, Real.rpow_two, div_le_iff₀ hk0]
    calc ‖M.psi k 0‖ ^ 2 * ‖DF M.q h k‖ ≤ ρ * (Ct / k) :=
          mul_le_mul hp ht (norm_nonneg _) hρ
      _ = ρ * Ct * (k ^ 2)⁻¹ * k := by field_simp
  have hmain := hT g M.Ltr (fun k τ => (cexp (I * k * τ) * PaperVerify.TransOp.mt M.Vg M.T1 k τ) ^ 2)
    hgc (fun τ hτ => M.gfun_zero hh0 hτ) M.Ltr_measurable hLb
    (fun k τ hτ => by
      rcases eq_or_ne k 0 with rfl | hk
      · obtain ⟨A, hA0, hA⟩ := M.Vg_bound
        rw [PaperVerify.TransOp.cor_sq hA0 M.Vg_measurable hA 0 hτ.1.le hτ.2]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
        simp [Ltr, indicator_of_mem (show τ ∈ Icc 0 M.T1 from ⟨hτ.1.le, hτ.2⟩),
          PaperVerify.TransOp.Lsq]
      · exact M.psi2_sq hk hτ)
    kn (ρ * Ct) hkn htD
  -- the band part
  have hband : ∫ k in (1:ℝ)..kn, ‖∫ τ in Ioc 0 M.T1, (g τ : ℂ) * (cexp (I * k * τ) *
      PaperVerify.TransOp.mt M.Vg M.T1 k τ) ^ 2‖ ^ 2 ≤
      ρ ^ 2 * ∫ k in (1:ℝ)..kn, ‖DF M.q h k‖ ^ 2 / k ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    have hcont : ContinuousOn (fun k : ℝ => ρ ^ 2 * (‖DF M.q h k‖ ^ 2 / k ^ 2)) (uIcc 1 kn) := by
      rw [uIcc_of_le hkn]
      refine continuousOn_const.mul ((((M.continuousOn_DF hh).mono fun k hk =>
        (show (0:ℝ) < k by linarith [hk.1])).norm.pow 2).div
        (continuousOn_pow 2) fun k hk => pow_ne_zero 2 (show (0:ℝ) < k by linarith [hk.1]).ne')
    have hcont2 : ContinuousOn (fun k : ℝ => ‖∫ τ in Ioc 0 M.T1, (g τ : ℂ) * (cexp (I * k * τ) *
        PaperVerify.TransOp.mt M.Vg M.T1 k τ) ^ 2‖ ^ 2) (uIcc 1 kn) :=
      ((M.continuous_Jk hh).norm.pow 2).continuousOn
    refine intervalIntegral.integral_mono_on hkn hcont2.intervalIntegrable hcont.intervalIntegrable
      fun k hk => ?_
    have hk0 : 0 < k := by linarith [hk.1]
    rw [M.D_eq hh hk0.ne', norm_div, norm_mul, norm_pow, norm_neg, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk0]
    have hp := M.norm_psi0_sq_le (B := B) le_rfl hk0.ne'
    rw [div_pow, mul_pow]
    have h1 : (‖M.psi k 0‖ ^ 2) ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (by positivity) hp 2
    calc (‖M.psi k 0‖ ^ 2) ^ 2 * ‖DF M.q h k‖ ^ 2 / k ^ 2 ≤ ρ ^ 2 * ‖DF M.q h k‖ ^ 2 / k ^ 2 := by
          gcongr
      _ = _ := by ring
  -- `‖h‖² ≤ N³ ‖g‖²`
  have hhg : ∫ x in (0:ℝ)..1, h x ^ 2 ≤ N' ^ 3 * ∫ s in (0:ℝ)..M.T1, g s ^ 2 := by
    rw [M.norm_sq_h hh, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on M.T1_pos.le
      ((((M.nu_cont.comp M.X_continuous).pow 3).mul (hgc.pow 2)).intervalIntegrable _ _)
      ((continuous_const.mul (hgc.pow 2)).intervalIntegrable _ _) fun s hs => ?_
    have hX : M.X s ∈ Icc (0:ℝ) 1 := by
      constructor
      · have := M.X_strictMono.monotone hs.1; rwa [M.X_zero] at this
      · have := M.X_strictMono.monotone hs.2; rwa [M.X_T1] at this
    have := M.nu_pos (M.X s)
    gcongr
    exact hN' _ hX
  have hg0 : 0 ≤ ∫ s in (0:ℝ)..M.T1, g s ^ 2 :=
    intervalIntegral.integral_nonneg M.T1_pos.le fun _ _ => sq_nonneg _
  have hl : 0 ≤ 1 - l0 := by linarith
  have hE4 : 0 < E4 := Real.exp_pos _
  have hpi := Real.pi_pos
  have hk3 : 0 ≤ kn ^ (-3 : ℝ) := by positivity
  have hX : 0 ≤ ∫ k in (1:ℝ)..kn, ‖DF M.q h k‖ ^ 2 / k ^ 2 :=
    intervalIntegral.integral_nonneg hkn fun k _ => by positivity
  -- combine
  have hfin : (1 - l0) * π * ∫ s in (0:ℝ)..M.T1, g s ^ 2 ≤
      2 * E4 * ρ ^ 2 * ((∫ k in (1:ℝ)..kn, ‖DF M.q h k‖ ^ 2 / k ^ 2) + Ct ^ 2 * kn ^ (-3 : ℝ)) := by
    refine hmain.trans ?_
    have h3 : (ρ * Ct) ^ 2 * kn ^ (-3 : ℝ) / 3 ≤ ρ ^ 2 * (Ct ^ 2 * kn ^ (-3 : ℝ)) := by
      rw [mul_pow]; have : 0 ≤ ρ ^ 2 * Ct ^ 2 * kn ^ (-3 : ℝ) := by positivity
      linarith
    calc 2 * E4 * ((∫ k in (1:ℝ)..kn, _) + (ρ * Ct) ^ 2 * kn ^ (-3 : ℝ) / 3)
        ≤ 2 * E4 * (ρ ^ 2 * (∫ k in (1:ℝ)..kn, ‖DF M.q h k‖ ^ 2 / k ^ 2) +
            ρ ^ 2 * (Ct ^ 2 * kn ^ (-3 : ℝ))) := by gcongr
      _ = _ := by ring
  calc (1 - l0) * ∫ x in (0:ℝ)..1, h x ^ 2 ≤ (1 - l0) * (N' ^ 3 * ∫ s in (0:ℝ)..M.T1, g s ^ 2) :=
        mul_le_mul_of_nonneg_left hhg hl
    _ = N' ^ 3 / π * ((1 - l0) * π * ∫ s in (0:ℝ)..M.T1, g s ^ 2) := by field_simp
    _ ≤ N' ^ 3 / π * (2 * E4 * ρ ^ 2 * ((∫ k in (1:ℝ)..kn, ‖DF M.q h k‖ ^ 2 / k ^ 2) +
          Ct ^ 2 * kn ^ (-3 : ℝ))) := by gcongr
    _ = _ := by ring

end Med

end PaperVerify.RLM
