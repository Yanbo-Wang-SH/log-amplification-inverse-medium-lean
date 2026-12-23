import PaperVerify.RLMLsPhys

/-! # paper2, lem:jost — bounds for `m = e^{-iks}ψ` and its derivatives, uniform in `k`

`m' = m₁ = e^{-iks}(ψ₁ - ikψ)`, and on `(0,T₁)`: `m'' = F - 2ik m₁` with `F = V(X s) m`.
From `(e^{2iks} m₁)' = e^{2iks} F`, `m₁(T₁) = 0` we get `|m₁| ≤ T₁ sup|F|`; from
`(e^{2iks}(2ik m₁ - F))' = -e^{2iks} F'` we get `|m''| ≤ |F(T₁)| + T₁ sup|F'|` (lem:jost). -/

open MeasureTheory Set Filter Topology intervalIntegral Complex

namespace PaperVerify.RLM

namespace Med

variable (M : Med)

/-- `m₁ = m'` -/
noncomputable def m1 (k s : ℝ) : ℂ := cexp (-(I * k * s)) * (M.psi1 k s - I * k * M.psi k s)

/-- `F = V(X s) m(s)` (continuous version of the potential) -/
noncomputable def Fx (k s : ℝ) : ℂ := (M.Vx (M.X s) : ℂ) * M.mfun k s

lemma hasDerivAt_eneg (k s : ℝ) :
    HasDerivAt (fun s : ℝ => cexp (-(I * k * s))) (-(I * k) * cexp (-(I * k * s))) s := by
  have h1 : HasDerivAt (fun y : ℂ => -(I * k * y)) (-(I * k)) (s : ℂ) :=
    (((hasDerivAt_id (s : ℂ)).const_mul (I * (k : ℂ))).neg).congr_deriv (by ring)
  exact ((h1.cexp).comp_ofReal).congr_deriv (by ring)

lemma hasDerivAt_mfun (k s : ℝ) : HasDerivAt (M.mfun k) (M.m1 k s) s := by
  have h := (hasDerivAt_eneg k s).mul (M.hasDerivAt_psi k s)
  refine h.congr_deriv ?_
  simp only [m1]; ring

lemma hasDerivAt_m1 (k : ℝ) {s : ℝ} (hs : s ∈ Ioo 0 M.T1) :
    HasDerivAt (M.m1 k) (M.Fx k s - 2 * I * k * M.m1 k s) s := by
  have h := (hasDerivAt_eneg k s).mul ((M.hasDerivAt_psi1 k hs).sub
    ((M.hasDerivAt_psi k s).const_mul (I * k)))
  refine h.congr_deriv ?_
  simp only [m1, Fx, mfun, Pi.sub_apply]
  ring_nf
  rw [I_sq]; ring

lemma continuous_m1 (k : ℝ) : Continuous (M.m1 k) :=
  (by fun_prop : Continuous fun s : ℝ => cexp (-(I * k * s))).mul
    ((M.continuous_psi1 k).sub (continuous_const.mul (M.continuous_psi k)))

lemma m1_T1 (k : ℝ) : M.m1 k M.T1 = 0 := by
  simp only [m1, M.psi1_T1, M.psi_T1, sub_self, mul_zero]

lemma X_mem_Icc {s : ℝ} (hs : s ∈ Icc 0 M.T1) : M.X s ∈ Icc (0:ℝ) 1 := by
  constructor
  · have := M.X_strictMono.monotone hs.1; rwa [M.X_zero] at this
  · have := M.X_strictMono.monotone hs.2; rwa [M.X_T1] at this

lemma continuousOn_VxX : ContinuousOn (fun s => M.Vx (M.X s)) (Icc 0 M.T1) :=
  M.Vx_continuousOn.comp M.X_continuous.continuousOn fun s hs => M.X_mem_Icc hs

lemma continuousOn_Fx (k : ℝ) : ContinuousOn (M.Fx k) (Icc 0 M.T1) :=
  (Complex.continuous_ofReal.comp_continuousOn M.continuousOn_VxX).mul
    (M.continuous_mfun k).continuousOn

end Med

namespace Med

variable (M : Med)

/-- `V'` on `(0,1)` -/
noncomputable def Vx' (x : ℝ) : ℝ :=
  M.q3 x / (4 * (1 + M.q x) ^ 2) - 9 * M.q1 x * M.q2 x / (8 * (1 + M.q x) ^ 3)
    + 15 * M.q1 x ^ 3 / (16 * (1 + M.q x) ^ 4)

lemma hasDerivAt_Vx {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt M.Vx (M.Vx' x) x := by
  have hp := M.one_add_q_pos x
  have hq := (M.hd x).const_add 1
  have h := ((M.hd3 x hx).div ((hq.pow 2).const_mul 4) (by simp only [Pi.pow_apply]; positivity)).sub
    ((((M.hd2 x hx).pow 2).const_mul 5).div ((hq.pow 3).const_mul 16)
      (by simp only [Pi.pow_apply]; positivity))
  refine h.congr_deriv ?_
  simp only [Vx', Pi.pow_apply]
  field_simp
  ring

set_option maxHeartbeats 1000000 in
lemma continuousOn_Vx' : ContinuousOn M.Vx' (Icc 0 1) := by
  have hp : ∀ x ∈ Icc (0:ℝ) 1, (0:ℝ) < 1 + M.q x := fun x _ => M.one_add_q_pos x
  have hqc := M.qc
  have hq1 := M.hc1
  have hq2 := M.hc2
  have hq3 := M.hc3
  have d2 : ContinuousOn (fun x => 4 * (1 + M.q x) ^ 2) (Icc 0 1) := by fun_prop
  have d3 : ContinuousOn (fun x => 8 * (1 + M.q x) ^ 3) (Icc 0 1) := by fun_prop
  have d4 : ContinuousOn (fun x => 16 * (1 + M.q x) ^ 4) (Icc 0 1) := by fun_prop
  have n2 : ContinuousOn (fun x => 9 * M.q1 x * M.q2 x) (Icc 0 1) := by fun_prop
  have n3 : ContinuousOn (fun x => 15 * M.q1 x ^ 3) (Icc 0 1) := by fun_prop
  exact ((hq3.div d2 fun x hx => mul_ne_zero (by norm_num) (pow_ne_zero _ (hp x hx).ne')).sub
    (n2.div d3 fun x hx => mul_ne_zero (by norm_num) (pow_ne_zero _ (hp x hx).ne'))).add
    (n3.div d4 fun x hx => mul_ne_zero (by norm_num) (pow_ne_zero _ (hp x hx).ne'))

/-- `F' = V'(X)/ν(X) · m + V(X) m₁` -/
noncomputable def Fx' (k s : ℝ) : ℂ :=
  ((M.Vx' (M.X s) / nu M.q (M.X s) : ℝ) : ℂ) * M.mfun k s + (M.Vx (M.X s) : ℂ) * M.m1 k s

lemma hasDerivAt_Fx (k : ℝ) {s : ℝ} (hs : s ∈ Ioo 0 M.T1) : HasDerivAt (M.Fx k) (M.Fx' k s) s := by
  have hV : HasDerivAt (fun s => M.Vx (M.X s)) (M.Vx' (M.X s) * (nu M.q (M.X s))⁻¹) s :=
    (M.hasDerivAt_Vx (M.X_mem_Ioo hs)).comp s (M.hasDerivAt_X s)
  have h := (hV.ofReal_comp).mul (M.hasDerivAt_mfun k s)
  refine h.congr_deriv ?_
  simp only [Fx']; push_cast; ring

lemma continuousOn_Fx' (k : ℝ) : ContinuousOn (M.Fx' k) (Icc 0 M.T1) := by
  have h1 : ContinuousOn (fun s => M.Vx' (M.X s) / nu M.q (M.X s)) (Icc 0 M.T1) :=
    (M.continuousOn_Vx'.comp M.X_continuous.continuousOn fun s hs => M.X_mem_Icc hs).div
      (M.nu_cont.comp M.X_continuous).continuousOn fun s _ => (M.nu_pos _).ne'
  exact ((Complex.continuous_ofReal.comp_continuousOn h1).mul (M.continuous_mfun k).continuousOn).add
    ((Complex.continuous_ofReal.comp_continuousOn M.continuousOn_VxX).mul (M.continuous_m1 k).continuousOn)

lemma norm_e2 (k σ : ℝ) : ‖cexp (2 * I * k * σ)‖ = 1 := by
  rw [show 2 * I * (k:ℂ) * (σ:ℂ) = ((2 * k * σ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

lemma hasDerivAt_e2 (k σ : ℝ) :
    HasDerivAt (fun σ : ℝ => cexp (2 * I * k * σ)) (2 * I * k * cexp (2 * I * k * σ)) σ := by
  have h1 : HasDerivAt (fun y : ℂ => 2 * I * k * y) (2 * I * k) (σ : ℂ) :=
    ((hasDerivAt_id (σ : ℂ)).const_mul (2 * I * (k : ℂ))).congr_deriv (by ring)
  exact ((h1.cexp).comp_ofReal).congr_deriv (by ring)

/-- **lem:jost (a)**: `|m| ≤ C_m` on `[0,T₁]` -/
lemma mfun_bound : ∃ Cm, 0 ≤ Cm ∧ ∀ k : ℝ, k ≠ 0 → ∀ s ∈ Icc 0 M.T1, ‖M.mfun k s‖ ≤ Cm := by
  obtain ⟨A, hA0, hA⟩ := M.Vg_bound
  refine ⟨1 + (M.T1 - 0) * (A * (M.T1 - 0) * Real.exp (A * (M.T1 - 0) ^ 2)),
    by have := M.T1_pos; positivity, fun k hk s hs => ?_⟩
  rw [M.mfun_eq_mt hk hs]
  exact PaperVerify.TransOp.norm_mt_le hA0 M.Vg_measurable hA k hs

lemma VxX_bound : ∃ A, 0 ≤ A ∧ ∀ s ∈ Icc 0 M.T1, |M.Vx (M.X s)| ≤ A := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn M.Vx_continuousOn
  exact ⟨max C 0, le_max_right _ _, fun s hs =>
    (Real.norm_eq_abs _ ▸ hC _ (M.X_mem_Icc hs)).trans (le_max_left _ _)⟩

/-- **lem:jost (b)**, parametric form: `|m'| ≤ T₁ A C_m` -/
lemma m1_le {Cm A : ℝ} (hCm0 : 0 ≤ Cm) (hCm : ∀ k : ℝ, k ≠ 0 → ∀ s ∈ Icc 0 M.T1, ‖M.mfun k s‖ ≤ Cm)
    (hA0 : 0 ≤ A) (hA : ∀ s ∈ Icc 0 M.T1, |M.Vx (M.X s)| ≤ A) :
    ∀ k : ℝ, k ≠ 0 → ∀ s ∈ Icc 0 M.T1, ‖M.m1 k s‖ ≤ M.T1 * (A * Cm) := by
  intro k hk s hs
  have hd : ∀ σ : ℝ, σ ∈ Ioo s M.T1 → HasDerivAt (fun σ : ℝ => cexp (2 * I * k * σ) * M.m1 k σ)
      (cexp (2 * I * k * σ) * M.Fx k σ) σ := by
    intro σ hσ
    have hσ0 : σ ∈ Ioo 0 M.T1 := ⟨lt_of_le_of_lt hs.1 hσ.1, hσ.2⟩
    exact ((hasDerivAt_e2 k σ).mul (M.hasDerivAt_m1 k hσ0)).congr_deriv (by ring)
  have hsub : Icc s M.T1 ⊆ Icc 0 M.T1 := Icc_subset_Icc hs.1 le_rfl
  have hcF : ContinuousOn (fun σ : ℝ => cexp (2 * I * k * σ) * M.Fx k σ) (Icc s M.T1) :=
    ((by fun_prop : Continuous fun σ : ℝ => cexp (2 * I * k * σ)).continuousOn).mul
      ((M.continuousOn_Fx k).mono hsub)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2
    (((by fun_prop : Continuous fun σ : ℝ => cexp (2 * I * k * σ)).mul (M.continuous_m1 k)).continuousOn)
    hd (hcF.intervalIntegrable_of_Icc hs.2)
  simp only [Pi.mul_apply, M.m1_T1, mul_zero, zero_sub] at hftc
  calc ‖M.m1 k s‖ = ‖-(cexp (2 * I * k * s) * M.m1 k s)‖ := by
        rw [norm_neg, norm_mul, norm_e2, one_mul]
    _ = ‖∫ σ in s..M.T1, cexp (2 * I * k * σ) * M.Fx k σ‖ := by rw [hftc]
    _ ≤ (A * Cm) * |M.T1 - s| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ => by
          rw [uIoc_of_le hs.2] at hσ
          have hσ' : σ ∈ Icc 0 M.T1 := ⟨hs.1.trans hσ.1.le, hσ.2⟩
          rw [norm_mul, norm_e2, one_mul, Fx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (hA σ hσ') (hCm k hk σ hσ') (norm_nonneg _) hA0
    _ ≤ M.T1 * (A * Cm) := by
        rw [abs_of_nonneg (by linarith [hs.2])]; nlinarith [hs.1, mul_nonneg hA0 hCm0]


/-- **lem:jost (b)**: `|m'| ≤ C₁` on `[0,T₁]` -/
lemma m1_bound : ∃ C1, 0 ≤ C1 ∧ ∀ k : ℝ, k ≠ 0 → ∀ s ∈ Icc 0 M.T1, ‖M.m1 k s‖ ≤ C1 := by
  obtain ⟨Cm, hCm0, hCm⟩ := M.mfun_bound
  obtain ⟨A, hA0, hA⟩ := M.VxX_bound
  exact ⟨M.T1 * (A * Cm), by have := M.T1_pos; positivity, M.m1_le hCm0 hCm hA0 hA⟩

end Med

namespace Med

variable (M : Med)

lemma Fx'_le {Cm C1 A A1 : ℝ} (hCm : ∀ k : ℝ, k ≠ 0 → ∀ s ∈ Icc 0 M.T1, ‖M.mfun k s‖ ≤ Cm)
    (hC1 : ∀ k : ℝ, k ≠ 0 → ∀ s ∈ Icc 0 M.T1, ‖M.m1 k s‖ ≤ C1)
    (hA0 : 0 ≤ A) (hA : ∀ s ∈ Icc 0 M.T1, |M.Vx (M.X s)| ≤ A)
    (hA10 : 0 ≤ A1) (hA1 : ∀ s ∈ Icc 0 M.T1, ‖M.Vx' (M.X s) / nu M.q (M.X s)‖ ≤ A1) :
    ∀ k : ℝ, k ≠ 0 → ∀ s ∈ Icc 0 M.T1, ‖M.Fx' k s‖ ≤ A1 * Cm + A * C1 := by
  intro k hk s hs
  rw [Fx']
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (hA1 s hs) (hCm k hk s hs) (norm_nonneg _) hA10
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hA s hs) (hC1 k hk s hs) (norm_nonneg _) hA0

lemma Fx'_bound : ∃ C3, 0 ≤ C3 ∧ ∀ k : ℝ, k ≠ 0 → ∀ s ∈ Icc 0 M.T1, ‖M.Fx' k s‖ ≤ C3 := by
  obtain ⟨Cm, hCm0, hCm⟩ := M.mfun_bound
  obtain ⟨C1, hC10, hC1⟩ := M.m1_bound
  obtain ⟨A, hA0, hA⟩ := M.VxX_bound
  have h1 : ContinuousOn (fun s => M.Vx' (M.X s) / nu M.q (M.X s)) (Icc 0 M.T1) :=
    (M.continuousOn_Vx'.comp M.X_continuous.continuousOn fun s hs => M.X_mem_Icc hs).div
      (M.nu_cont.comp M.X_continuous).continuousOn fun s _ => (M.nu_pos _).ne'
  obtain ⟨A1, hA1⟩ := isCompact_Icc.exists_bound_of_continuousOn h1
  exact ⟨max A1 0 * Cm + A * C1, by positivity, M.Fx'_le hCm hC1 hA0 hA (le_max_right _ _)
    fun s hs => (hA1 s hs).trans (le_max_left _ _)⟩

/-- **lem:jost (c)**: `|m''| = |F - 2ik m₁| ≤ C₂` on `[0,T₁]` -/
lemma m2_le {Cm A C3 : ℝ} (hCm0 : 0 ≤ Cm) (hCm : ∀ k : ℝ, k ≠ 0 → ∀ s ∈ Icc 0 M.T1, ‖M.mfun k s‖ ≤ Cm)
    (hA0 : 0 ≤ A) (hA : ∀ s ∈ Icc 0 M.T1, |M.Vx (M.X s)| ≤ A)
    (hC30 : 0 ≤ C3) (hC3 : ∀ k : ℝ, k ≠ 0 → ∀ s ∈ Icc 0 M.T1, ‖M.Fx' k s‖ ≤ C3) :
    ∀ k : ℝ, k ≠ 0 → ∀ s ∈ Icc 0 M.T1,
    ‖M.Fx k s - 2 * I * k * M.m1 k s‖ ≤ A * Cm + M.T1 * C3 := by
  intro k hk s hs
  set Q : ℝ → ℂ := fun σ => cexp (2 * I * k * σ) * (2 * I * k * M.m1 k σ - M.Fx k σ)
  have hd : ∀ σ : ℝ, σ ∈ Ioo s M.T1 → HasDerivAt Q (-(cexp (2 * I * k * σ) * M.Fx' k σ)) σ := by
    intro σ hσ
    have hσ0 : σ ∈ Ioo 0 M.T1 := ⟨lt_of_le_of_lt hs.1 hσ.1, hσ.2⟩
    have h := (hasDerivAt_e2 k σ).mul (((M.hasDerivAt_m1 k hσ0).const_mul (2 * I * k)).sub
      (M.hasDerivAt_Fx k hσ0))
    refine h.congr_deriv ?_
    simp only [Pi.sub_apply]
    ring_nf
  have hsub : Icc s M.T1 ⊆ Icc 0 M.T1 := Icc_subset_Icc hs.1 le_rfl
  have hQc : ContinuousOn Q (Icc s M.T1) :=
    ((by fun_prop : Continuous fun σ : ℝ => cexp (2 * I * k * σ)).continuousOn).mul
      ((continuousOn_const.mul (M.continuous_m1 k).continuousOn).sub ((M.continuousOn_Fx k).mono hsub))
  have hic : ContinuousOn (fun σ : ℝ => -(cexp (2 * I * k * σ) * M.Fx' k σ)) (Icc s M.T1) :=
    (((by fun_prop : Continuous fun σ : ℝ => cexp (2 * I * k * σ)).continuousOn).mul
      ((M.continuousOn_Fx' k).mono hsub)).neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2 hQc hd
    (hic.intervalIntegrable_of_Icc hs.2)
  have hQT : Q M.T1 = -(cexp (2 * I * k * M.T1) * M.Fx k M.T1) := by
    simp only [Q, M.m1_T1, mul_zero, zero_sub, mul_neg]
  have hQs : Q s = Q M.T1 - ∫ σ in s..M.T1, -(cexp (2 * I * k * σ) * M.Fx' k σ) := by
    rw [hftc]; ring
  have hint : ‖∫ σ in s..M.T1, -(cexp (2 * I * k * σ) * M.Fx' k σ)‖ ≤ C3 * |M.T1 - s| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ => by
      rw [uIoc_of_le hs.2] at hσ
      rw [norm_neg, norm_mul, norm_e2, one_mul]
      exact hC3 k hk σ ⟨hs.1.trans hσ.1.le, hσ.2⟩
  have hTs : |M.T1 - s| ≤ M.T1 := by rw [abs_of_nonneg (by linarith [hs.2])]; linarith [hs.1]
  have hF1 : ‖M.Fx k M.T1‖ ≤ A * Cm := by
    have hT : M.T1 ∈ Icc 0 M.T1 := ⟨M.T1_pos.le, le_rfl⟩
    rw [Fx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hA _ hT) (hCm k hk _ hT) (norm_nonneg _) hA0
  calc ‖M.Fx k s - 2 * I * k * M.m1 k s‖ = ‖Q s‖ := by
        simp only [Q, norm_mul, norm_e2, one_mul, ← norm_neg (2 * I * k * M.m1 k s - M.Fx k s)]
        congr 1; ring
    _ ≤ ‖Q M.T1‖ + ‖∫ σ in s..M.T1, -(cexp (2 * I * k * σ) * M.Fx' k σ)‖ := by
        rw [hQs]; exact norm_sub_le _ _
    _ ≤ A * Cm + C3 * M.T1 := by
        rw [hQT, norm_neg, norm_mul, norm_e2, one_mul]
        exact add_le_add hF1 (hint.trans (mul_le_mul_of_nonneg_left hTs hC30))
    _ = A * Cm + M.T1 * C3 := by ring


lemma m2_bound : ∃ C2, 0 ≤ C2 ∧ ∀ k : ℝ, k ≠ 0 → ∀ s ∈ Icc 0 M.T1,
    ‖M.Fx k s - 2 * I * k * M.m1 k s‖ ≤ C2 := by
  obtain ⟨Cm, hCm0, hCm⟩ := M.mfun_bound
  obtain ⟨A, hA0, hA⟩ := M.VxX_bound
  obtain ⟨C3, hC30, hC3⟩ := M.Fx'_bound
  exact ⟨A * Cm + M.T1 * C3, by have := M.T1_pos; positivity, M.m2_le hCm0 hCm hA0 hA hC30 hC3⟩

end Med

end PaperVerify.RLM
