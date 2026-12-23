import PaperVerify.IM1Forward

/-!
# lem:forward(i)：入口平坦时的显式公式

若 `q = 0` 于 `[0, r₀]`，`h` 在 `(r₀, 1]` 上为零，则（`α± = (1 ± d)/2`，`𝓗(κ) = ∫₀¹ h e^{2iκt}`）
`∂d_q[h](k) = −ik (α₊² 𝓗(k) + 2α₊α₋ 𝓗(0) + α₋² 𝓗(−k))`。
-/

open Complex Set MeasureTheory intervalIntegral Filter Topology
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen

namespace PaperVerify.IM1

variable {M : Med} {μ Q : ℝ}

/-- `𝓗(κ) = ∫₀¹ h(t) e^{2iκt} dt` -/
noncomputable def Hh (h : ℝ → ℝ) (κ : ℝ) : ℂ := ∫ t in (0:ℝ)..1, (h t : ℂ) * cexp (2 * I * κ * t)

/-- `exp(ik∫₀ˣ p) = ψ(x)/ψ(0)` -/
theorem exp_int_eq_psi (hZ : M.InZ μ Q) (k : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    cexp (I * k * ∫ τ in (0:ℝ)..x, pzE M.q k τ) = psi M.q k x / psi M.q k 0 := by
  have hq := M.qc
  have hN := UHP.hN hZ
  have hqN := UHP.hqN hZ
  have hk : (0:ℝ) ≤ ((k:ℂ)).im := by simp
  have hψ : ∀ t ∈ Icc (0:ℝ) 1, psi M.q k t ≠ 0 := fun t ht =>
    psi_ne_zero hq hN hqN (UHP.hpos hZ) hk ht
  have hP := pzE_cont_τ hZ k
  have hec : Continuous fun t => cexp (-(I * k) * ∫ τ in (0:ℝ)..t, pzE M.q k τ) :=
    Complex.continuous_exp.comp (continuous_const.mul
      (continuous_primitive (fun a b => hP.intervalIntegrable a b) 0))
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := fun _ => (0:ℂ)) hx.1
    (((continuousOn_psi_x hq hN hqN k).mono (Icc_subset_Icc le_rfl hx.2)).mul hec.continuousOn)
    (fun t ht => by
      have ht1 : t < 1 := lt_of_lt_of_le ht.2 hx.2
      have ht01 : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht1.le⟩
      have hd := (hasDerivAt_psi hq hN hqN (k : ℂ) ht1).mul (hasDerivAt_expint hP (-(I * k)) t)
      refine hd.congr_deriv ?_
      rw [pzE_eq k ht01, pz]
      have := hψ t ht01
      field_simp
      ring)
    intervalIntegrable_const
  simp only [intervalIntegral.integral_const, smul_zero, Pi.mul_apply, intervalIntegral.integral_same,
    mul_zero, Complex.exp_zero, mul_one] at hF
  have hψ0 := hψ 0 ⟨le_rfl, zero_le_one⟩
  rw [eq_div_iff hψ0]
  have e : psi M.q k x = psi M.q k 0 * cexp (I * k * ∫ τ in (0:ℝ)..x, pzE M.q k τ) := by
    have h2 : psi M.q k x * cexp (-(I * k) * ∫ τ in (0:ℝ)..x, pzE M.q k τ) = psi M.q k 0 := by
      linear_combination -hF
    have hex : cexp (-(I * k) * ∫ τ in (0:ℝ)..x, pzE M.q k τ) *
        cexp (I * k * ∫ τ in (0:ℝ)..x, pzE M.q k τ) = 1 := by
      rw [← Complex.exp_add]; simp [neg_mul]
    linear_combination cexp (I * k * ∫ τ in (0:ℝ)..x, pzE M.q k τ) * h2 - psi M.q k x * hex
  rw [e]; ring

/-- 平坦段上：`ψ(x) = ((ψ₀ − iχ₀) e^{ikx} + (ψ₀ + iχ₀) e^{−ikx})/2` -/
theorem psi_flat (hZ : M.InZ μ Q) (k : ℝ) {r0 : ℝ} (hr1 : r0 ≤ 1)
    (hflat : ∀ t ∈ Icc (0:ℝ) r0, M.q t = 0) {x : ℝ} (hx : x ∈ Icc (0:ℝ) r0) :
    psi M.q k x = ((psi M.q k 0 - I * chi M.q k 0) * cexp (I * k * x) +
      (psi M.q k 0 + I * chi M.q k 0) * cexp (-(I * k * x))) / 2 := by
  have hq := M.qc
  have hN := UHP.hN hZ
  have hqN := UHP.hqN hZ
  have hsub : Icc 0 x ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl (hx.2.trans hr1)
  have hψc := (continuousOn_psi_x hq hN hqN (k : ℂ)).mono hsub
  have hχc := (continuousOn_chi_x hq hN hqN (k : ℂ)).mono hsub
  have he : ∀ (c : ℂ) (t : ℝ), HasDerivAt (fun t : ℝ => cexp (c * t)) (cexp (c * t) * (c * 1)) t :=
    fun c t => ((hasDerivAt_id t).ofReal_comp.const_mul c).cexp
  have hcexp : ∀ c : ℂ, Continuous fun t : ℝ => cexp (c * t) := fun c =>
    Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)
  -- `(ψ + iχ) e^{ikx}` 与 `(ψ − iχ) e^{−ikx}` 守恒
  have hA := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := fun _ => (0:ℂ)) hx.1
    ((hψc.add (continuousOn_const.mul hχc)).mul (hcexp (I * k)).continuousOn)
    (fun t ht => by
      have ht1 : t < 1 := lt_of_lt_of_le ht.2 (hx.2.trans hr1)
      have hq0 : M.q t = 0 := hflat t ⟨ht.1.le, ht.2.le.trans hx.2⟩
      have hd := ((hasDerivAt_psi hq hN hqN (k : ℂ) ht1).add
        ((hasDerivAt_chi hq hN hqN (k : ℂ) ht1).const_mul I)).mul (he (I * k) t)
      refine hd.congr_deriv ?_
      simp only [Pi.add_apply]
      rw [hq0]
      push_cast
      linear_combination (k * chi M.q k t * cexp (I * k * t)) * Complex.I_sq)
    intervalIntegrable_const
  have hB := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := fun _ => (0:ℂ)) hx.1
    ((hψc.sub (continuousOn_const.mul hχc)).mul (hcexp (-(I * k))).continuousOn)
    (fun t ht => by
      have ht1 : t < 1 := lt_of_lt_of_le ht.2 (hx.2.trans hr1)
      have hq0 : M.q t = 0 := hflat t ⟨ht.1.le, ht.2.le.trans hx.2⟩
      have hd := ((hasDerivAt_psi hq hN hqN (k : ℂ) ht1).sub
        ((hasDerivAt_chi hq hN hqN (k : ℂ) ht1).const_mul I)).mul (he (-(I * k)) t)
      refine hd.congr_deriv ?_
      simp only [Pi.sub_apply]
      rw [hq0]
      push_cast
      linear_combination (k * chi M.q k t * cexp (-(I * k) * t)) * Complex.I_sq)
    intervalIntegrable_const
  simp only [intervalIntegral.integral_const, smul_zero, Pi.mul_apply, Pi.add_apply, Pi.sub_apply,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hA hB
  have hex : cexp (I * k * x) * cexp (-(I * k * x)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hex' : cexp (-(I * k) * x) = cexp (-(I * k * x)) := by ring_nf
  rw [hex'] at hB
  linear_combination (-(cexp (-(I * k * x)) / 2)) * hA + (-(cexp (I * k * x) / 2)) * hB +
    (-(psi M.q k x)) * hex

end PaperVerify.IM1

#print axioms PaperVerify.IM1.exp_int_eq_psi
#print axioms PaperVerify.IM1.psi_flat
