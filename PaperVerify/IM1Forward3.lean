import PaperVerify.IM1Forward2

/-!
# lem:forward(i) 的组装
-/

open Complex Set MeasureTheory intervalIntegral Filter Topology
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen

namespace PaperVerify.IM1

variable {M : Med} {μ Q : ℝ}

/-- **lem:forward(i)**：`q = 0` 于 `[0, r₀]`，`h = 0` 于 `(r₀, 1]` 时
`∂d_q[h](k) = −ik(α₊² 𝓗(k) + 2α₊α₋ 𝓗(0) + α₋² 𝓗(−k))`，`α± = (1 ± d_q(k))/2` -/
theorem dDer_entrance (hZ : M.InZ μ Q) {h : ℝ → ℝ} (hh : Continuous h) (k : ℝ) {r0 : ℝ}
    (hr1 : r0 ≤ 1) (hflat : ∀ t ∈ Icc (0:ℝ) r0, M.q t = 0) (hsupp : ∀ t ∈ Ioc r0 1, h t = 0) :
    dDer M h k = -(I * k) * (((1 + pz M.q k 0) / 2) ^ 2 * Hh h k +
      2 * ((1 + pz M.q k 0) / 2) * ((1 - pz M.q k 0) / 2) * Hh h 0 +
      ((1 - pz M.q k 0) / 2) ^ 2 * Hh h (-k)) := by
  have hq := M.qc
  have hN := UHP.hN hZ
  have hqN := UHP.hqN hZ
  have hk : (0:ℝ) ≤ ((k:ℂ)).im := by simp
  have hψ0 : psi M.q k 0 ≠ 0 := psi_ne_zero hq hN hqN (UHP.hpos hZ) hk ⟨le_rfl, zero_le_one⟩
  set d := pz M.q k 0 with hd
  have hχ0 : chi M.q k 0 = I * psi M.q k 0 * d := by
    rw [hd, pz]; field_simp
  have hpt : ∀ t ∈ uIcc (0:ℝ) 1, (h t : ℂ) * E0f M k t =
      ((1 + d) / 2) ^ 2 * ((h t : ℂ) * cexp (2 * I * k * t)) +
      2 * ((1 + d) / 2) * ((1 - d) / 2) * ((h t : ℂ) * cexp (2 * I * ((0:ℝ):ℂ) * t)) +
      ((1 - d) / 2) ^ 2 * ((h t : ℂ) * cexp (2 * I * ((-k : ℝ) : ℂ) * t)) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    by_cases htr : t ≤ r0
    · have ht0 : t ∈ Icc (0:ℝ) r0 := ⟨ht.1, htr⟩
      set E := cexp (I * k * t) with hE
      set E' := cexp (-(I * k * t)) with hE'
      have hEE : E * E' = 1 := by rw [hE, hE', ← Complex.exp_add]; simp
      have e1 : E0f M k t = (psi M.q k t / psi M.q k 0) ^ 2 := by
        rw [E0f, show (2 * I * k * ∫ τ in (0:ℝ)..t, pzE M.q k τ) =
          I * k * (∫ τ in (0:ℝ)..t, pzE M.q k τ) + I * k * ∫ τ in (0:ℝ)..t, pzE M.q k τ by ring,
          Complex.exp_add, exp_int_eq_psi hZ k ht]
        ring
      have hratio : psi M.q k t / psi M.q k 0 = (1 + d) / 2 * E + (1 - d) / 2 * E' := by
        rw [div_eq_iff hψ0, psi_flat hZ k hr1 hflat ht0, hχ0, ← hE, ← hE']
        linear_combination (-(psi M.q k 0 * d * E) / 2 + psi M.q k 0 * d * E' / 2) * Complex.I_sq
      have e2 : cexp (2 * I * k * t) = E ^ 2 := by
        rw [hE, pow_two, ← Complex.exp_add]; ring_nf
      have e3 : cexp (2 * I * ((-k : ℝ) : ℂ) * t) = E' ^ 2 := by
        rw [hE', pow_two, ← Complex.exp_add]; push_cast; ring_nf
      have e4 : cexp (2 * I * ((0:ℝ):ℂ) * t) = 1 := by simp
      rw [e1, hratio, e2, e3, e4]
      linear_combination (2 * ((1 + d) / 2) * ((1 - d) / 2) * (h t : ℂ)) * hEE
    · have : h t = 0 := hsupp t ⟨lt_of_not_ge htr, ht.2⟩
      simp [this]
  have hc : ∀ κ : ℝ, Continuous fun t : ℝ => (h t : ℂ) * cexp (2 * I * κ * t) := fun κ =>
    (continuous_ofReal.comp hh).mul (Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal))
  unfold dDer Hh
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  · exact ((continuous_const.mul (hc k)).intervalIntegrable _ _)
  · exact ((continuous_const.mul (hc 0)).intervalIntegrable _ _)
  · exact (((continuous_const.mul (hc k)).add (continuous_const.mul (hc 0))).intervalIntegrable _ _)
  · exact ((continuous_const.mul (hc (-k))).intervalIntegrable _ _)

end PaperVerify.IM1

#print axioms PaperVerify.IM1.dDer_entrance
