import PaperVerify.RLMUniform

/-! # paper2, lem:H — the impedance in terms of the Jost function

`p = ν + (ν m'(τ)/m(τ) - q'/(4(1+q)))/(ik)` (eq:pjost), hence `|p - ν| ≤ C/|k|` on `[0,1]`. -/

open MeasureTheory Set Filter Topology intervalIntegral Complex

namespace PaperVerify.RLM

namespace Med

variable (M : Med)

lemma psi_eq_e_mfun (k s : ℝ) : M.psi k s = cexp (I * k * s) * M.mfun k s := by
  simp only [mfun, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

lemma psi1_eq (k s : ℝ) : M.psi1 k s = cexp (I * k * s) * (M.m1 k s + I * k * M.mfun k s) := by
  have h1 : cexp (I * k * s) * cexp (-(I * k * s)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  simp only [m1, mfun]
  linear_combination (-M.psi1 k s) * h1

/-- `Y = ν m'(τ)/m(τ) - q'/(4(1+q))` -/
noncomputable def Yp (k x : ℝ) : ℂ :=
  (nu M.q x : ℂ) * M.M1x k x / M.Mx k x - ((M.q1 x / (4 * (1 + M.q x)) : ℝ) : ℂ)

lemma Mx_ne {k : ℝ} (hk : k ≠ 0) (x : ℝ) : M.Mx k x ≠ 0 := by
  intro h0
  have hP : M.Psi k x = cexp (I * k * M.tau x) * M.Mx k x := by
    rw [M.Psi_eq_psi_tau, M.psi_eq_e_mfun]; rfl
  rw [h0, mul_zero] at hP
  simp only [Psi] at hP
  have hw : (M.w x : ℂ) ≠ 0 := by exact_mod_cast (M.w_pos x).ne'
  have := jost_ne_zero M.hμ0 M.hd M.hc1 M.h0 M.hμ hk x
  exact (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hw) this) hP

/-- **eq:pjost**: `p = ν + Y/(ik)` -/
theorem imp_eq {k : ℝ} (hk : k ≠ 0) (x : ℝ) :
    imp M.q k x = (nu M.q x : ℂ) + M.Yp k x / (I * k) := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hφ := jost_ne_zero M.hμ0 M.hd M.hc1 M.h0 M.hμ hk x
  have hw : (M.w x : ℂ) ≠ 0 := by exact_mod_cast (M.w_pos x).ne'
  have hc : cexp (-(I * k * (1 - M.T1))) ≠ 0 := Complex.exp_ne_zero _
  have he : cexp (I * k * M.tau x) ≠ 0 := Complex.exp_ne_zero _
  have hM := M.Mx_ne hk x
  have hp : ((1 + M.q x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (M.one_add_q_pos x).ne'
  -- Ψ and Ψ₁ in terms of m
  have hP : M.Psi k x = cexp (I * k * M.tau x) * M.Mx k x := by
    rw [M.Psi_eq_psi_tau, M.psi_eq_e_mfun]; rfl
  have hP1 : M.Psi1 k x = cexp (I * k * M.tau x) * (M.M1x k x + I * k * M.Mx k x) := by
    have : M.Psi1 k x = M.psi1 k (M.tau x) := by simp [psi1, M.X_tau]
    rw [this, M.psi1_eq]; rfl
  simp only [Psi] at hP
  simp only [Psi1, a] at hP1
  have h4 := M.w_pow4 x
  have h4c : ((1 + M.q x : ℝ) : ℂ) = (M.w x : ℂ) ^ 4 := by rw [← h4]; push_cast; ring
  simp only [imp, Yp, M.nu_eq_w2]
  push_cast at hP hP1 h4c hp ⊢
  rw [h4c]
  -- solve for `φ` and `φ'`
  have hφe : jost M.q k x = cexp (I * k * M.tau x) * M.Mx k x / (cexp (-(I * k * (1 - M.T1))) * M.w x) := by
    field_simp; linear_combination hP
  have hφ'e : jost' M.q k x = M.w x * (cexp (I * k * M.tau x) * (M.M1x k x + I * k * M.Mx k x) /
      cexp (-(I * k * (1 - M.T1))) - M.q1 x / (4 * M.w x ^ 5) * jost M.q k x) := by
    field_simp; field_simp at hP1; linear_combination hP1
  rw [hφ'e, hφe]
  field_simp
  ring

lemma norm_cexp_Ik (k s : ℝ) : ‖cexp (I * k * s)‖ = 1 := by
  rw [show I * (k:ℂ) * (s:ℂ) = ((k * s : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

lemma norm_Mx {k : ℝ} (x : ℝ) : ‖M.Mx k x‖ = M.w x * ‖jost M.q k x‖ := by
  have hP : M.Psi k x = cexp (I * k * M.tau x) * M.Mx k x := by
    rw [M.Psi_eq_psi_tau, M.psi_eq_e_mfun]; rfl
  have h1 : ‖M.Psi k x‖ = ‖M.Mx k x‖ := by rw [hP, norm_mul, norm_cexp_Ik, one_mul]
  rw [← h1]
  simp only [Psi, norm_mul]
  rw [show -(I * (k:ℂ) * (1 - (M.T1:ℂ))) = ((-(k * (1 - M.T1)) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (M.w_pos x), one_mul]

lemma w_ge {μ Q : ℝ} (hZ : M.InZ μ Q) (x : ℝ) : Real.sqrt (Real.sqrt μ) ≤ M.w x := by
  have h := hZ.nu_ge x
  rw [M.nu_eq_w2] at h
  calc Real.sqrt (Real.sqrt μ) ≤ Real.sqrt (M.w x ^ 2) := Real.sqrt_le_sqrt h
    _ = M.w x := Real.sqrt_sq (M.w_pos x).le

/-- `E = 2 e^{Q/μ}` -/
noncomputable def Ebar (μ Q : ℝ) : ℝ := 2 * Real.exp (Q / μ)

lemma Mx_ge {μ Q : ℝ} (hZ : M.InZ μ Q) {k : ℝ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    Real.sqrt (Real.sqrt μ) / Real.sqrt (Ebar μ Q) ≤ ‖M.Mx k x‖ := by
  rw [M.norm_Mx]
  have hb := (lem_basic M.hμ0 M.hd M.hc1 M.h0 M.hμ hZ.B_le hk hx).2.2
  rw [div_eq_mul_one_div]
  exact mul_le_mul (M.w_ge hZ x) hb (by positivity) (M.w_pos x).le

/-- the constant of lem:H: `|Y| ≤ H` on `[0,1]` -/
noncomputable def Hbar (μ Q : ℝ) : ℝ :=
  Nbar Q * C1bar μ Q * Real.sqrt (Ebar μ Q) / Real.sqrt (Real.sqrt μ) + Q / (4 * μ)

lemma Yp_le {μ Q : ℝ} (hZ : M.InZ μ Q) {k : ℝ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖M.Yp k x‖ ≤ Hbar μ Q := by
  have hμ := hZ.hμ
  have hE : 0 < Real.sqrt (Ebar μ Q) := Real.sqrt_pos.2 (by unfold Ebar; positivity)
  have hs : 0 < Real.sqrt (Real.sqrt μ) := Real.sqrt_pos.2 (Real.sqrt_pos.2 hμ)
  have hlo := M.Mx_ge hZ hk hx
  have hlo' : 0 < ‖M.Mx k x‖ := lt_of_lt_of_le (div_pos hs hE) hlo
  have hm1 : ‖M.M1x k x‖ ≤ C1bar μ Q := hZ.m1_le' k hk _ (M.tau_mem_Icc hx)
  have hν : nu M.q x ≤ Nbar Q := hZ.nu_le x
  have hν0 := M.nu_pos x
  have hq1 : |M.q1 x / (4 * (1 + M.q x))| ≤ Q / (4 * μ) := by
    have h1 := hZ.b1 x hx
    have h2 := hZ.lb x
    rw [abs_div, abs_of_pos (by linarith [M.one_add_q_pos x] : (0:ℝ) < 4 * (1 + M.q x))]
    exact div_le_div₀ hZ.hQ h1 (by positivity) (by linarith)
  unfold Yp Hbar
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]
    rw [div_le_iff₀ hlo']
    calc nu M.q x * ‖M.M1x k x‖ ≤ Nbar Q * C1bar μ Q := mul_le_mul hν hm1 (norm_nonneg _) (Nbar_pos hZ.hQ).le
      _ = Nbar Q * C1bar μ Q * Real.sqrt (Ebar μ Q) / Real.sqrt (Real.sqrt μ) *
          (Real.sqrt (Real.sqrt μ) / Real.sqrt (Ebar μ Q)) := by field_simp
      _ ≤ _ := by
          gcongr
          have := (norm_nonneg _).trans hm1
          have := Nbar_pos hZ.hQ
          positivity
  · rw [Complex.norm_real, Real.norm_eq_abs]; exact hq1

/-- **lem:H (i)**: `|p - ν| ≤ H/|k|` on `[0,1]` -/
theorem imp_sub_nu_le {μ Q : ℝ} (hZ : M.InZ μ Q) {k : ℝ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖imp M.q k x - nu M.q x‖ ≤ Hbar μ Q / |k| := by
  rw [M.imp_eq hk, add_sub_cancel_left, norm_div, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  exact div_le_div_of_nonneg_right (M.Yp_le hZ hk hx) (abs_nonneg _)

/-- Riccati in terms of `Y`: `p' = -Y (2ν + Y/(ik))` -/
lemma imp_deriv_eq {k : ℝ} (hk : k ≠ 0) (x : ℝ) :
    I * k * (1 + M.q x) - I * k * imp M.q k x ^ 2 =
      -(M.Yp k x * (2 * (nu M.q x : ℂ) + M.Yp k x / (I * k))) := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hν : ((nu M.q x : ℝ) : ℂ) ^ 2 = 1 + (M.q x : ℂ) := by
    have := M.w_pow4 x
    rw [M.nu_eq_w2]; push_cast; rw [← pow_mul]; exact_mod_cast this
  rw [M.imp_eq hk]
  field_simp
  linear_combination (-(I ^ 2 * k ^ 2)) * hν

/-- `|m'(τ)| ≤ (A Cm + C₂)/(2|k|)` -/
lemma M1x_le {μ Q : ℝ} (hZ : M.InZ μ Q) {k : ℝ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖M.M1x k x‖ ≤ (Abar μ Q * Cmbar μ Q + C2bar μ Q) / (2 * |k|) := by
  have hs := M.tau_mem_Icc hx
  have h2 := hZ.m2_le' k hk _ hs
  have hF : ‖M.Fx k (M.tau x)‖ ≤ Abar μ Q * Cmbar μ Q := by
    simp only [Fx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hZ.VxX_le _ hs) (hZ.mfun_le k hk _ hs) (norm_nonneg _) hZ.Abar_nonneg
  have hkp : 0 < |k| := abs_pos.2 hk
  rw [le_div_iff₀ (by positivity)]
  have : ‖2 * I * (k:ℂ) * M.m1 k (M.tau x)‖ = ‖M.M1x k x‖ * (2 * |k|) := by
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, M1x]
    rw [show ‖(2:ℂ)‖ = 2 by simp]; ring
  rw [← this]
  calc ‖2 * I * (k:ℂ) * M.m1 k (M.tau x)‖
      = ‖M.Fx k (M.tau x) - (M.Fx k (M.tau x) - 2 * I * k * M.m1 k (M.tau x))‖ := by ring_nf
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hF h2)

/-- the constant of lem:H (ii) -/
noncomputable def H1bar (μ Q : ℝ) : ℝ :=
  Nbar Q ^ 2 * (Abar μ Q * Cmbar μ Q + C2bar μ Q) * Real.sqrt (Ebar μ Q) / Real.sqrt (Real.sqrt μ)
    + Hbar μ Q ^ 2

/-- **lem:H (ii)**: `|p' - ν'| ≤ H₁/|k|` on `[0,1]` -/
theorem imp_deriv_sub_le {μ Q : ℝ} (hZ : M.InZ μ Q) {k : ℝ} (hk : k ≠ 0) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) :
    ‖(I * k * (1 + M.q x) - I * k * imp M.q k x ^ 2) - nu' M.q M.q1 x‖ ≤ H1bar μ Q / |k| := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hkp : 0 < |k| := abs_pos.2 hk
  have hM := M.Mx_ne hk x
  have hν0 := M.nu_pos x
  have hνc : ((nu M.q x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hν0.ne'
  have hν : ((nu M.q x : ℝ) : ℂ) ^ 2 = 1 + (M.q x : ℂ) := by
    have := M.w_pow4 x
    rw [M.nu_eq_w2]; push_cast; rw [← pow_mul]; exact_mod_cast this
  have hp : (1 + (M.q x : ℂ)) ≠ 0 := by rw [← hν]; exact pow_ne_zero _ hνc
  have key : (I * k * (1 + M.q x) - I * k * imp M.q k x ^ 2) - (nu' M.q M.q1 x : ℂ) =
      -(2 * (nu M.q x : ℂ) ^ 2 * M.M1x k x / M.Mx k x) - M.Yp k x ^ 2 / (I * k) := by
    rw [M.imp_deriv_eq hk]
    simp only [Yp, nu']
    push_cast
    rw [← hν]
    field_simp
    ring
  rw [key]
  have hlo := M.Mx_ge hZ hk hx
  have hE : 0 < Real.sqrt (Ebar μ Q) := Real.sqrt_pos.2 (by unfold Ebar; positivity)
  have hs : 0 < Real.sqrt (Real.sqrt μ) := Real.sqrt_pos.2 (Real.sqrt_pos.2 hZ.hμ)
  have hlo' : 0 < ‖M.Mx k x‖ := lt_of_lt_of_le (div_pos hs hE) hlo
  have hm1 := M.M1x_le hZ hk hx
  have hY := M.Yp_le hZ hk hx
  have hN := hZ.nu_le x
  have hCm0 : 0 ≤ Cmbar μ Q := by
    unfold Cmbar; have := Nbar_pos hZ.hQ; have := hZ.Abar_nonneg; positivity
  have hC : 0 ≤ Abar μ Q * Cmbar μ Q + C2bar μ Q := add_nonneg (mul_nonneg hZ.Abar_nonneg hCm0)
    (by unfold C2bar; have := C3bar_nonneg hZ; have := Nbar_pos hZ.hQ; have := hZ.Abar_nonneg; positivity)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hν0, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, show ‖(2:ℂ)‖ = 2 by simp]
  unfold H1bar
  rw [add_div]
  refine add_le_add ?_ ?_
  · rw [div_le_iff₀ hlo']
    calc 2 * nu M.q x ^ 2 * ‖M.M1x k x‖
        ≤ 2 * Nbar Q ^ 2 * ((Abar μ Q * Cmbar μ Q + C2bar μ Q) / (2 * |k|)) := by gcongr
      _ = Nbar Q ^ 2 * (Abar μ Q * Cmbar μ Q + C2bar μ Q) * Real.sqrt (Ebar μ Q) /
            Real.sqrt (Real.sqrt μ) / |k| * (Real.sqrt (Real.sqrt μ) / Real.sqrt (Ebar μ Q)) := by
          field_simp
      _ ≤ _ := by gcongr
  · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hY 2) (abs_nonneg _)

/-- `Re p = 1/|φ₊|²` (flux identity) -/
lemma imp_re {k : ℝ} (hk : k ≠ 0) (x : ℝ) : (imp M.q k x).re = 1 / ‖jost M.q k x‖ ^ 2 := by
  have hφ := jost_ne_zero M.hμ0 M.hd M.hc1 M.h0 M.hμ hk x
  have hfl := jost_flux M.hμ0 M.hd M.hc1 M.h0 M.hμ k x
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hn : (‖jost M.q k x‖ : ℂ) ^ 2 = (starRingEnd ℂ) (jost M.q k x) * jost M.q k x := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have hn0 : ‖jost M.q k x‖ ≠ 0 := norm_ne_zero_iff.2 hφ
  have : imp M.q k x = ((starRingEnd ℂ) (jost M.q k x) * jost' M.q k x) / (I * k) /
      ((‖jost M.q k x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; rw [hn]; simp only [imp]
    have hc : (starRingEnd ℂ) (jost M.q k x) ≠ 0 := by simpa using hφ
    field_simp
  rw [this]
  set z := (starRingEnd ℂ) (jost M.q k x) * jost' M.q k x
  rw [Complex.div_ofReal_re]
  have : (z / (I * k)).re = z.im / k := by
    rw [show z / (I * k) = (-I) * z / k by field_simp; ring_nf; rw [Complex.I_sq]; ring]
    rw [Complex.div_ofReal_re]; simp
  rw [this, hfl, div_self hk]

lemma jost_le {μ Q : ℝ} (hZ : M.InZ μ Q) {k : ℝ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖jost M.q k x‖ ≤ Real.sqrt (Ebar μ Q / μ) :=
  (lem_basic (M.withMu hZ).hμ0 (M.withMu hZ).hd (M.withMu hZ).hc1 (M.withMu hZ).h0
    (M.withMu hZ).hμ hZ.withMu.B_le hk hx).2.1

lemma jost_ge {μ Q : ℝ} (hZ : M.InZ μ Q) {k : ℝ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    1 / Real.sqrt (Ebar μ Q) ≤ ‖jost M.q k x‖ :=
  (lem_basic M.hμ0 M.hd M.hc1 M.h0 M.hμ hZ.B_le hk hx).2.2

/-- `Re p ≥ μ/E` on `[0,1]` -/
lemma imp_re_ge {μ Q : ℝ} (hZ : M.InZ μ Q) {k : ℝ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    μ / Ebar μ Q ≤ (imp M.q k x).re := by
  rw [M.imp_re hk]
  have hφ := jost_ne_zero M.hμ0 M.hd M.hc1 M.h0 M.hμ hk x
  have h1 := M.jost_le hZ hk hx
  have hE : 0 < Ebar μ Q := by unfold Ebar; positivity
  have hμ := hZ.hμ
  have h2 : ‖jost M.q k x‖ ^ 2 ≤ Ebar μ Q / μ := by
    calc ‖jost M.q k x‖ ^ 2 ≤ Real.sqrt (Ebar μ Q / μ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = _ := Real.sq_sqrt (by positivity)
  have h3 : 0 < ‖jost M.q k x‖ ^ 2 := by positivity
  rw [div_le_div_iff₀ hE h3]
  calc μ * ‖jost M.q k x‖ ^ 2 ≤ μ * (Ebar μ Q / μ) := by gcongr
    _ = 1 * Ebar μ Q := by field_simp

end Med

end PaperVerify.RLM
