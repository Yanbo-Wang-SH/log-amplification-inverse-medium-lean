import PaperVerify.ChenUHP

/-!
# Chen's Proposition 2.1 (a)–(c) on the real axis, uniformly over `InZ μ Q`

For `p₊ = χ/(iψ)` (equal to the impedance `φ₊'/(ikφ₊)` for `k ≠ 0`) and real `k`:
* (a) `|p₊| ≤ E`, `Re p₊ ≥ μ/E` (`E = 2e^{Q/μ}`, energy estimates);
* (b) `|exp(2ik∫ₜˣ p₊)| ≤ E²/μ` (it equals `(ψ(x)/ψ(t))²`) and `|ik(1+q) - ikp₊²| ≤ H(ν̄ + E)`;
* (c) `|p₊ - (ν + iq'/(4(1+q)k))| ≤ c₃/k²` for `|k| ≥ 1`.
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory
open PaperVerify.RLM
open scoped ComplexConjugate

namespace PaperVerify.Chen

@[simp] lemma psi_k0 (q : ℝ → ℝ) (x : ℝ) : psi q 0 x = 1 := by
  rw [psi, tsum_eq_single 0 fun j hj => by simp [hj]]; simp

@[simp] lemma chi_k0 (q : ℝ → ℝ) (x : ℝ) : chi q 0 x = I := by
  rw [chi, tsum_eq_single 0 fun j hj => by simp [hj]]; simp

@[simp] lemma pz_k0 (q : ℝ → ℝ) (x : ℝ) : pz q 0 x = 1 := by simp [pz]

/-- `exp(ik∫ₜˣ p₊) = ψ(x)/ψ(t)` on `[0,1]` -/
theorem exp_int_pz {q : ℝ → ℝ} {N : ℝ} (hq : Continuous q) (hN : 1 ≤ N) (hqN : ∀ t, |1 + q t| ≤ N)
    {k : ℂ} (hψ : ∀ x ∈ Icc (0:ℝ) 1, psi q k x ≠ 0) {t x : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) :
    cexp (I * k * ∫ τ in t..x, pz q k τ) = psi q k x / psi q k t := by
  have h01 : (0:ℝ) ≤ 1 := zero_le_one
  have hpc : ContinuousOn (pz q k) (Icc 0 1) :=
    (continuousOn_chi_x hq hN hqN k).div (continuousOn_const.mul (continuousOn_psi_x hq hN hqN k))
      fun x hx => mul_ne_zero I_ne_zero (hψ x hx)
  set pe : ℝ → ℂ := fun y => pz q k (projIcc 0 1 h01 y)
  have hpe : Continuous pe := hpc.comp_continuous continuous_projIcc.subtype_val
    fun y => (projIcc 0 1 h01 y).2
  have hpeq : ∀ y ∈ Icc (0:ℝ) 1, pe y = pz q k y := fun y hy => by simp [pe, projIcc_of_mem h01 hy]
  have hint : ∀ y ∈ Icc (0:ℝ) 1, ∫ τ in t..y, pe τ = ∫ τ in t..y, pz q k τ := fun y hy =>
    integral_congr fun τ hτ => hpeq τ (by
      rcases le_total t y with h | h
      · rw [uIcc_of_le h] at hτ; exact ⟨ht.1.trans hτ.1, hτ.2.trans hy.2⟩
      · rw [uIcc_of_ge h] at hτ; exact ⟨hy.1.trans hτ.1, hτ.2.trans ht.2⟩)
  set F : ℝ → ℂ := fun y => psi q k y * cexp (-(I * k * ∫ τ in t..y, pe τ))
  have hΛ : ∀ y, HasDerivAt (fun y => ∫ τ in t..y, pe τ) (pe y) y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (hpe.intervalIntegrable _ _)
      hpe.aestronglyMeasurable.stronglyMeasurableAtFilter hpe.continuousAt
  have hF : ∀ y ∈ Ico (0:ℝ) 1, HasDerivWithinAt F 0 (Ici y) y := fun y hy => by
    have h1 := hasDerivAt_psi hq hN hqN k hy.2
    have h2 := (((hΛ y).const_mul (I * k)).neg).cexp
    have := h1.mul h2
    refine (this.congr_deriv ?_).hasDerivWithinAt
    rw [hpeq y (Ico_subset_Icc_self hy), pz]
    have := hψ y (Ico_subset_Icc_self hy)
    field_simp
    ring
  have hFc : ContinuousOn F (Icc 0 1) :=
    (continuousOn_psi_x hq hN hqN k).mul (Continuous.continuousOn (by
      exact (continuous_iff_continuousAt.2 fun y => (hΛ y).continuousAt).const_mul _ |>.neg.cexp))
  have hconst := constant_of_has_deriv_right_zero hFc hF
  have hFx := hconst x hx
  have hFt := hconst t ht
  rw [← hFt] at hFx
  simp only [F, intervalIntegral.integral_same, mul_zero, neg_zero, Complex.exp_zero, mul_one] at hFx
  rw [← hint x hx]
  rw [eq_div_iff (hψ t ht), ← hFx, mul_comm, mul_assoc, ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero, mul_one]

section real

variable {M : Med} {μ Q : ℝ} (hZ : M.InZ μ Q)
include hZ

lemma hq0' : ∀ t, t ∉ Ioo (0:ℝ) 1 → M.q t = 0 := M.h0

/-- `|ψ(x,k)| = |φ₊(x,k)|` for real `k` -/
lemma norm_psi_eq {k : ℝ} {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : ‖psi M.q k x‖ = ‖jost M.q k x‖ := by
  rw [(jost_eq_psi M.qc M.h0 (UHP.hN hZ) (UHP.hqN hZ) k hx).1, norm_mul]
  rw [show I * (k : ℂ) = ((k : ℝ) : ℂ) * I by ring, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma psi_bounds {k : ℝ} {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    1 / Real.sqrt (Med.Ebar μ Q) ≤ ‖psi M.q k x‖ ∧ ‖psi M.q k x‖ ≤ Real.sqrt (Med.Ebar μ Q / μ) := by
  rcases eq_or_ne k 0 with rfl | hk
  · have hE : 2 ≤ Med.Ebar μ Q := by
      unfold Med.Ebar; have := Real.one_le_exp (div_nonneg hZ.hQ hZ.hμ.le); linarith
    have hμ1 : μ ≤ 1 := by have := hZ.lb 0; rw [M.h0 0 (by simp)] at this; linarith
    simp only [Complex.ofReal_zero, psi_k0, norm_one]
    constructor
    · rw [div_le_one (Real.sqrt_pos.2 (by linarith))]
      exact Real.one_le_sqrt.2 (by linarith)
    · exact Real.one_le_sqrt.2 (by rw [le_div_iff₀ hZ.hμ]; linarith)
  · rw [norm_psi_eq hZ hx]
    exact ⟨M.jost_ge hZ hk hx, M.jost_le hZ hk hx⟩

/-- **Proposition 2.1 (a)** for `p₊`, real `k` -/
theorem pz_bound_real (k : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖pz M.q k x‖ ≤ Med.Ebar μ Q ∧ μ / Med.Ebar μ Q ≤ (pz M.q k x).re := by
  have hEp : 0 < Med.Ebar μ Q := by unfold Med.Ebar; positivity
  rcases eq_or_ne k 0 with rfl | hk
  · have hE : 2 ≤ Med.Ebar μ Q := by
      unfold Med.Ebar; have := Real.one_le_exp (div_nonneg hZ.hQ hZ.hμ.le); linarith
    have hμ1 : μ ≤ 1 := by have := hZ.lb 0; rw [M.h0 0 (by simp)] at this; linarith
    simp only [Complex.ofReal_zero, pz_k0, norm_one, Complex.one_re]
    exact ⟨by linarith, by rw [div_le_one hEp]; linarith⟩
  · rw [← imp_eq_pz M.qc M.h0 (UHP.hN hZ) (UHP.hqN hZ) hk hx]
    refine ⟨?_, M.imp_re_ge hZ hk hx⟩
    obtain ⟨h1, -, h3⟩ := lem_basic M.hμ0 M.hd M.hc1 M.h0 M.hμ hZ.B_le hk hx
    have hφ := jost_ne_zero M.hμ0 M.hd M.hc1 M.h0 M.hμ hk x
    have hkp : 0 < |k| := abs_pos.2 hk
    have hs : 0 < Real.sqrt (2 * Real.exp (Q / μ)) := Real.sqrt_pos.2 (by positivity)
    rw [imp, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, div_le_iff₀ (by positivity)]
    have hE : Med.Ebar μ Q = Real.sqrt (2 * Real.exp (Q / μ)) * Real.sqrt (2 * Real.exp (Q / μ)) := by
      rw [Real.mul_self_sqrt (by positivity)]; rfl
    calc ‖jost' M.q k x‖ ≤ Real.sqrt (2 * Real.exp (Q / μ)) * |k| := h1
      _ = Med.Ebar μ Q * (|k| * (1 / Real.sqrt (2 * Real.exp (Q / μ)))) := by rw [hE]; field_simp
      _ ≤ Med.Ebar μ Q * (|k| * ‖jost M.q k x‖) := by gcongr

/-- **Proposition 2.1 (b)**, first part: `|exp(2ik∫ₜˣ p₊)| ≤ E²/μ` -/
theorem osc_bound_real (k : ℝ) {t x : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    ‖cexp (2 * I * k * ∫ τ in t..x, pz M.q k τ)‖ ≤ Med.Ebar μ Q ^ 2 / μ := by
  have hψ : ∀ x ∈ Icc (0:ℝ) 1, psi M.q k x ≠ 0 := fun x hx =>
    psi_ne_zero M.qc (UHP.hN hZ) (UHP.hqN hZ) (UHP.hpos hZ) (by simp) hx
  have he := exp_int_pz M.qc (UHP.hN hZ) (UHP.hqN hZ) hψ ht hx
  have e : cexp (2 * I * k * ∫ τ in t..x, pz M.q k τ) = (cexp (I * k * ∫ τ in t..x, pz M.q k τ)) ^ 2 := by
    rw [← Complex.exp_nat_mul]; ring_nf
  rw [e, he, norm_pow, norm_div]
  obtain ⟨hx1, hx2⟩ := psi_bounds hZ (k := k) hx
  obtain ⟨ht1, ht2⟩ := psi_bounds hZ (k := k) ht
  have hEp : 0 < Med.Ebar μ Q := by unfold Med.Ebar; positivity
  have hs : 0 < 1 / Real.sqrt (Med.Ebar μ Q) := by positivity
  have hpt : 0 < ‖psi M.q k t‖ := lt_of_lt_of_le hs ht1
  have hq : ‖psi M.q k x‖ / ‖psi M.q k t‖ ≤ Real.sqrt (Med.Ebar μ Q / μ) / (1 / Real.sqrt (Med.Ebar μ Q)) :=
    div_le_div₀ (by positivity) hx2 hs ht1
  calc (‖psi M.q k x‖ / ‖psi M.q k t‖) ^ 2
      ≤ (Real.sqrt (Med.Ebar μ Q / μ) / (1 / Real.sqrt (Med.Ebar μ Q))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hq 2
    _ = Med.Ebar μ Q ^ 2 / μ := by
        rw [div_pow, div_pow, Real.sq_sqrt (by have := hZ.hμ; positivity), one_pow,
          Real.sq_sqrt hEp.le]
        field_simp

/-- **Proposition 2.1 (b)**, second part: `|ik(1+q) - ikp₊²| ≤ H(ν̄ + E)` -/
theorem deriv_bound_real (k : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖I * k * ((1 + M.q x : ℝ) : ℂ) - I * k * pz M.q k x ^ 2‖ ≤
      Med.Hbar μ Q * (Med.Nbar Q + Med.Ebar μ Q) := by
  rcases eq_or_ne k 0 with rfl | hk
  · have : 0 ≤ Med.Hbar μ Q * (Med.Nbar Q + Med.Ebar μ Q) := by
      have hH := (norm_nonneg _).trans (M.imp_sub_nu_le hZ one_ne_zero hx)
      have hH' : 0 ≤ Med.Hbar μ Q := by simpa using hH
      have : 0 ≤ Med.Nbar Q := Real.sqrt_nonneg _
      have : 0 < Med.Ebar μ Q := by unfold Med.Ebar; positivity
      positivity
    simpa using this
  · have h1 := M.imp_sub_nu_le hZ hk hx
    rw [imp_eq_pz M.qc M.h0 (UHP.hN hZ) (UHP.hqN hZ) hk hx] at h1
    have hb := (pz_bound_real hZ k hx).1
    have hsq := nu_sq M.hμ0 M.hd M.hc1 M.h0 M.hμ x
    have e : I * k * ((1 + M.q x : ℝ) : ℂ) - I * k * pz M.q k x ^ 2 =
        -(I * k) * (pz M.q k x - nu M.q x) * (pz M.q k x + nu M.q x) := by
      rw [← hsq]; push_cast; ring
    rw [e, norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    have hkp : 0 < |k| := abs_pos.2 hk
    have hH : 0 ≤ Med.Hbar μ Q := by
      have := (norm_nonneg _).trans h1; rwa [le_div_iff₀ hkp, zero_mul] at this
    have h2 : ‖pz M.q k x + nu M.q x‖ ≤ Med.Nbar Q + Med.Ebar μ Q := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (M.nu_pos x)]
      linarith [hZ.nu_le x]
    calc |k| * ‖pz M.q k x - nu M.q x‖ * ‖pz M.q k x + nu M.q x‖
        ≤ |k| * (Med.Hbar μ Q / |k|) * (Med.Nbar Q + Med.Ebar μ Q) := by gcongr
      _ = _ := by field_simp

/-- the constant of Proposition 2.1 (c) on the real axis -/
noncomputable def c3r (μ Q : ℝ) : ℝ :=
  max (UHP.C3c μ Q) (UHP.K0c μ Q ^ 2 * (Med.Ebar μ Q + Med.Nbar Q + Q / (4 * μ)))

/-- **Proposition 2.1 (c)** for `p₊`, real `k`, `|k| ≥ 1` -/
theorem expansion_real {k : ℝ} (hk1 : 1 ≤ |k|) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖pz M.q k x - ((nu M.q x : ℂ) + I * M.q1 x / (4 * (1 + M.q x) * k))‖ ≤ c3r μ Q / k ^ 2 := by
  have hkp : 0 < |k| := by linarith
  have hk2 : 0 < k ^ 2 := by rw [← sq_abs]; positivity
  rcases le_or_gt (UHP.K0c μ Q) |k| with hK | hK
  · have h := UHP.pz_expansion hZ (k := (k : ℂ)) (by simp) (by rwa [Complex.norm_real, Real.norm_eq_abs]) hx
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
    exact h.trans (div_le_div_of_nonneg_right (le_max_left _ _) hk2.le)
  · have hb := (pz_bound_real hZ k hx).1
    have hq1 : ‖I * (M.q1 x : ℂ) / (4 * (1 + M.q x) * k)‖ ≤ Q / (4 * μ) := by
      have h1q : μ ≤ 1 + M.q x := hZ.lb x
      have : ((4 * (1 + M.q x) * k : ℝ) : ℂ) = 4 * (1 + (M.q x : ℂ)) * k := by push_cast; ring
      rw [← this, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4),
        abs_of_pos (show (0:ℝ) < 1 + M.q x by linarith [hZ.hμ])]
      apply div_le_div₀ hZ.hQ (hZ.b1 x hx) (by have := hZ.hμ; positivity)
      have : μ ≤ (1 + M.q x) * |k| := by nlinarith [hZ.hμ]
      nlinarith
    have hnu : ‖(nu M.q x : ℂ)‖ ≤ Med.Nbar Q := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (M.nu_pos x)]; exact hZ.nu_le x
    have hsum : ‖pz M.q k x - ((nu M.q x : ℂ) + I * M.q1 x / (4 * (1 + M.q x) * k))‖ ≤
        Med.Ebar μ Q + Med.Nbar Q + Q / (4 * μ) :=
      (norm_sub_le _ _).trans (by linarith [norm_add_le (nu M.q x : ℂ) (I * M.q1 x / (4 * (1 + M.q x) * k))])
    have hK2 : k ^ 2 ≤ UHP.K0c μ Q ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ hkp.le hK.le 2
    have hpos : 0 ≤ Med.Ebar μ Q + Med.Nbar Q + Q / (4 * μ) := (norm_nonneg _).trans hsum
    refine hsum.trans ?_
    rw [le_div_iff₀ hk2]
    calc (Med.Ebar μ Q + Med.Nbar Q + Q / (4 * μ)) * k ^ 2
        ≤ (Med.Ebar μ Q + Med.Nbar Q + Q / (4 * μ)) * UHP.K0c μ Q ^ 2 := by gcongr
      _ = UHP.K0c μ Q ^ 2 * (Med.Ebar μ Q + Med.Nbar Q + Q / (4 * μ)) := by ring
      _ ≤ c3r μ Q := le_max_right _ _

end real

end PaperVerify.Chen
