import PaperVerify.ChenTrace

/-!
# The kernel `G(x,t) = ∫_{-a}^{a} ik (e^{-2ik∫ₜˣp₊} + e^{2ik∫ₜˣp₋}) dk` is bounded uniformly in `a`

By `p₊(-k) = conj p₊(k)` the integral equals `∫ ik (e^{2ik∫p₋} - e^{2ik∫p̄₊})`, whose integrand is
`O(|k|^{2-m})` by Proposition 2.1 (d) (Chen's (5.67)–(5.69)).
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory
open PaperVerify.RLM
open scoped ComplexConjugate Real

namespace PaperVerify.Chen

/-- `|e^w - 1| ≤ |w| e^{|w|}` -/
lemma norm_cexp_sub_one_le (w : ℂ) : ‖cexp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
  have hd : ∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun s : ℝ => cexp ((s : ℂ) * w)) (w * cexp ((s : ℂ) * w))
      (Icc 0 1) s := fun s _ => by
    have := ((hasDerivAt_id (s : ℝ)).ofReal_comp.mul_const w).cexp
    exact (this.congr_deriv (by simp; ring)).hasDerivWithinAt
  have hb : ∀ s ∈ Ico (0:ℝ) 1, ‖w * cexp ((s : ℂ) * w)‖ ≤ ‖w‖ * Real.exp ‖w‖ := fun s hs => by
    rw [norm_mul, Complex.norm_exp]
    gcongr
    calc ((s : ℂ) * w).re ≤ ‖(s : ℂ) * w‖ := Complex.re_le_norm _
      _ = s * ‖w‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
      _ ≤ 1 * ‖w‖ := by gcongr; exact hs.2.le
      _ = ‖w‖ := one_mul _
  have := norm_image_sub_le_of_norm_deriv_le_segment' hd hb 1 ⟨zero_le_one, le_rfl⟩
  simpa using this

/-- `pz` extended to `x ∈ ℝ` by projection onto `[0,1]` -/
noncomputable def pzE (q : ℝ → ℝ) (k τ : ℝ) : ℂ := pz q k (projIcc 0 1 zero_le_one τ)

attribute [irreducible] pzE

lemma pzE_eq {q : ℝ → ℝ} (k : ℝ) {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1) : pzE q k τ = pz q k τ := by
  unfold pzE; simp [projIcc_of_mem zero_le_one hτ]

section kern

variable {M : Med} {μ Q : ℝ} (hZ : M.InZ μ Q)
include hZ

lemma continuous_pzE : Continuous fun p : ℝ × ℝ => pzE M.q p.1 p.2 := by
  unfold pzE
  have hψ := continuousOn_psi M.qc (UHP.hN hZ) (UHP.hqN hZ)
  have hχ := continuousOn_chi M.qc (UHP.hN hZ) (UHP.hqN hZ)
  have hmap : Continuous fun p : ℝ × ℝ => ((projIcc 0 1 zero_le_one p.2 : ℝ), ((p.1 : ℝ) : ℂ)) :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)).prodMk
      (continuous_ofReal.comp continuous_fst)
  have hmem : ∀ p : ℝ × ℝ, ((projIcc 0 1 zero_le_one p.2 : ℝ), ((p.1 : ℝ) : ℂ)) ∈ Icc (0:ℝ) 1 ×ˢ univ :=
    fun p => ⟨(projIcc 0 1 zero_le_one p.2).2, trivial⟩
  have h1 := hχ.comp_continuous hmap hmem
  have h2 := hψ.comp_continuous hmap hmem
  exact h1.div (continuous_const.mul h2) fun p => mul_ne_zero I_ne_zero
    (psi_ne_zero M.qc (UHP.hN hZ) (UHP.hqN hZ) (UHP.hpos hZ) (by simp) (projIcc 0 1 zero_le_one p.2).2)

lemma pzE_cont_τ (k : ℝ) : Continuous fun τ => pzE M.q k τ := by
  unfold pzE
  have hψ := continuousOn_psi_x M.qc (UHP.hN hZ) (UHP.hqN hZ) (k : ℂ)
  have hχ := continuousOn_chi_x M.qc (UHP.hN hZ) (UHP.hqN hZ) (k : ℂ)
  have hmap : Continuous fun τ : ℝ => ((projIcc 0 1 zero_le_one τ : ℝ)) :=
    continuous_subtype_val.comp continuous_projIcc
  have hmem : ∀ τ : ℝ, ((projIcc 0 1 zero_le_one τ : ℝ)) ∈ Icc (0:ℝ) 1 := fun τ => (projIcc 0 1 zero_le_one τ).2
  exact (hχ.comp_continuous hmap hmem).div (continuous_const.mul (hψ.comp_continuous hmap hmem)) fun τ =>
    mul_ne_zero I_ne_zero (psi_ne_zero M.qc (UHP.hN hZ) (UHP.hqN hZ) (UHP.hpos hZ) (by simp) (hmem τ))

lemma int_pz_eq {k t x : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    ∫ τ in t..x, pz M.q k τ = ∫ τ in t..x, pzE M.q k τ :=
  integral_congr fun τ hτ => (pzE_eq k (uIcc_subset_Icc ht hx hτ)).symm

lemma int_pm_eq {k t x : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    ∫ τ in t..x, pm M k τ = ∫ τ in t..x, pzE (Med.refl M).q k (1 - τ) :=
  integral_congr fun τ hτ => by
    simp only [pm]; exact (pzE_eq k (mem_refl (uIcc_subset_Icc ht hx hτ))).symm

/-- `∫ₜˣ p₊(-k) = conj ∫ₜˣ p₊(k)` -/
lemma int_pz_neg {k t x : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    ∫ τ in t..x, pz M.q (-(k : ℂ)) τ = conj (∫ τ in t..x, pz M.q k τ) := by
  rw [int_pz_eq hZ ht hx]
  have hc : Continuous fun τ => pzE M.q k τ := pzE_cont_τ hZ k
  rw [conj_int hc]
  refine integral_congr fun τ hτ => ?_
  have hτ' := uIcc_subset_Icc ht hx hτ
  simp only [pzE_eq k hτ']
  exact pz_neg M.qc (UHP.hN hZ) (UHP.hqN hZ) k hτ'

/-- the uniform kernel bound -/
noncomputable def c7 (μ Q K : ℝ) (m : ℕ) : ℝ :=
  4 * (Med.Ebar μ Q ^ 2 / μ) + 4 * (Med.Ebar μ Q ^ 2 / μ) * Decay.Cdec μ Q K m *
    Real.exp (2 * Decay.Cdec μ Q K m)

lemma pzE_refl_cont_τ (k : ℝ) : Continuous fun τ => pzE (Med.refl M).q k (1 - τ) :=
  (pzE_cont_τ hZ.refl k).comp (continuous_const.sub continuous_id)

lemma cont_Jp (t x : ℝ) : Continuous fun k : ℝ => ∫ τ in t..x, pzE M.q k τ :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (continuous_pzE hZ) t x

lemma cont_Jm (t x : ℝ) : Continuous fun k : ℝ => ∫ τ in t..x, pzE (Med.refl M).q k (1 - τ) := by
  have h : Continuous fun p : ℝ × ℝ => pzE (Med.refl M).q p.1 (1 - p.2) :=
    (continuous_pzE hZ.refl).comp (continuous_fst.prodMk (continuous_const.sub continuous_snd))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h t x

variable {K : ℝ} {m : ℕ} (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
include hq hK

/-- the paired integrand -/
lemma g_bound (hm : 4 ≤ m) {t x : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) (k : ℝ) :
    ‖I * k * (cexp (2 * I * k * ∫ τ in t..x, pm M k τ) - cexp (2 * I * k * conj (∫ τ in t..x, pz M.q k τ)))‖ ≤
      if |k| ≤ 1 then 2 * (Med.Ebar μ Q ^ 2 / μ) else
        2 * (Med.Ebar μ Q ^ 2 / μ) * Decay.Cdec μ Q K m * Real.exp (2 * Decay.Cdec μ Q K m) / k ^ 2 := by
  set c1 := Med.Ebar μ Q ^ 2 / μ
  set C := Decay.Cdec μ Q K m
  set Jp := ∫ τ in t..x, pz M.q k τ
  set Jm := ∫ τ in t..x, pm M k τ
  have hA : ‖cexp (2 * I * k * Jm)‖ ≤ c1 := pm_osc_bound_real hZ k ht hx
  have hB : ‖cexp (2 * I * k * conj Jp)‖ ≤ c1 := by
    have e : 2 * I * (k : ℂ) * conj Jp = conj (-(2 * I * k * Jp)) := by
      simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]; ring
    rw [e, Complex.exp_conj, Complex.norm_conj]
    have := osc_bound_real hZ k hx ht
    rwa [intervalIntegral.integral_symm, mul_neg] at this
  have hk0 : ‖(I * (k : ℂ))‖ = |k| := by simp
  split_ifs with hk1
  · rw [norm_mul, hk0]
    have := (norm_sub_le _ _).trans (add_le_add hA hB)
    have hc1 : 0 ≤ c1 := (norm_nonneg _).trans hA
    nlinarith [abs_nonneg k]
  · push_neg at hk1
    have hkp : 0 < |k| := by linarith
    have hC : 0 ≤ C := by
      have := (norm_nonneg _).trans (Decay.chen_d hZ hq hK (by omega) (k := 1) (by simp) hx)
      simpa using this
    -- `|Jm - conj Jp| ≤ C/|k|^m`
    have hdiff : ‖Jm - conj Jp‖ ≤ C / |k| ^ m := by
      have hcj : conj Jp = ∫ τ in t..x, conj (pzE M.q k τ) := by
        simp only [Jp]; rw [int_pz_eq hZ ht hx, conj_int (pzE_cont_τ hZ k)]
      have hJm : Jm = ∫ τ in t..x, pzE (Med.refl M).q k (1 - τ) := int_pm_eq hZ ht hx
      have hc1 : Continuous fun τ => pzE (Med.refl M).q k (1 - τ) := pzE_refl_cont_τ hZ k
      have hc2 : Continuous fun τ => conj (pzE M.q k τ) := Complex.continuous_conj.comp (pzE_cont_τ hZ k)
      rw [hcj, hJm, ← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
      have hb : ∀ τ ∈ Set.uIoc t x, ‖pzE (Med.refl M).q k (1 - τ) - conj (pzE M.q k τ)‖ ≤ C / |k| ^ m := by
        intro τ hτ
        have hτ' : τ ∈ Icc (0:ℝ) 1 := uIcc_subset_Icc ht hx (uIoc_subset_uIcc hτ)
        rw [pzE_eq k hτ', pzE_eq k (mem_refl hτ'), ← norm_neg, neg_sub]
        exact Decay.chen_d hZ hq hK (by omega) hk1.le hτ'
      refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
      have : |x - t| ≤ 1 := abs_le.2 ⟨by linarith [hx.1, ht.2], by linarith [hx.2, ht.1]⟩
      have : 0 ≤ C / |k| ^ m := by positivity
      nlinarith
    -- the product estimate
    have hfact : cexp (2 * I * k * Jm) - cexp (2 * I * k * conj Jp) =
        cexp (2 * I * k * conj Jp) * (cexp (2 * I * k * (Jm - conj Jp)) - 1) := by
      rw [mul_sub, ← Complex.exp_add]; ring_nf
    have hw : ‖2 * I * (k : ℂ) * (Jm - conj Jp)‖ ≤ 2 * C * |k| ^ (1 - (m:ℤ)) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, mul_one]
      have : |k| * (C / |k| ^ m) = C * |k| ^ (1 - (m:ℤ)) := by
        rw [zpow_sub₀ hkp.ne', zpow_one, zpow_natCast]; ring
      calc 2 * |k| * ‖Jm - conj Jp‖ ≤ 2 * |k| * (C / |k| ^ m) := by gcongr
        _ = 2 * C * |k| ^ (1 - (m:ℤ)) := by rw [mul_assoc, this]; ring
    have hzp : |k| ^ (1 - (m:ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by omega)
    have hw2 : ‖2 * I * (k : ℂ) * (Jm - conj Jp)‖ ≤ 2 * C := by nlinarith
    rw [hfact, norm_mul, hk0, norm_mul]
    have he := (norm_cexp_sub_one_le (2 * I * k * (Jm - conj Jp))).trans
      (mul_le_mul hw (Real.exp_le_exp.2 hw2) (Real.exp_pos _).le (by positivity))
    have hc1 : 0 ≤ c1 := (norm_nonneg _).trans hA
    have hk2 : |k| * |k| ^ (1 - (m:ℤ)) ≤ 1 / k ^ 2 := by
      rw [show |k| * |k| ^ (1 - (m:ℤ)) = |k| ^ (2 - (m:ℤ)) by
        rw [show (2 - (m:ℤ)) = 1 + (1 - (m:ℤ)) by ring, zpow_add₀ hkp.ne', zpow_one]]
      rw [one_div, ← sq_abs, ← zpow_natCast, ← zpow_neg]
      exact zpow_le_zpow_right₀ hk1.le (by push_cast; omega)
    calc |k| * (‖cexp (2 * I * k * conj Jp)‖ * ‖cexp (2 * I * k * (Jm - conj Jp)) - 1‖)
        ≤ |k| * (c1 * (2 * C * |k| ^ (1 - (m:ℤ)) * Real.exp (2 * C))) := by gcongr
      _ = 2 * c1 * C * Real.exp (2 * C) * (|k| * |k| ^ (1 - (m:ℤ))) := by ring
      _ ≤ 2 * c1 * C * Real.exp (2 * C) * (1 / k ^ 2) := by gcongr
      _ = _ := by ring

omit hq hK in
lemma cont_JP {t x : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    Continuous fun k : ℝ => ∫ τ in t..x, pz M.q k τ :=
  (cont_Jp hZ t x).congr fun k => (int_pz_eq hZ ht hx).symm

omit hq hK in
lemma cont_JM {t x : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    Continuous fun k : ℝ => ∫ τ in t..x, pm M k τ :=
  (cont_Jm hZ t x).congr fun k => (int_pm_eq hZ ht hx).symm

omit hZ hq hK in
/-- the paired integrand as a function -/
noncomputable def gK (M : Med) (t x k : ℝ) : ℂ :=
  I * k * (cexp (2 * I * k * ∫ τ in t..x, pm M k τ) - cexp (2 * I * k * conj (∫ τ in t..x, pz M.q k τ)))

omit hq hK in
lemma cont_gK {t x : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) : Continuous (gK M t x) :=
  (continuous_const.mul continuous_ofReal).mul (((continuous_const.mul continuous_ofReal).mul
    (cont_JM hZ ht hx)).cexp.sub ((continuous_const.mul continuous_ofReal).mul
      (Complex.continuous_conj.comp (cont_JP hZ ht hx))).cexp)

/-- **the kernel bound** (Chen's (5.69)) -/
theorem kernel_bound (hm : 4 ≤ m) {a : ℝ} (ha : 1 ≤ a) {t x : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) :
    ‖∫ k in (-a)..a, I * k * (cexp (-(2 * I * k * ∫ τ in t..x, pz M.q k τ)) +
      cexp (2 * I * k * ∫ τ in t..x, pm M k τ))‖ ≤ c7 μ Q K m := by
  have hJp := cont_JP hZ ht hx
  have hJm := cont_JM hZ ht hx
  have hpc : Continuous fun k : ℝ => I * (k : ℂ) * cexp (-(2 * I * k * ∫ τ in t..x, pz M.q k τ)) :=
    (continuous_const.mul continuous_ofReal).mul ((continuous_const.mul continuous_ofReal).mul hJp).neg.cexp
  have hpc' : Continuous fun k : ℝ => -(I * (k : ℂ) * cexp (2 * I * k * conj (∫ τ in t..x, pz M.q k τ))) :=
    ((continuous_const.mul continuous_ofReal).mul ((continuous_const.mul continuous_ofReal).mul
      (Complex.continuous_conj.comp hJp)).cexp).neg
  have hmc : Continuous fun k : ℝ => I * (k : ℂ) * cexp (2 * I * k * ∫ τ in t..x, pm M k τ) :=
    (continuous_const.mul continuous_ofReal).mul ((continuous_const.mul continuous_ofReal).mul hJm).cexp
  have hgc := cont_gK hZ ht hx
  -- rewrite as `∫ g`
  have e1 : ∫ k in (-a)..a, I * (k : ℂ) * cexp (-(2 * I * k * ∫ τ in t..x, pz M.q k τ)) =
      ∫ k in (-a)..a, -(I * (k : ℂ) * cexp (2 * I * k * conj (∫ τ in t..x, pz M.q k τ))) := by
    have h := intervalIntegral.integral_comp_neg (a := -a) (b := a)
      (fun k : ℝ => I * (k : ℂ) * cexp (-(2 * I * k * ∫ τ in t..x, pz M.q k τ)))
    simp only [neg_neg] at h
    rw [← h]
    refine integral_congr fun k _ => ?_
    have : ∫ τ in t..x, pz M.q (-(k : ℂ)) τ = conj (∫ τ in t..x, pz M.q k τ) := int_pz_neg hZ ht hx
    simp only [Complex.ofReal_neg, this]; ring_nf
  have e : ∫ k in (-a)..a, I * k * (cexp (-(2 * I * k * ∫ τ in t..x, pz M.q k τ)) +
      cexp (2 * I * k * ∫ τ in t..x, pm M k τ)) = ∫ k in (-a)..a, gK M t x k := by
    have : ∫ k in (-a)..a, I * k * (cexp (-(2 * I * k * ∫ τ in t..x, pz M.q k τ)) +
        cexp (2 * I * k * ∫ τ in t..x, pm M k τ)) =
        (∫ k in (-a)..a, I * (k : ℂ) * cexp (-(2 * I * k * ∫ τ in t..x, pz M.q k τ))) +
          ∫ k in (-a)..a, I * (k : ℂ) * cexp (2 * I * k * ∫ τ in t..x, pm M k τ) := by
      rw [← intervalIntegral.integral_add (hpc.intervalIntegrable _ _) (hmc.intervalIntegrable _ _)]
      congr 1; funext k; ring
    rw [this, e1, ← intervalIntegral.integral_add (hpc'.intervalIntegrable _ _) (hmc.intervalIntegrable _ _)]
    congr 1; funext k; simp only [gK]; ring
  rw [e]
  -- split at `±1`
  have hint : ∀ u v : ℝ, IntervalIntegrable (gK M t x) volume u v := fun u v => hgc.intervalIntegrable u v
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-a) (-1)) (hint (-1) a),
    ← intervalIntegral.integral_add_adjacent_intervals (hint (-1) 1) (hint 1 a)]
  set C := Decay.Cdec μ Q K m
  set c1 := Med.Ebar μ Q ^ 2 / μ
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (Decay.chen_d hZ hq hK (by omega) (k := 1) (by simp) hx)
    simpa using this
  have hc1 : 0 ≤ c1 := by
    have := hZ.hμ; positivity
  set C' := 2 * c1 * C * Real.exp (2 * C)
  have hgb : ∀ k, ‖gK M t x k‖ ≤ if |k| ≤ 1 then 2 * c1 else C' / k ^ 2 := fun k => g_bound hZ hq hK hm ht hx k
  have hmid : ‖∫ k in (-1:ℝ)..1, gK M t x k‖ ≤ 2 * c1 * |1 - (-1:ℝ)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun k hk => by
      have hk1 : |k| ≤ 1 := by
        rw [uIoc_of_le (by norm_num)] at hk; exact abs_le.2 ⟨hk.1.le, hk.2⟩
      have := hgb k; rw [if_pos hk1] at this; exact this
  have htail : ∀ k, 1 < |k| → ‖gK M t x k‖ ≤ C' * (k ^ 2)⁻¹ := fun k hk => by
    have := hgb k; rw [if_neg (not_le.2 hk), div_eq_mul_inv] at this; exact this
  have hcont : ContinuousOn (fun k : ℝ => C' * (k ^ 2)⁻¹) (uIcc 1 a) := by
    rw [uIcc_of_le ha]
    exact continuousOn_const.mul ((continuous_pow 2).continuousOn.inv₀ fun k hk =>
      pow_ne_zero 2 (by linarith [hk.1]))
  have hC' : 0 ≤ C' := by positivity
  have hfin : C' * ∫ k in (1:ℝ)..a, (k ^ 2)⁻¹ ≤ C' := by
    have := int_inv_sq_le one_pos ha
    calc C' * ∫ k in (1:ℝ)..a, (k ^ 2)⁻¹ ≤ C' * (1 / 1) := mul_le_mul_of_nonneg_left this hC'
      _ = C' := by ring
  have hright : ‖∫ k in (1:ℝ)..a, gK M t x k‖ ≤ C' := by
    refine (intervalIntegral.norm_integral_le_of_norm_le ha (Filter.Eventually.of_forall fun k hk =>
      htail k (by rw [abs_of_pos (by linarith [hk.1])]; exact hk.1)) hcont.intervalIntegrable).trans ?_
    rw [intervalIntegral.integral_const_mul]; exact hfin
  have hleft : ‖∫ k in (-a)..(-1), gK M t x k‖ ≤ C' := by
    have h := intervalIntegral.integral_comp_neg (a := 1) (b := a) (gK M t x)
    rw [← h]
    refine (intervalIntegral.norm_integral_le_of_norm_le ha (Filter.Eventually.of_forall fun k hk => by
      have := htail (-k) (by rw [abs_neg, abs_of_pos (by linarith [hk.1])]; exact hk.1)
      simpa using this) hcont.intervalIntegrable).trans ?_
    rw [intervalIntegral.integral_const_mul]; exact hfin
  calc ‖(∫ k in (-a)..(-1), gK M t x k) + ((∫ k in (-1:ℝ)..1, gK M t x k) + ∫ k in (1:ℝ)..a, gK M t x k)‖
      ≤ C' + (2 * c1 * |1 - (-1:ℝ)| + C') :=
        (norm_add_le _ _).trans (add_le_add hleft ((norm_add_le _ _).trans (add_le_add hmid hright)))
    _ = c7 μ Q K m := by
        simp only [c7, C', c1, C]; norm_num; ring

end kern

end PaperVerify.Chen
