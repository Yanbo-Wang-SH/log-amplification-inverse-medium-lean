import PaperVerify.RLMLsFinal

/-! # paper2: uniform constants over the admissible class

The class `Z` of the paper is a ball in `H^s(0,1)`, `s > 7/2`; by Sobolev embedding its members
satisfy `1 + q ≥ μ` and `|q|, |q'|, |q''|, |q'''| ≤ Q` on `[0,1]`. All constants below depend
only on `(μ, Q)`; this is what thm:ls and thm:rem need (the iteration uses one set of constants
for all iterates). -/

open MeasureTheory Set Filter Topology intervalIntegral Complex
open scoped Real

namespace PaperVerify.RLM

/-- membership in the class with parameters `(μ, Q)` -/
structure Med.InZ (M : Med) (μ Q : ℝ) : Prop where
  hμ : 0 < μ
  hQ : 0 ≤ Q
  lb : ∀ x, μ ≤ 1 + M.q x
  b0 : ∀ x ∈ Icc (0:ℝ) 1, |M.q x| ≤ Q
  b1 : ∀ x ∈ Icc (0:ℝ) 1, |M.q1 x| ≤ Q
  b2 : ∀ x ∈ Icc (0:ℝ) 1, |M.q2 x| ≤ Q
  b3 : ∀ x ∈ Icc (0:ℝ) 1, |M.q3 x| ≤ Q

namespace Med

variable {M : Med} {μ Q : ℝ}

/-- explicit bound for `V` -/
noncomputable def Abar (μ Q : ℝ) : ℝ := Q / (4 * μ ^ 2) + 5 * Q ^ 2 / (16 * μ ^ 3)
/-- explicit bound for `V'` -/
noncomputable def A1bar (μ Q : ℝ) : ℝ := Q / (4 * μ ^ 2) + 9 * Q ^ 2 / (8 * μ ^ 3) + 15 * Q ^ 3 / (16 * μ ^ 4)
/-- explicit bound for `ν` and `T₁` -/
noncomputable def Nbar (Q : ℝ) : ℝ := Real.sqrt (1 + Q)

lemma InZ.Abar_nonneg (h : M.InZ μ Q) : 0 ≤ Abar μ Q := by
  have := h.hμ; have := h.hQ; unfold Abar; positivity

lemma InZ.Vx_le (h : M.InZ μ Q) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : |M.Vx x| ≤ Abar μ Q := by
  have hμ := h.hμ
  have hp := h.lb x
  have hp0 : 0 < 1 + M.q x := lt_of_lt_of_le hμ hp
  have h1 := h.b1 x hx; have h2 := h.b2 x hx
  unfold Vx Abar
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 4 * (1 + M.q x) ^ 2)]
    exact div_le_div₀ h.hQ h2 (by positivity) (by gcongr)
  · rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 16 * (1 + M.q x) ^ 3), abs_mul, abs_pow,
      abs_of_pos (by norm_num : (0:ℝ) < 5)]
    exact div_le_div₀ (by have := h.hQ; positivity) (by gcongr) (by positivity) (by gcongr)

lemma InZ.Vx'_le (h : M.InZ μ Q) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : |M.Vx' x| ≤ A1bar μ Q := by
  have hμ := h.hμ
  have hp := h.lb x
  have hp0 : 0 < 1 + M.q x := lt_of_lt_of_le hμ hp
  have h1 := h.b1 x hx; have h2 := h.b2 x hx; have h3 := h.b3 x hx
  have hQ := h.hQ
  unfold Vx' A1bar
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 4 * (1 + M.q x) ^ 2)]
    exact div_le_div₀ hQ h3 (by positivity) (by gcongr)
  · rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 8 * (1 + M.q x) ^ 3), abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 9)]
    refine div_le_div₀ (by positivity) ?_ (by positivity) (by gcongr)
    rw [sq, ← mul_assoc]; gcongr
  · rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 16 * (1 + M.q x) ^ 4), abs_mul, abs_pow,
      abs_of_pos (by norm_num : (0:ℝ) < 15)]
    exact div_le_div₀ (by positivity) (by gcongr) (by positivity) (by gcongr)

lemma InZ.nu_le (h : M.InZ μ Q) (x : ℝ) : nu M.q x ≤ Nbar Q := by
  unfold nu Nbar
  apply Real.sqrt_le_sqrt
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · linarith [(abs_le.1 (h.b0 x hx)).2]
  · have : x ∉ Ioo (0:ℝ) 1 := fun h' => hx (Ioo_subset_Icc_self h')
    rw [M.h0 x this]; linarith [h.hQ]

lemma InZ.nu_ge (h : M.InZ μ Q) (x : ℝ) : Real.sqrt μ ≤ nu M.q x :=
  Real.sqrt_le_sqrt (h.lb x)

lemma InZ.T1_le (h : M.InZ μ Q) : M.T1 ≤ Nbar Q := by
  have := intervalIntegral.integral_mono_on zero_le_one (M.nu_cont.intervalIntegrable (μ := volume) 0 1)
    (intervalIntegrable_const (c := Nbar Q)) fun x _ => h.nu_le x
  simpa [T1, tau] using this

lemma InZ.B_le (h : M.InZ μ Q) :
    ∫ s in (0:ℝ)..1, 2 * |nu' M.q M.q1 s| / nu M.q s ≤ Q / μ := by
  have hb : ∀ s ∈ Icc (0:ℝ) 1, 2 * |nu' M.q M.q1 s| / nu M.q s ≤ Q / μ := by
    intro s hs
    have hn := M.nu_pos s
    have hsq := nu_sq M.hμ0 M.hd M.hc1 M.h0 M.hμ s
    unfold nu'
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * nu M.q s)]
    have e : 2 * (|M.q1 s| / (2 * nu M.q s)) / nu M.q s = |M.q1 s| / (1 + M.q s) := by
      rw [← hsq]; field_simp
    rw [e]
    exact div_le_div₀ h.hQ (h.b1 s hs) h.hμ (h.lb s)
  have hc : Continuous fun s => 2 * |nu' M.q M.q1 s| / nu M.q s :=
    (continuous_const.mul ((PaperVerify.RLM.continuous_nu' M.hμ0 M.hd M.hc1 M.h0 M.hμ).abs)).div
      M.nu_cont fun s => (M.nu_pos s).ne'
  have := intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable (μ := volume) 0 1)
    (intervalIntegrable_const (c := Q / μ)) hb
  simpa using this

lemma InZ.Vg_le (h : M.InZ μ Q) (s : ℝ) : |M.Vg s| ≤ Abar μ Q := by
  by_cases hs : s ∈ Ioo 0 M.T1
  · rw [Vg, indicator_of_mem hs]; exact h.Vx_le (Ioo_subset_Icc_self (M.X_mem_Ioo hs))
  · rw [Vg, indicator_of_notMem hs, abs_zero]; exact h.Abar_nonneg

end Med

/-- `ls_transformed` with a fixed upper bound `T* ≥ T₁`: `λ₀` depends only on `T*` -/
theorem ls_transformed_unif {Ts Λ : ℝ} (hTs : 0 < Ts) (hΛ : 0 < Λ) :
    ∃ l0 : ℝ, 0 ≤ l0 ∧ l0 < 1 ∧ ∀ T1 : ℝ, 0 < T1 → T1 ≤ Ts →
      ∀ (g : ℝ → ℝ) (L : ℝ → ℝ → ℝ) (ψ2 : ℝ → ℝ → ℂ),
      Continuous g → (∀ τ, τ ∉ Ioo 0 T1 → g τ = 0) → Measurable (Function.uncurry L) →
      (∀ τ θ, |L τ θ| ≤ Λ) → (∀ τ θ, τ ∉ Icc 0 T1 → L τ θ = 0) →
      (∀ τ ∈ Icc 0 T1, ∀ θ, 2 * T1 < θ → L τ θ = 0) →
      (∀ k, ∀ τ ∈ Ioc 0 T1, ψ2 k τ = Complex.exp (2 * Complex.I * k * τ) +
        ∫ θ in Ioc τ (2 * T1), (L τ θ : ℂ) * Complex.exp (2 * Complex.I * k * θ)) →
      ∀ kn Ct : ℝ, 1 ≤ kn →
      (∀ k, kn ≤ k → ‖∫ τ in Ioc 0 T1, (g τ : ℂ) * ψ2 k τ‖ ≤ Ct * k ^ (-2 : ℝ)) →
      (1 - l0) * π * ∫ τ in (0:ℝ)..T1, g τ ^ 2 ≤
        2 * Real.exp (4 * Λ * Ts) * ((∫ k in (1:ℝ)..kn, ‖∫ τ in Ioc 0 T1, (g τ : ℂ) * ψ2 k τ‖ ^ 2)
          + Ct ^ 2 * kn ^ (-3 : ℝ) / 3) := by
  obtain ⟨l0, hl0, hl1, hT⟩ := ls_transformed hTs hΛ
  refine ⟨l0, hl0, hl1, fun T1 hT1 hT1s g L ψ2 hgc hgz hLm hLb hL0 hL2 hsq kn Ct hkn htail => ?_⟩
  set ψ2' : ℝ → ℝ → ℂ := fun k τ => if τ ≤ T1 then ψ2 k τ else Complex.exp (2 * Complex.I * k * τ)
  have hD : ∀ k, ∫ τ in Ioc 0 Ts, (g τ : ℂ) * ψ2' k τ = ∫ τ in Ioc 0 T1, (g τ : ℂ) * ψ2 k τ := by
    intro k
    rw [← setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc_right hT1s) fun τ hτ => ?_]
    · refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
      simp only [ψ2']
      split_ifs with h
      · rfl
      · rw [hgz τ (fun h' => h h'.2.le)]; simp
    · have : τ ∉ Ioo 0 T1 := fun h => hτ.2 ⟨h.1, h.2.le⟩
      simp [hgz τ this]
  have hg2 : ∫ τ in (0:ℝ)..Ts, g τ ^ 2 = ∫ τ in (0:ℝ)..T1, g τ ^ 2 := by
    rw [intervalIntegral.integral_of_le hTs.le, intervalIntegral.integral_of_le hT1.le]
    refine (setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc_right hT1s) fun τ hτ => ?_)
    have : τ ∉ Ioo 0 T1 := fun h => hτ.2 ⟨h.1, h.2.le⟩
    simp [hgz τ this]
  have hsq' : ∀ k, ∀ τ ∈ Ioc 0 Ts, ψ2' k τ = Complex.exp (2 * Complex.I * k * τ) +
      ∫ θ in Ioc τ (2 * Ts), (L τ θ : ℂ) * Complex.exp (2 * Complex.I * k * θ) := by
    intro k τ hτ
    by_cases hτ1 : τ ≤ T1
    · simp only [ψ2', if_pos hτ1]
      rw [hsq k τ ⟨hτ.1, hτ1⟩]
      congr 1
      refine (setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioc
        (Ioc_subset_Ioc_right (by linarith)) fun θ hθ => ?_).symm
      have : 2 * T1 < θ := by
        by_contra hc; exact hθ.2 ⟨hθ.1.1, not_lt.1 hc⟩
      simp [hL2 τ ⟨hτ.1.le, hτ1⟩ θ this]
    · simp only [ψ2', if_neg hτ1]
      have : ∫ θ in Ioc τ (2 * Ts), (L τ θ : ℂ) * Complex.exp (2 * Complex.I * k * θ) = 0 := by
        rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0:ℂ)) fun θ _ => by
          simp [hL0 τ θ fun h => hτ1 h.2]]
        simp
      rw [this, add_zero]
  have h := hT g L ψ2' hgc (fun τ hτ => hgz τ fun h => hτ ⟨h.1, h.2.trans_le hT1s⟩) hLm hLb hsq' kn Ct hkn
    (fun k hk => by rw [hD k]; exact htail k hk)
  simp only [hD, hg2] at h
  exact h

namespace Med

/-- the same medium, with the class parameter `μ` as its lower bound -/
def withMu (M : Med) {μ Q : ℝ} (hZ : M.InZ μ Q) : Med :=
  { M with μ0 := μ, hμ0 := hZ.hμ, hμ := hZ.lb }

lemma Ltr_zero_tau (M : Med) {τ θ : ℝ} (hτ : τ ∉ Icc 0 M.T1) : M.Ltr τ θ = 0 := by
  simp [Ltr, indicator_of_notMem hτ]

lemma Ltr_zero_theta (M : Med) {τ : ℝ} (hτ : τ ∈ Icc 0 M.T1) {θ : ℝ} (hθ : 2 * M.T1 < θ) :
    M.Ltr τ θ = 0 := by
  rw [Ltr, indicator_of_mem hτ]
  unfold PaperVerify.TransOp.Lsq
  refine PaperVerify.TransOp.Lfun_zero (b := 2 * M.T1 - τ) (by linarith [hτ.2]) (fun σ hσ => ?_)
    (Or.inr (by linarith [hτ.1]))
  simp [PaperVerify.TransOp.gK, indicator_of_notMem hσ]

variable (M : Med) in
theorem thm_ls_of_tail_le {Ts Λ l0 N B : ℝ} (hTs : M.T1 ≤ Ts) (hΛ : 0 < Λ)
    (hLb : ∀ τ θ, |M.Ltr τ θ| ≤ Λ) (hl1 : l0 < 1)
    (HT : ∀ T1 : ℝ, 0 < T1 → T1 ≤ Ts →
      ∀ (g : ℝ → ℝ) (L : ℝ → ℝ → ℝ) (ψ2 : ℝ → ℝ → ℂ),
      Continuous g → (∀ τ, τ ∉ Ioo 0 T1 → g τ = 0) → Measurable (Function.uncurry L) →
      (∀ τ θ, |L τ θ| ≤ Λ) → (∀ τ θ, τ ∉ Icc 0 T1 → L τ θ = 0) →
      (∀ τ ∈ Icc 0 T1, ∀ θ, 2 * T1 < θ → L τ θ = 0) →
      (∀ k, ∀ τ ∈ Ioc 0 T1, ψ2 k τ = Complex.exp (2 * Complex.I * k * τ) +
        ∫ θ in Ioc τ (2 * T1), (L τ θ : ℂ) * Complex.exp (2 * Complex.I * k * θ)) →
      ∀ kn Ct : ℝ, 1 ≤ kn →
      (∀ k, kn ≤ k → ‖∫ τ in Ioc 0 T1, (g τ : ℂ) * ψ2 k τ‖ ≤ Ct * k ^ (-2 : ℝ)) →
      (1 - l0) * π * ∫ τ in (0:ℝ)..T1, g τ ^ 2 ≤
        2 * Real.exp (4 * Λ * Ts) * ((∫ k in (1:ℝ)..kn, ‖∫ τ in Ioc 0 T1, (g τ : ℂ) * ψ2 k τ‖ ^ 2)
          + Ct ^ 2 * kn ^ (-3 : ℝ) / 3))
    (hN0 : 0 ≤ N) (hN : ∀ x ∈ Icc (0:ℝ) 1, nu M.q x ≤ N)
    (hB : ∫ s in (0:ℝ)..1, 2 * |nu' M.q M.q1 s| / nu M.q s ≤ B) :
    ∀ h : ℝ → ℝ, Continuous h →
      (∀ t, t ∉ Ioo (0:ℝ) 1 → h t = 0) → ∀ kn Ct : ℝ, 1 ≤ kn →
      (∀ k, kn ≤ k → ‖DF M.q h k‖ ≤ Ct / k) →
      (1 - l0) * ∫ x in (0:ℝ)..1, h x ^ 2 ≤
        N ^ 3 * (2 * Real.exp (4 * Λ * Ts)) * (2 * Real.exp B / M.μ0) ^ 2 / π *
          ((∫ k in (1:ℝ)..kn, ‖DF M.q h k‖ ^ 2 / k ^ 2) + Ct ^ 2 * kn ^ (-3 : ℝ)) := by
  intro h hh hh0 kn Ct hkn htail
  set ρ := 2 * Real.exp B / M.μ0
  have hρ : 0 ≤ ρ := by have := M.hμ0; positivity
  set N' := N
  have hN' : ∀ x ∈ Icc (0:ℝ) 1, nu M.q x ≤ N' := hN
  set E4 := Real.exp (4 * Λ * Ts)
  have hl0 : True := trivial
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
    have hp := M.norm_psi0_sq_le hB hk0.ne'
    have ht := htail k hk
    have hCt : 0 ≤ Ct / k := (norm_nonneg _).trans ht
    rw [Real.rpow_neg hk0.le, Real.rpow_two, div_le_iff₀ hk0]
    calc ‖M.psi k 0‖ ^ 2 * ‖DF M.q h k‖ ≤ ρ * (Ct / k) :=
          mul_le_mul hp ht (norm_nonneg _) hρ
      _ = ρ * Ct * (k ^ 2)⁻¹ * k := by field_simp
  have hmain := HT M.T1 M.T1_pos hTs g M.Ltr
    (fun k τ => (cexp (I * k * τ) * PaperVerify.TransOp.mt M.Vg M.T1 k τ) ^ 2)
    hgc (fun τ hτ => M.gfun_zero hh0 hτ) M.Ltr_measurable hLb (fun τ θ hτ => M.Ltr_zero_tau hτ)
    (fun τ hτ θ hθ => M.Ltr_zero_theta hτ hθ)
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
    have hp := M.norm_psi0_sq_le hB hk0.ne'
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


lemma InZ.withMu {M : Med} {μ Q : ℝ} (hZ : M.InZ μ Q) : (M.withMu hZ).InZ μ Q :=
  ⟨hZ.hμ, hZ.hQ, hZ.lb, hZ.b0, hZ.b1, hZ.b2, hZ.b3⟩

lemma Nbar_pos {Q : ℝ} (hQ : 0 ≤ Q) : 0 < Nbar Q := Real.sqrt_pos.2 (by linarith)

/-- uniform constants -/
noncomputable def Thbar (μ Q : ℝ) : ℝ := Abar μ Q * Nbar Q * Real.exp (Abar μ Q * Nbar Q ^ 2) / 2
noncomputable def Lbar (μ Q : ℝ) : ℝ := 4 * Thbar μ Q + 4 * Nbar Q * Thbar μ Q ^ 2 + 1
noncomputable def Cmbar (μ Q : ℝ) : ℝ := 1 + Nbar Q * (Abar μ Q * Nbar Q * Real.exp (Abar μ Q * Nbar Q ^ 2))
noncomputable def C1bar (μ Q : ℝ) : ℝ := Nbar Q * (Abar μ Q * Cmbar μ Q)
noncomputable def C3bar (μ Q : ℝ) : ℝ := A1bar μ Q / Real.sqrt μ * Cmbar μ Q + Abar μ Q * C1bar μ Q
noncomputable def C2bar (μ Q : ℝ) : ℝ := Abar μ Q * Cmbar μ Q + Nbar Q * C3bar μ Q

section unif

variable {M : Med} {μ Q : ℝ} (hZ : M.InZ μ Q)
include hZ

lemma InZ.Ltr_le : ∀ τ θ, |M.Ltr τ θ| ≤ Lbar μ Q := by
  have hA0 := hZ.Abar_nonneg
  have hT := hZ.T1_le
  have hT0 := M.T1_pos
  intro τ θ
  by_cases hτ : τ ∈ Icc 0 M.T1
  · rw [Ltr, indicator_of_mem hτ]
    have h := PaperVerify.TransOp.abs_L_le (T := M.T1) hA0 M.Vg_measurable hZ.Vg_le hτ.1 hτ.2 θ
    unfold PaperVerify.TransOp.Lsq
    refine h.trans ?_
    have hN := Nbar_pos hZ.hQ
    have hΘ : Abar μ Q * M.T1 * Real.exp (Abar μ Q * M.T1 ^ 2) / 2 ≤ Thbar μ Q := by
      unfold Thbar; gcongr
    have hΘ0 : 0 ≤ Abar μ Q * M.T1 * Real.exp (Abar μ Q * M.T1 ^ 2) / 2 := by positivity
    unfold Lbar
    have : 4 * M.T1 * (Abar μ Q * M.T1 * Real.exp (Abar μ Q * M.T1 ^ 2) / 2) ^ 2 ≤
        4 * Nbar Q * Thbar μ Q ^ 2 := by gcongr
    linarith
  · rw [Ltr, indicator_of_notMem hτ, abs_zero]
    unfold Lbar Thbar; have := Nbar_pos hZ.hQ; positivity

lemma InZ.mfun_le : ∀ k : ℝ, k ≠ 0 → ∀ s ∈ Icc 0 M.T1, ‖M.mfun k s‖ ≤ Cmbar μ Q := by
  intro k hk s hs
  have hA0 := hZ.Abar_nonneg
  rw [M.mfun_eq_mt hk hs]
  refine (PaperVerify.TransOp.norm_mt_le hA0 M.Vg_measurable hZ.Vg_le k hs).trans ?_
  have hT := hZ.T1_le; have hT0 := M.T1_pos; have hN := Nbar_pos hZ.hQ
  simp only [sub_zero, Cmbar]
  gcongr

lemma InZ.VxX_le : ∀ s ∈ Icc 0 M.T1, |M.Vx (M.X s)| ≤ Abar μ Q :=
  fun s hs => hZ.Vx_le (M.X_mem_Icc hs)

lemma InZ.m1_le' : ∀ k : ℝ, k ≠ 0 → ∀ s ∈ Icc 0 M.T1, ‖M.m1 k s‖ ≤ C1bar μ Q := by
  intro k hk s hs
  have hA0 := hZ.Abar_nonneg
  have hCm0 : 0 ≤ Cmbar μ Q := by unfold Cmbar; have := Nbar_pos hZ.hQ; positivity
  refine (M.m1_le hCm0 hZ.mfun_le hA0 hZ.VxX_le k hk s hs).trans ?_
  unfold C1bar; gcongr; exact hZ.T1_le

lemma InZ.VxXnu_le : ∀ s ∈ Icc 0 M.T1, ‖M.Vx' (M.X s) / nu M.q (M.X s)‖ ≤ A1bar μ Q / Real.sqrt μ := by
  intro s hs
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (M.nu_pos _)]
  exact div_le_div₀ (by have := hZ.hμ; have := hZ.hQ; unfold A1bar; positivity)
    (hZ.Vx'_le (M.X_mem_Icc hs)) (Real.sqrt_pos.2 hZ.hμ) (hZ.nu_ge _)

lemma InZ.Fx'_le' : ∀ k : ℝ, k ≠ 0 → ∀ s ∈ Icc 0 M.T1, ‖M.Fx' k s‖ ≤ C3bar μ Q :=
  M.Fx'_le hZ.mfun_le hZ.m1_le' hZ.Abar_nonneg hZ.VxX_le
    (by have := hZ.hμ; have := hZ.hQ; unfold A1bar; positivity) hZ.VxXnu_le

lemma C3bar_nonneg : 0 ≤ C3bar μ Q := by
  have := hZ.hμ; have := hZ.hQ; have := Nbar_pos hZ.hQ; have := hZ.Abar_nonneg
  unfold C3bar C1bar Cmbar A1bar; positivity

lemma InZ.m2_le' : ∀ k : ℝ, k ≠ 0 → ∀ s ∈ Icc 0 M.T1,
    ‖M.Fx k s - 2 * I * k * M.m1 k s‖ ≤ C2bar μ Q := by
  intro k hk s hs
  have hCm0 : 0 ≤ Cmbar μ Q := by unfold Cmbar; have := Nbar_pos hZ.hQ; have := hZ.Abar_nonneg; positivity
  refine (M.m2_le hCm0 hZ.mfun_le hZ.Abar_nonneg hZ.VxX_le (C3bar_nonneg hZ) hZ.Fx'_le' k hk s hs).trans ?_
  unfold C2bar; gcongr
  · exact C3bar_nonneg hZ
  · exact hZ.T1_le

end unif

/-- the uniform tail constant -/
noncomputable def Ktbar (μ Q : ℝ) : ℝ :=
  (2 * Real.exp (Q / μ)) * ((1 / μ + 2 * Q * (1 / μ) ^ 2 + Q * (1 / μ) ^ 2 + 2 * Q ^ 2 * (1 / μ) ^ 3) *
    (1 / Real.sqrt μ) + (1 / μ + Q * (1 / μ) ^ 2) * Q * (1 / Real.sqrt μ) ^ 3 / 2) * Cmbar μ Q ^ 2 / 4
  + (2 * Real.exp (Q / μ)) * (4 * (1 / μ + Q * (1 / μ) ^ 2) * Cmbar μ Q * C1bar μ Q +
    2 * (1 / μ) * Nbar Q * (C1bar μ Q ^ 2 + Cmbar μ Q * C2bar μ Q)) / 4

/-- **lem:tail, uniform over the class** -/
theorem InZ.DF_tail_unif {M : Med} {μ Q : ℝ} (hZ : M.InZ μ Q) :
    ∀ (P : Pert) (S : ℝ), (∀ x ∈ Icc (0:ℝ) 1, |P.h x| ≤ S ∧ |P.h1 x| ≤ S ∧ |P.h2 x| ≤ S) →
    ∀ k : ℝ, k ≠ 0 → ‖DF M.q P.h k‖ ≤ Ktbar μ Q * S / |k| := by
  intro P S hS k hk
  have hμ := hZ.hμ; have hQ := hZ.hQ
  have hN0 := (Nbar_pos hQ).le
  have hA0 := hZ.Abar_nonneg
  have hCm0 : 0 ≤ Cmbar μ Q := by unfold Cmbar; positivity
  have hC10 : 0 ≤ C1bar μ Q := by unfold C1bar; positivity
  have hC20 : 0 ≤ C2bar μ Q := by unfold C2bar; have := C3bar_nonneg hZ; positivity
  have h := M.DF_tail_le (Pb := 1 / μ) (Q1 := Q) (Q2 := Q) (N := Nbar Q) (R := 1 / Real.sqrt μ)
    (by positivity) (fun x hx => by
      rw [ip, abs_inv, abs_of_pos (lt_of_lt_of_le hμ (hZ.lb x)), one_div]
      exact inv_anti₀ hμ (hZ.lb x))
    hQ hZ.b1 hQ hZ.b2 hN0 (fun x _ => by rw [abs_of_pos (M.nu_pos x)]; exact hZ.nu_le x)
    (by positivity) (fun x _ => by
      rw [iv, abs_inv, abs_of_pos (M.nu_pos x), one_div]
      exact inv_anti₀ (Real.sqrt_pos.2 hμ) (hZ.nu_ge x))
    hCm0 hZ.mfun_le hC10 hZ.m1_le' hC20 hZ.m2_le' hZ.B_le P S hS k hk
  refine h.trans (le_of_eq ?_)
  unfold Ktbar
  ring


lemma Abar_nonneg' {μ Q : ℝ} (hμ : 0 < μ) (hQ : 0 ≤ Q) : 0 ≤ Abar μ Q := by unfold Abar; positivity

/-- **Theorem thm:ls (uniform over the class)**: the constants `C_s, C` depend only on the
class parameters `(μ, Q)`. -/
theorem thm_ls_unif {μ Q : ℝ} (hμ : 0 < μ) (hQ : 0 ≤ Q) :
    ∃ Cs C : ℝ, 0 ≤ Cs ∧ 0 ≤ C ∧ ∀ M : Med, M.InZ μ Q → ∀ (P : Pert) (S : ℝ),
    (∀ x ∈ Icc (0:ℝ) 1, |P.h x| ≤ S ∧ |P.h1 x| ≤ S ∧ |P.h2 x| ≤ S) → ∀ kn : ℝ, 1 ≤ kn →
    Real.sqrt (∫ x in (0:ℝ)..1, P.h x ^ 2) ≤
      Cs * Real.sqrt (∫ k in (1:ℝ)..kn, ‖DF M.q P.h k‖ ^ 2 / k ^ 2) + C * kn ^ (-(3:ℝ) / 2) * S := by
  have hTs := Nbar_pos hQ
  have hA0 := Abar_nonneg' hμ hQ
  have hΛ : 0 < Lbar μ Q := by unfold Lbar Thbar; positivity
  obtain ⟨l0, hl0, hl1, HT⟩ := ls_transformed_unif hTs hΛ
  set K := Nbar Q ^ 3 * (2 * Real.exp (4 * Lbar μ Q * Nbar Q)) * (2 * Real.exp (Q / μ) / μ) ^ 2 / π
  have hK : 0 ≤ K := by positivity
  set c := K / (1 - l0)
  have hl : 0 < 1 - l0 := by linarith
  have hc : 0 ≤ c := div_nonneg hK hl.le
  have hKt : 0 ≤ Ktbar μ Q := by
    unfold Ktbar C2bar C3bar C1bar Cmbar A1bar; positivity
  refine ⟨Real.sqrt c, Real.sqrt c * Ktbar μ Q, Real.sqrt_nonneg _, by positivity,
    fun M hZ P S hS kn hkn => ?_⟩
  set M' := M.withMu hZ
  have hZ' := hZ.withMu
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS 0 ⟨le_rfl, zero_le_one⟩).1
  have hkn0 : 0 < kn := by linarith
  have htail : ∀ k, kn ≤ k → ‖DF M'.q P.h k‖ ≤ Ktbar μ Q * S / k := by
    intro k hk
    have hk0 : 0 < k := by linarith
    have := hZ'.DF_tail_unif P S hS k hk0.ne'
    rwa [abs_of_pos hk0] at this
  have h1 := M'.thm_ls_of_tail_le (Ts := Nbar Q) (Λ := Lbar μ Q) (l0 := l0) (N := Nbar Q) (B := Q / μ)
    hZ'.T1_le hΛ hZ'.Ltr_le hl1 HT hTs.le (fun x _ => hZ'.nu_le x) hZ'.B_le
    P.h P.hc P.h0 kn (Ktbar μ Q * S) hkn htail
  set J := ∫ k in (1:ℝ)..kn, ‖DF M.q P.h k‖ ^ 2 / k ^ 2
  change (1 - l0) * ∫ x in (0:ℝ)..1, P.h x ^ 2 ≤ K * (J + (Ktbar μ Q * S) ^ 2 * kn ^ (-3 : ℝ)) at h1
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg hkn fun k _ => by positivity
  have h2 : ∫ x in (0:ℝ)..1, P.h x ^ 2 ≤ c * J + c * ((Ktbar μ Q * S) ^ 2 * kn ^ (-3 : ℝ)) := by
    rw [← mul_add, div_mul_eq_mul_div, le_div_iff₀ hl]; linarith
  have hk3 : Real.sqrt (kn ^ (-3 : ℝ)) = kn ^ (-(3:ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hkn0.le]; norm_num
  calc Real.sqrt (∫ x in (0:ℝ)..1, P.h x ^ 2)
      ≤ Real.sqrt (c * J + c * ((Ktbar μ Q * S) ^ 2 * kn ^ (-3 : ℝ))) := Real.sqrt_le_sqrt h2
    _ ≤ Real.sqrt (c * J) + Real.sqrt (c * ((Ktbar μ Q * S) ^ 2 * kn ^ (-3 : ℝ))) := by
        have ha : 0 ≤ c * J := by positivity
        have hb : 0 ≤ c * ((Ktbar μ Q * S) ^ 2 * kn ^ (-3 : ℝ)) := by positivity
        rw [Real.sqrt_le_left (by positivity)]
        have := Real.sq_sqrt ha; have := Real.sq_sqrt hb
        nlinarith [Real.sqrt_nonneg (c * J), Real.sqrt_nonneg (c * ((Ktbar μ Q * S) ^ 2 * kn ^ (-3 : ℝ))),
          mul_nonneg (Real.sqrt_nonneg (c * J)) (Real.sqrt_nonneg (c * ((Ktbar μ Q * S) ^ 2 * kn ^ (-3 : ℝ))))]
    _ = Real.sqrt c * Real.sqrt J + Real.sqrt c * Ktbar μ Q * kn ^ (-(3:ℝ) / 2) * S := by
        rw [Real.sqrt_mul hc, Real.sqrt_mul hc, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
          hk3]
        ring

end Med

end PaperVerify.RLM
