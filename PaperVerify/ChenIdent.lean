import PaperVerify.ChenSeries

/-!
# Identification of the power-series solution with the Jost solution of `RLMForward`

For real `k`: `φ₊ = e^{ik}ψ`, `φ₊' = e^{ik}kχ` on `[0,1]`, hence for `k ≠ 0` the impedance
`imp q k x = φ₊'/(ikφ₊)` of `RLMForward2` equals `pz q k x = χ/(iψ)`.
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory

namespace PaperVerify.Chen

lemma norm_int_le' {f : ℝ → ℂ} {C x : ℝ} {j : ℕ} (hx : x ≤ 1)
    (hf : IntervalIntegrable f volume x 1) (h : ∀ t ∈ Icc x 1, ‖f t‖ ≤ C * (1 - t) ^ j) :
    ‖∫ t in x..1, f t‖ ≤ C * (1 - x) ^ (j + 1) / (j + 1) := by
  have hb : ∀ t ∈ Ioc x 1, ‖f t‖ ≤ C * (1 - t) ^ j := fun t ht => h t ⟨ht.1.le, ht.2⟩
  have hg : IntervalIntegrable (fun t : ℝ => C * (1 - t) ^ j) volume x 1 :=
    (continuous_const.mul ((continuous_const.sub continuous_id).pow j)).intervalIntegrable _ _
  refine (norm_integral_le_of_norm_le hx (ae_of_all _ hb) hg).trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left
    (fun u => u ^ j), integral_pow]
  simp; ring

/-- uniqueness for `u' = v`, `v' = c u` on `[0,1]` with zero data at `x = 1` -/
theorem uniq01 {u v : ℝ → ℂ} {c : ℝ → ℂ} {C : ℝ} (hu : ContinuousOn u (Icc 0 1))
    (hv : ContinuousOn v (Icc 0 1)) (hc : ContinuousOn c (Icc 0 1)) (hC : ∀ x ∈ Icc (0:ℝ) 1, ‖c x‖ ≤ C)
    (hdu : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt u (v x) x) (hdv : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt v (c x * u x) x)
    (hu1 : u 1 = 0) (hv1 : v 1 = 0) : ∀ x ∈ Icc (0:ℝ) 1, u x = 0 ∧ v x = 0 := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.exists_bound_of_continuousOn (hu.norm.add hv.norm))
  set K := max 1 C
  have hK : 1 ≤ K := le_max_left _ _
  have hM' : ∀ x ∈ Icc (0:ℝ) 1, ‖u x‖ ≤ M ∧ ‖v x‖ ≤ M := fun x hx => by
    have h0 := hM x hx; simp only [Pi.add_apply, Real.norm_eq_abs] at h0
    have := (le_abs_self _).trans h0
    exact ⟨by linarith [norm_nonneg (v x)], by linarith [norm_nonneg (u x)]⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM' 1 ⟨zero_le_one, le_rfl⟩).1
  -- integral equations
  have hIu : ∀ x ∈ Icc (0:ℝ) 1, u x = -∫ t in x..1, v t := fun x hx => by
    have := integral_eq_sub_of_hasDerivAt_of_le hx.2 (hu.mono (Icc_subset_Icc hx.1 le_rfl))
      (fun t ht => hdu t ⟨lt_of_le_of_lt hx.1 ht.1, ht.2⟩)
      ((hv.mono (Icc_subset_Icc hx.1 le_rfl)).intervalIntegrable_of_Icc hx.2)
    rw [this, hu1]; ring
  have hIv : ∀ x ∈ Icc (0:ℝ) 1, v x = -∫ t in x..1, c t * u t := fun x hx => by
    have := integral_eq_sub_of_hasDerivAt_of_le hx.2 (hv.mono (Icc_subset_Icc hx.1 le_rfl))
      (fun t ht => hdv t ⟨lt_of_le_of_lt hx.1 ht.1, ht.2⟩)
      (((hc.mul hu).mono (Icc_subset_Icc hx.1 le_rfl)).intervalIntegrable_of_Icc hx.2)
    rw [this, hv1]; ring
  have key : ∀ n : ℕ, ∀ x ∈ Icc (0:ℝ) 1, ‖u x‖ ≤ M * ((K * (1 - x)) ^ n / n.factorial) ∧
      ‖v x‖ ≤ M * ((K * (1 - x)) ^ n / n.factorial) := by
    intro n
    induction n with
    | zero => intro x hx; simpa using hM' x hx
    | succ n ih =>
      intro x hx
      have hfac : ((n + 1).factorial : ℝ) = (n + 1) * n.factorial := by
        push_cast [Nat.factorial_succ]; ring
      have hnf : (0:ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
      have hsub : Icc x 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hx.1 le_rfl
      have e1 : M * ((K * (1 - x)) ^ (n + 1) / ((n + 1).factorial : ℝ)) =
          M * K ^ n / n.factorial * K * (1 - x) ^ (n + 1) / (n + 1) := by
        rw [hfac, mul_pow, pow_succ K]; field_simp
      constructor
      · rw [hIu x hx, norm_neg]
        have := norm_int_le' (C := M * K ^ n / n.factorial) (j := n) hx.2
          ((hv.mono hsub).intervalIntegrable_of_Icc hx.2) fun t ht => by
            have := (ih t (hsub ht)).2; rw [mul_pow] at this
            calc ‖v t‖ ≤ M * (K ^ n * (1 - t) ^ n / n.factorial) := this
              _ = M * K ^ n / n.factorial * (1 - t) ^ n := by ring
        refine this.trans ?_
        rw [e1]
        have h1 : 0 ≤ M * K ^ n / n.factorial * (1 - x) ^ (n + 1) / (n + 1) := by
          have : 0 ≤ 1 - x := by linarith [hx.2]
          positivity
        have : M * K ^ n / ↑n.factorial * (1 - x) ^ (n + 1) / (↑n + 1) ≤
            M * K ^ n / ↑n.factorial * K * (1 - x) ^ (n + 1) / (↑n + 1) := by
          rw [mul_comm _ K, mul_assoc K, mul_div_assoc K]; nlinarith
        linarith
      · rw [hIv x hx, norm_neg]
        have := norm_int_le' (C := M * K ^ n / n.factorial * K) (j := n) hx.2
          (((hc.mul hu).mono hsub).intervalIntegrable_of_Icc hx.2) fun t ht => by
            have h1 := (ih t (hsub ht)).1; rw [mul_pow] at h1
            show ‖c t * u t‖ ≤ _
            rw [norm_mul]
            have hCK : ‖c t‖ ≤ K := (hC t (hsub ht)).trans (le_max_right _ _)
            calc ‖c t‖ * ‖u t‖ ≤ K * (M * (K ^ n * (1 - t) ^ n / n.factorial)) :=
                  mul_le_mul hCK h1 (norm_nonneg _) (by linarith)
              _ = M * K ^ n / n.factorial * K * (1 - t) ^ n := by ring
        exact this.trans (le_of_eq e1.symm)
  intro x hx
  have ht := FloorSemiring.tendsto_pow_div_factorial_atTop (K * (1 - x))
  have hlim := ht.const_mul M
  rw [mul_zero] at hlim
  have hu0 : ‖u x‖ ≤ 0 := ge_of_tendsto' hlim fun n => (key n x hx).1
  have hv0 : ‖v x‖ ≤ 0 := ge_of_tendsto' hlim fun n => (key n x hx).2
  exact ⟨norm_le_zero_iff.1 hu0, norm_le_zero_iff.1 hv0⟩

section ident

open PaperVerify.RLM

variable {q : ℝ → ℝ} {N : ℝ} (hq : Continuous q) (hq0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → q t = 0)
  (hN : 1 ≤ N) (hqN : ∀ t, |1 + q t| ≤ N)
include hq hq0 hN hqN

/-- `φ₊ = e^{ik}ψ` and `φ₊' = e^{ik}kχ` on `[0,1]` -/
theorem jost_eq_psi (k : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    jost q k x = cexp (I * k) * psi q k x ∧ jost' q k x = cexp (I * k) * (k * chi q k x) := by
  have hj' : Continuous (jost' q k) := continuous_iff_continuousAt.2 fun x =>
    (hasDerivAt_jost' (k := k) hq hq0 x).continuousAt
  have h := uniq01 (u := fun x => jost q k x - cexp (I * k) * psi q k x)
    (v := fun x => jost' q k x - cexp (I * k) * (k * chi q k x))
    (c := fun x => -(((k ^ 2 * (1 + q x) : ℝ)) : ℂ)) (C := k ^ 2 * N)
    ((continuous_jost hq hq0).continuousOn.sub (continuousOn_const.mul (continuousOn_psi_x hq hN hqN _)))
    (hj'.continuousOn.sub (continuousOn_const.mul (continuousOn_const.mul (continuousOn_chi_x hq hN hqN _))))
    (by fun_prop)
    (fun x _ => by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg k)]
      exact mul_le_mul_of_nonneg_left (hqN x) (sq_nonneg k))
    (fun x hx => (hasDerivAt_jost hq hq0 x).sub ((hasDerivAt_psi hq hN hqN (k : ℂ) hx.2).const_mul _))
    (fun x hx => by
      have := (hasDerivAt_jost' (k := k) hq hq0 x).sub (((hasDerivAt_chi hq hN hqN (k : ℂ) hx.2).const_mul (k : ℂ)).const_mul
        (cexp (I * k)))
      convert this using 1
      push_cast; ring)
    (by simp [jost_of_ge hq hq0 (le_refl (1:ℝ))])
    (by simp [jost'_one]; ring) x hx
  exact ⟨sub_eq_zero.1 h.1, sub_eq_zero.1 h.2⟩

/-- for real `k ≠ 0` the impedance of `RLMForward2` is `χ/(iψ)` -/
theorem imp_eq_pz {k : ℝ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : imp q k x = pz q k x := by
  obtain ⟨h1, h2⟩ := jost_eq_psi hq hq0 hN hqN k hx
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have he : cexp (I * k) ≠ 0 := Complex.exp_ne_zero _
  rw [imp, h1, h2, pz]
  rcases eq_or_ne (psi q k x) 0 with h0 | h0
  · simp [h0]
  · field_simp

end ident

end PaperVerify.Chen
