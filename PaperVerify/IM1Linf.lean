import PaperVerify.IM1Ext

/-!
# IM1 v11：lem:datah 对精确数据的实例，prop:Linf

* `data_diff_spike`（lem:datah）：`q̃ = q + h_w` 时，对一切实数 `k`，
  `|d_{q̃}(k) - d_q(k)| ≤ C_* δ'`，`C_*` 只依赖于类和 `χ`，与 `w` 无关。
  这里给旧包中只对抽象假设 `DatHyp` 证明的 `Bao.datah`、`Bao.rho_rep` 构造了具体的 `DatHyp`
  （`Π = p₊ + p̃₊` 经 `ext_C1` 延拓到整条实轴）。
* `prop_Linf`（prop:Linf）：在内部条件下，对小的 `δ` 有 `q, q̃ ∈ 𝒬`，数据差 `≤ δ`，
  `‖q - q̃‖_{L^p} ≥ c δ min(p, log 1/δ)`（`2 ≤ p < ∞`），且 `|q - q̃|(x_*) ≥ c δ log(1/δ)`（`p = ∞`）。
-/

open Complex Set MeasureTheory intervalIntegral
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen PaperVerify.Chen.Obs

namespace PaperVerify.IM1

/-- 在 `[0,1]` 外为零的连续函数在两个端点为零 -/
lemma zero_at_ends {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ x, x ∉ Icc (0:ℝ) 1 → f x = 0) :
    f 0 = 0 ∧ f 1 = 0 := by
  have hcl : IsClosed {y : ℝ | f y = 0} := isClosed_eq hf continuous_const
  constructor
  · have h0m : (0:ℝ) ∈ closure (Iio (0:ℝ)) := by rw [closure_Iio]; exact Set.mem_Iic.2 le_rfl
    exact closure_minimal (s := Iio (0:ℝ)) (t := {y : ℝ | f y = 0})
      (fun y hy => h0 y (fun hh => by linarith [hh.1, Set.mem_Iio.1 hy])) hcl h0m
  · have h1m : (1:ℝ) ∈ closure (Ioi (1:ℝ)) := by rw [closure_Ioi]; exact Set.mem_Ici.2 le_rfl
    exact closure_minimal (s := Ioi (1:ℝ)) (t := {y : ℝ | f y = 0})
      (fun y hy => h0 y (fun hh => by linarith [hh.2, Set.mem_Ioi.1 hy])) hcl h1m

/-- `|exp(2ik∫p₊)|` 的界 -/
noncomputable def c1D (μ Q : ℝ) : ℝ := Med.Ebar μ Q ^ 2 / μ
/-- `|p₊'|` 的界 -/
noncomputable def c2D (μ Q : ℝ) : ℝ := Med.Hbar μ Q * (Med.Nbar Q + Med.Ebar μ Q)

/-- **lem:datah（精确数据）**：`q̃ = q + h_w`，`q, q̃ ∈ Z(μ,Q)`，则对一切实数 `k`，
`|d_{q̃}(k) - d_q(k)| ≤ C_* δ'`。 -/
theorem data_diff_spike {μ Q a0 xs Kχ δ' w : ℝ} {χ : ℝ → ℝ} {M Mt : Med}
    (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q) (hqt : ∀ x, Mt.q x = M.q x + hspike χ δ' w xs x)
    (hχd : Differentiable ℝ χ) (hχc1 : Continuous (deriv χ)) (hχ0 : ∀ x, 0 ≤ χ x)
    (hχle : ∀ x, χ x ≤ 1) (hχ1 : ∀ x, |x - xs| ≤ a0 → χ x = 1) (hχD : ∀ x, |deriv χ x| ≤ Kχ)
    (hχe0 : χ 0 = 0) (hχe1 : χ 1 = 0)
    (hw : 0 < w) (hw2 : w ≤ 1 / 2) (hδ : 0 ≤ δ') (ha0 : 0 < a0) (ha1 : a0 ≤ 1)
    (hxa : 0 ≤ xs - a0) (hxb : xs + a0 ≤ 1) (k : ℝ) :
    ‖pz Mt.q k 0 - pz M.q k 0‖ ≤ Cstar a0 (bC μ Q) (c1D μ Q) (c2D μ Q) Kχ * δ' := by
  have hμ := hZ.hμ
  have hQ := hZ.hQ
  have hE : 0 < Med.Ebar μ Q := by unfold Med.Ebar; positivity
  have hb : 0 < bC μ Q := by unfold bC; positivity
  have hk : (0:ℝ) ≤ ((k:ℂ)).im := by simp
  have hpe : ContinuousOn (pz M.q k) (Icc 0 1) := UHP.pz_continuousOn hZ hk
  have hpt : ContinuousOn (pz Mt.q k) (Icc 0 1) := UHP.pz_continuousOn hZt hk
  have hdpe : ∀ t ∈ Ioo (0:ℝ) 1,
      HasDerivAt (pz M.q k) (I * k * ((1 + M.q t : ℝ) : ℂ) - I * k * pz M.q k t ^ 2) t :=
    fun t ht => hasDerivAt_pz M.qc (UHP.hN hZ) (UHP.hqN hZ) (k : ℂ) ht.2
      (psi_ne_zero M.qc (UHP.hN hZ) (UHP.hqN hZ) (UHP.hpos hZ) hk (Ioo_subset_Icc_self ht))
  have hdpt : ∀ t ∈ Ioo (0:ℝ) 1,
      HasDerivAt (pz Mt.q k) (I * k * ((1 + Mt.q t : ℝ) : ℂ) - I * k * pz Mt.q k t ^ 2) t :=
    fun t ht => hasDerivAt_pz Mt.qc (UHP.hN hZt) (UHP.hqN hZt) (k : ℂ) ht.2
      (psi_ne_zero Mt.qc (UHP.hN hZt) (UHP.hqN hZt) (UHP.hpos hZt) hk (Ioo_subset_Icc_self ht))
  set P : ℝ → ℂ := fun x => pz M.q k x + pz Mt.q k x with hPdef
  set F : ℝ → ℂ := fun x => (I * k * ((1 + M.q x : ℝ) : ℂ) - I * k * pz M.q k x ^ 2) +
      (I * k * ((1 + Mt.q x : ℝ) : ℂ) - I * k * pz Mt.q k x ^ 2) with hFdef
  have hPc : ContinuousOn P (Icc 0 1) := hpe.add hpt
  have hqc : ∀ N : Med, Continuous fun x => (((1 + N.q x : ℝ)) : ℂ) := fun N =>
    continuous_ofReal.comp (continuous_const.add N.qc)
  have hFc : ContinuousOn F (Icc 0 1) :=
    ((continuousOn_const.mul (hqc M).continuousOn).sub (continuousOn_const.mul (hpe.pow 2))).add
      ((continuousOn_const.mul (hqc Mt).continuousOn).sub (continuousOn_const.mul (hpt.pow 2)))
  have hPd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt P (F t) t := fun t ht => (hdpe t ht).add (hdpt t ht)
  have hlow : ∀ t ∈ Icc (0:ℝ) 1, 2 * (2 * bC μ Q) ≤ ‖P t‖ := fun t ht => by
    have h1 := (pz_bound_real hZ k ht).2
    have h2 := (pz_bound_real hZt k ht).2
    have e : 2 * (2 * bC μ Q) = μ / Med.Ebar μ Q + μ / Med.Ebar μ Q := by unfold bC; ring
    rw [e]
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [hPdef, Complex.add_re]
    linarith
  obtain ⟨Pe, Pe1, hPe01, hPed, hPe1c, hPelow⟩ :=
    ext_C1 (by positivity : 0 < 2 * bC μ Q) hPc hFc hPd hlow
  have hPec : Continuous Pe := continuous_iff_continuousAt.2 fun t => (hPed t).continuousAt
  set Φ : ℝ → ℂ := fun t => cexp (I * k * ∫ u in (0:ℝ)..t, Pe u) with hΦdef
  have hΦd : ∀ t, HasDerivAt Φ (I * k * Pe t * Φ t) t := fun t => by
    have h := (((hPec.integral_hasStrictDerivAt 0 t).hasDerivAt).const_mul (I * (k:ℂ))).cexp
    refine h.congr_deriv ?_
    simp only [hΦdef]
    ring
  have hχ1z : ∀ t, |t - xs| ≤ a0 → deriv χ t = 0 := fun t ht =>
    IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun y => (hχle y).trans_eq (hχ1 t ht).symm)
  have hΦb : ∀ t ∈ Icc (0:ℝ) 1, ‖Φ t‖ ≤ c1D μ Q := fun t ht => by
    have hsub : uIcc (0:ℝ) t ⊆ Icc 0 1 := by
      rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2
    have hint : ∫ u in (0:ℝ)..t, Pe u =
        (∫ u in (0:ℝ)..t, pz M.q k u) + ∫ u in (0:ℝ)..t, pz Mt.q k u := by
      rw [← intervalIntegral.integral_add ((hpe.mono hsub).intervalIntegrable)
        ((hpt.mono hsub).intervalIntegrable)]
      exact intervalIntegral.integral_congr fun u hu => (hPe01 u (hsub hu)).1
    have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    simp only [hΦdef, hint, mul_add]
    refine Bao.exp_pair ?_ ?_
    · rw [show 2 * (I * (k:ℂ) * ∫ u in (0:ℝ)..t, pz M.q k u) =
          2 * I * k * ∫ u in (0:ℝ)..t, pz M.q k u by ring]
      exact osc_bound_real hZ k h01 ht
    · rw [show 2 * (I * (k:ℂ) * ∫ u in (0:ℝ)..t, pz Mt.q k u) =
          2 * I * k * ∫ u in (0:ℝ)..t, pz Mt.q k u by ring]
      exact osc_bound_real hZt k h01 ht
  have hPe1b : ∀ t ∈ Icc (0:ℝ) 1, ‖Pe1 t‖ ≤ 2 * c2D μ Q := fun t ht => by
    rw [(hPe01 t ht).2]
    have h1 := deriv_bound_real hZ k ht
    have h2 := deriv_bound_real hZt k ht
    simp only [hFdef]
    refine (norm_add_le _ _).trans ?_
    unfold c2D
    linarith
  let Hd : DatHyp k xs a0 (bC μ Q) (c1D μ Q) (c2D μ Q) Kχ :=
    { Φ := Φ, Pi := Pe, Pi1 := Pe1, χ := χ, χ1 := deriv χ,
      dΦ := hΦd, dPi := hPed, cPi1 := hPe1c, dχ := fun t => (hχd t).hasDerivAt, cχ1 := hχc1,
      bΦ := hΦb, lPi := hPelow, bPi1 := hPe1b, χ0 := hχ0, χle := hχle, χone := hχ1,
      χ1zero := hχ1z, bχ1 := hχD, χe0 := hχe0, χe1 := hχe1 }
  have hD := datah Hd hb hw hw2 hδ ha0 ha1 hxa hxb
  set pt' : ℝ → ℂ := fun t => Pe t - pz M.q k t with hpt'def
  have hrep := rho_rep (k := k) (pe := pz M.q k) (pte := pt') (Φ := Φ) (q := M.q)
    (h := hspike χ δ' w xs) (cont_hspike hχd.continuous hw) hpe (hPec.continuousOn.sub hpe)
    (fun t ht => (hdpe t ht).congr_deriv (by push_cast; ring))
    (fun t ht => by
      have hev : pt' =ᶠ[nhds t] pz Mt.q k := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
        simp only [hpt'def, (hPe01 u (Ioo_subset_Icc_self hu)).1, hPdef]
        ring
      have e : pt' t = pz Mt.q k t := hev.eq_of_nhds
      refine ((hdpt t ht).congr_of_eventuallyEq hev).congr_deriv ?_
      rw [e, hqt t]
      push_cast
      ring)
    (fun t => (hΦd t).congr_deriv (by simp only [hpt'def]; ring))
    (by simp [hΦdef])
    (by
      have e1 := (hPe01 1 ⟨zero_le_one, le_rfl⟩).1
      simp [hpt'def, e1, hPdef, UHP.pz_one])
  have hpt0 : pt' 0 = pz Mt.q k 0 := by
    simp only [hpt'def, (hPe01 0 ⟨le_rfl, zero_le_one⟩).1, hPdef]
    ring
  rw [← hpt0, hrep]
  exact hD

/-- **prop:Linf（v11 的类）**：设 `𝒬(n₀,m+1,M)` 满足内部条件，`χ` 为固定的截断函数。
则存在 `c, δ̄ > 0`，对每个 `δ ∈ (0, δ̄)` 有 `q, q̃ ∈ 𝒬`，`sup_k |d_q - d_{q̃}| ≤ δ`，
`‖q - q̃‖_{L^p} ≥ c δ min(p, log 1/δ)`（`2 ≤ p < ∞`），且在 `x_* ∈ [0,1]` 处
`|q - q̃| ≥ c δ log(1/δ)`（`p = ∞`）。 -/
theorem prop_Linf {n0 Mq K0 Kχ a0 xs : ℝ} {m : ℕ} {q0 χ : ℝ → ℝ}
    (hn0 : 0 < n0) (hMq : 0 < Mq) (hm : 2 ≤ m)
    (hq0 : ContDiff ℝ ((m + 1 : ℕ)) q0) (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0)
    (hI : Interior n0 Mq (m + 1) q0)
    (hχ : ContDiff ℝ ((m + 1 : ℕ)) χ) (hχ1 : ∀ x, |x - xs| ≤ a0 → χ x = 1)
    (hχb : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i χ x| ≤ Kχ)
    (hχs : ∀ i ≤ m + 1, ∀ x, x ∉ Icc (0:ℝ) 1 → iteratedDeriv i χ x = 0)
    (hχ0 : ∀ x, 0 ≤ χ x) (hχle : ∀ x, χ x ≤ 1) (hKχ : 0 < Kχ)
    (ha0 : 0 < a0) (ha1 : a0 < 1 / 2) (hxa : 0 ≤ xs - a0) (hxb : xs + a0 ≤ 1) :
    ∃ c > 0, ∃ δb > 0, ∀ δ, 0 < δ → δ < δb → ∃ q qt : ℝ → ℝ,
      InQ n0 Mq (m + 1) q0 q ∧ InQ n0 Mq (m + 1) q0 qt ∧
      (∀ k : ℝ, ‖dq q k - dq qt k‖ ≤ δ) ∧
      (∀ p : ℝ, 2 ≤ p →
        c * δ * min p (Real.log (1 / δ)) ≤ (∫ x in (0:ℝ)..1, |q x - qt x| ^ p) ^ (1 / p)) ∧
      xs ∈ Icc (0:ℝ) 1 ∧ c * δ * Real.log (1 / δ) ≤ |q xs - qt xs| := by
  obtain ⟨q1, c0, hc0, hq1, hq1M, hq1n⟩ := hI
  set R := Mq + K0 with hR
  set Cs := max 1 (Cstar a0 (bC n0 R) (c1D n0 R) (c2D n0 R) Kχ) with hCsdef
  have hCs : 1 ≤ Cs := le_max_left _ _
  have hCs0 : 0 < Cs := by linarith
  have hCchi : 0 < Cchi m Kχ := by unfold Cchi; positivity
  set K := 2 * Cchi m Kχ / Mq with hKdef
  have hK : 0 < K := by positivity
  obtain ⟨δb, hδb, hsm⟩ := exists_delta_bar (m := m) hK hCs ha0 hc0
  have hcc : 0 < cchi a0 := lt_min (by have := c1s_pos; positivity) (Real.sqrt_pos.2 (by linarith))
  set c := min (cchi a0 / (2 * ((m:ℝ) + 1) * Cs)) (1 / (2 * ((m:ℝ) + 1) * Cs)) with hcdef
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c, hc, min δb 1, lt_min hδb one_pos, fun δ hδ hδb' => ?_⟩
  have hδ1 : δ < 1 := lt_of_lt_of_le hδb' (min_le_right _ _)
  obtain ⟨hs1, hs2, hs3⟩ := hsm δ hδ (lt_of_lt_of_le hδb' (min_le_left _ _))
  set w := wch K Cs δ m with hwdef
  have hL := fun (p : ℝ) (hp : 2 ≤ p) => thm_Linf_Q hχ hχ1 hχb hχs hχ0 hχle hKχ hMq ha0 ha1 hxa hxb
    hCs hδ hs1 hs2 hs3 hq0 hq1.1 hq1.2.1 hq1M hq1n hp
  have hqt : InQ n0 Mq (m + 1) q0 (fun x => q1 x + hspike χ (δ / Cs) w xs x) := (hL 2 le_rfl).1
  have hw : 0 < w := Real.rpow_pos_of_pos (by positivity) _
  have hwχ : w ≤ a0 * Real.exp (-4) := by
    have := Real.rpow_le_rpow (by positivity) hs2 (by positivity : (0:ℝ) ≤ 1 / ((m:ℝ) + 1))
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel (by positivity), Real.rpow_one] at this
  have he4 : Real.exp (-4) ≤ 1 := by
    have := Real.exp_le_exp.2 (show (-4:ℝ) ≤ 0 by norm_num); rwa [Real.exp_zero] at this
  have hw2 : w ≤ 1 / 2 := by nlinarith [Real.exp_pos (-4)]
  have hw1 : w ≤ 1 := by linarith
  have hs3' : 3 ≤ m + 1 := by omega
  have hZ := toMed_InZ hq1 hn0 hs3' hq0 hK0
  have hZt := toMed_InZ hqt hn0 hs3' hq0 hK0
  have hχd : Differentiable ℝ χ := hχ.differentiable (by exact_mod_cast (Nat.succ_ne_zero m))
  have hχc1 : Continuous (deriv χ) := hχ.continuous_deriv (by exact_mod_cast (by omega : 1 ≤ m + 1))
  have hχD : ∀ x, |deriv χ x| ≤ Kχ := fun x => by
    have := hχb 1 (by omega) x
    rwa [iteratedDeriv_one] at this
  have hχe := zero_at_ends hχ.continuous (fun x hx => by
    have := hχs 0 (Nat.zero_le _) x hx
    simpa using this)
  refine ⟨q1, fun x => q1 x + hspike χ (δ / Cs) w xs x, hq1, hqt, fun k => ?_, fun p hp => ?_,
    ⟨by linarith, by linarith⟩, ?_⟩
  · have h := data_diff_spike (Kχ := Kχ) hZ hZt (fun x => rfl) hχd hχc1 hχ0 hχle hχ1 hχD hχe.1 hχe.2
      hw hw2 (by positivity) ha0 (by linarith) hxa hxb k
    rw [norm_sub_rev]
    refine h.trans ?_
    have hC : Cstar a0 (bC n0 R) (c1D n0 R) (c2D n0 R) Kχ ≤ Cs := le_max_right _ _
    calc Cstar a0 (bC n0 R) (c1D n0 R) (c2D n0 R) Kχ * (δ / Cs) ≤ Cs * (δ / Cs) :=
          mul_le_mul_of_nonneg_right hC (by positivity)
      _ = δ := by field_simp
  · have h2 := (hL p hp).2
    simp only [sub_add_cancel_left, abs_neg]
    refine le_trans ?_ h2
    have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_le_one_div hδ hδ1.le)
    have hmin : 0 ≤ min p (Real.log (1 / δ)) := le_min (by linarith) hlog
    have hc1 : c ≤ cchi a0 / (2 * ((m:ℝ) + 1) * Cs) := min_le_left _ _
    have := mul_le_mul_of_nonneg_right hc1 (mul_nonneg hδ.le hmin)
    calc c * δ * min p (Real.log (1 / δ)) = c * (δ * min p (Real.log (1 / δ))) := by ring
      _ ≤ cchi a0 / (2 * ((m:ℝ) + 1) * Cs) * (δ * min p (Real.log (1 / δ))) := this
      _ = _ := by ring
  · have hsup := thm_Linf_sup (χ := χ) (xs := xs) (m := m) (hχ1 xs (by simp [ha0.le])) hK hCs hδ hs1 hw1
    simp only [sub_add_cancel_left, abs_neg]
    refine le_trans ?_ hsup
    have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_le_one_div hδ hδ1.le)
    have hc2 : c ≤ 1 / (2 * ((m:ℝ) + 1) * Cs) := min_le_right _ _
    have := mul_le_mul_of_nonneg_right hc2 (mul_nonneg hδ.le hlog)
    calc c * δ * Real.log (1 / δ) = c * (δ * Real.log (1 / δ)) := by ring
      _ ≤ 1 / (2 * ((m:ℝ) + 1) * Cs) * (δ * Real.log (1 / δ)) := this
      _ = δ / (2 * ((m:ℝ) + 1) * Cs) * Real.log (1 / δ) := by ring

end PaperVerify.IM1

#print axioms PaperVerify.IM1.data_diff_spike
#print axioms PaperVerify.IM1.prop_Linf
