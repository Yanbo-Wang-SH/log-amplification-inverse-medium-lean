import PaperVerify.IM1Upper

/-!
# thm:small 的上界

* `upper_Lp_small`：`‖q_K − q̃_K‖_{L^p} ≤ C δ (p + D)`（有限 `p`）；
* `stab_trunc`：`‖q_K − q̃_K‖_∞ ≤ Λ N_K(ε)`（prop:stab，任一对截断解）；
* `upper_sup_small`：`‖q_K − q̃_K‖_∞ ≤ C δ (1 + H)`；
* `upper_small`：两者合起来，`‖q_K − q̃_K‖_{L^p} ≤ C δ (D + min(p, H))`，`‖·‖_∞ ≤ C δ (D + H)`。
-/

open Complex Real MeasureTheory Set Filter Topology intervalIntegral
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen PaperVerify.Chen.Obs

namespace PaperVerify.IM1

/-- thm:small 上界的常数（有限 `p`） -/
noncomputable def CupQ (μ R : ℝ) (m : ℕ) : ℝ :=
  CEL (c1C μ R R m) (c5C μ R R m) (1 + R + cH μ R R m) *
    (2 * max 0 (Cdec (bC μ R) (c1C μ R R m) (c2C μ R R m)
      (C3c (BC μ R) (c3C μ R R m) R μ (1 + R + cH μ R R m) (cH μ R R m) (cH' μ R R m))
      (Crc (bC μ R) (c3C μ R R m) R μ (1 + R + cH μ R R m)) (2 * Real.sqrt μ)) +
      2 * CellQ μ R R (m + 1))

lemma Damp_ge_one {s : ℕ} {a δ : ℝ} (ha : 1 ≤ a) : 1 ≤ Damp s a δ := by
  unfold Damp
  have : 1 ≤ min a (Lamp s a δ) :=
    le_min ha (by unfold Lamp; linarith [le_max_left 0 (Real.log (1 / (δ * a ^ s)))])
  linarith [Real.log_nonneg this]

/-- **thm:small 上界（有限 `p`）** -/
theorem upper_Lp_small {n0 Mq K0 a δ p : ℝ} {m : ℕ} {q0 q qt : ℝ → ℝ}
    (h : InQ n0 Mq (m + 1) q0 q) (ht : InQ n0 Mq (m + 1) q0 qt) (hn0 : 0 < n0) (hm : 4 ≤ m)
    (hq0 : ContDiff ℝ ((m + 1 : ℕ)) q0) (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0)
    (ha : Obs.a1 n0 (Mq + K0) (Mq + K0) m ≤ a) (ha2 : 2 ≤ a) (hδ0 : 0 < δ) (hp : 2 ≤ p)
    (T Tt : TS a) (hd : ∀ k, T.d k = dq q k) (hdt : ∀ k, Tt.d k = dq qt k)
    (hδ : ∀ k ∈ Icc (-a) a, ‖dq q k - dq qt k‖ ≤ δ) :
    (∫ x in (0:ℝ)..1, |T.q x - Tt.q x| ^ p) ^ (1 / p) ≤
      CupQ n0 (Mq + K0) m * δ * (p + Damp (m + 1) a δ) := by
  have hs : 3 ≤ m + 1 := by omega
  have hZ := toMed_InZ h hn0 hs hq0 hK0
  have key := upper_Lp_core h ht hn0 hm hq0 hK0 ha ha2 hδ0 hp T Tt hd hdt hδ
  have hμ := hZ.hμ
  have hQ := hZ.hQ
  have hc1 : 0 ≤ c1C n0 (Mq + K0) (Mq + K0) m := by unfold c1C Med.Ebar; positivity
  have hc5 : 0 ≤ c5C n0 (Mq + K0) (Mq + K0) m :=
    (Cdec_nonneg hZ (by exact_mod_cast h.1) (h.deriv_bound hq0 hK0)).trans (le_max_left _ _)
  have hcH : 0 ≤ cH n0 (Mq + K0) (Mq + K0) m := by
    have := cL_nonneg hZ (by exact_mod_cast h.1) (h.deriv_bound hq0 hK0); unfold cH; positivity
  have hCK : 0 ≤ CK (c1C n0 (Mq + K0) (Mq + K0) m) (c5C n0 (Mq + K0) (Mq + K0) m) := by
    unfold CK; positivity
  have hCEL : 0 ≤ CEL (c1C n0 (Mq + K0) (Mq + K0) m) (c5C n0 (Mq + K0) (Mq + K0) m)
      (1 + (Mq + K0) + cH n0 (Mq + K0) (Mq + K0) m) := by unfold CEL; positivity
  have hCell : 0 ≤ CellQ n0 (Mq + K0) (Mq + K0) (m + 1) := by
    unfold CellQ
    have : 0 ≤ Real.log (4 * (1 + Real.log (max 1 (C2Q n0 (Mq + K0) (Mq + K0) (m + 1))))) :=
      Real.log_nonneg (by linarith [Real.log_nonneg (le_max_left 1 (C2Q n0 (Mq + K0) (Mq + K0) (m + 1)))])
    have hE : 0 < Med.Ebar n0 (Mq + K0) := by unfold Med.Ebar; positivity
    positivity
  exact key.trans (arith_up hCEL hCell hδ0 hp (Damp_ge_one (by linarith)))

/-- **prop:stab（任一对截断解）**：`|q_K − q̃_K| ≤ Λ N_K(d_q − d_{q̃})` -/
theorem stab_trunc {n0 Mq K0 a : ℝ} {m : ℕ} {q0 q qt : ℝ → ℝ}
    (h : InQ n0 Mq (m + 1) q0 q) (ht : InQ n0 Mq (m + 1) q0 qt) (hn0 : 0 < n0) (hm : 4 ≤ m)
    (hq0 : ContDiff ℝ ((m + 1 : ℕ)) q0) (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0)
    (ha : Obs.a1 n0 (Mq + K0) (Mq + K0) m ≤ a)
    (T Tt : TS a) (hd : ∀ k, T.d k = dq q k) (hdt : ∀ k, Tt.d k = dq qt k) :
    ∀ x ∈ Icc (0:ℝ) 1, |T.q x - Tt.q x| ≤
      LamQ n0 (Mq + K0) m * Nk (fun k : ℝ => dq q k - dq qt k) a := by
  have hs : 3 ≤ m + 1 := by omega
  have hZ := toMed_InZ h hn0 hs hq0 hK0
  have hZt := toMed_InZ ht hn0 hs hq0 hK0
  obtain ⟨hB, hS, hC, -⟩ := Obs.chen_pkg (M := toMed h hn0 hs) T hZ (by exact_mod_cast h.1)
    (h.deriv_bound hq0 hK0) hm ha (fun k => hd k)
  obtain ⟨hBt, hSt, hCt, -⟩ := Obs.chen_pkg (M := toMed ht hn0 hs) Tt hZt (by exact_mod_cast ht.1)
    (ht.deriv_bound hq0 hK0) hm ha (fun k => hdt k)
  have ha0 : Obs.a0 n0 (Mq + K0) (Mq + K0) m ≤ a := (le_max_left _ _).trans ha
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha0
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hk00 : (0:ℝ) ∈ Icc (-a) a := ⟨by linarith, by linarith⟩
  have hc2 : 0 ≤ c2C n0 (Mq + K0) (Mq + K0) m := (norm_nonneg _).trans (hB.der_p 0 h01 0 hk00)
  have hc5 : 0 ≤ c5C n0 (Mq + K0) (Mq + K0) m :=
    (Cdec_nonneg hZ (by exact_mod_cast h.1) (h.deriv_bound hq0 hK0)).trans (le_max_left _ _)
  have hμ := hZ.hμ
  have hb : 0 < bC n0 (Mq + K0) := by unfold bC Med.Ebar; positivity
  have hQ := hZ.hQ
  have hcH : 0 ≤ cH n0 (Mq + K0) (Mq + K0) m := by
    have := cL_nonneg hZ (by exact_mod_cast h.1) (h.deriv_bound hq0 hK0); unfold cH; positivity
  have hs1 : 1 ≤ a ^ (m - 1) := one_le_pow₀ ha1
  have hn : ∀ (r : ℝ → ℝ) (U : TS a), InQ n0 Mq (m + 1) q0 r → (∀ k, U.d k = dq r k) →
      ∀ x ∈ Icc (0:ℝ) 1, 1 + U.q x ≤ 1 + (Mq + K0) + cH n0 (Mq + K0) (Mq + K0) m := by
    intro r U hr hU x hx
    have h1 := trunc_close hr hn0 hm hq0 hK0 ha U hU x hx
    have h2 : |r x| ≤ Mq + K0 := by
      have := hr.deriv_bound hq0 hK0 0 (Nat.zero_le _) x
      rwa [iteratedDeriv_zero] at this
    have h3 : cH n0 (Mq + K0) (Mq + K0) m / a ^ (m - 1) ≤ cH n0 (Mq + K0) (Mq + K0) m :=
      div_le_self hcH hs1
    linarith [(abs_le.1 h1).2, (abs_le.1 h2).2]
  have heps : eps T Tt = fun k : ℝ => dq q k - dq qt k := by
    funext k; simp only [eps, hd, hdt]
  intro x hx
  have := thm_stab T Tt hB hBt hS hSt hC hCt hm ha1 hc5 hb hc2 (hn q T h hd) (hn qt Tt ht hdt) x hx
  rw [heps] at this
  exact this

set_option maxHeartbeats 800000 in
/-- **thm:small 上界（`L^∞`）**：`|q_K − q̃_K| ≤ C δ (1 + H)`。`δ ≥ 1/K` 时用 cor:sharp 的论证，
否则用 prop:stab 与 `N_K ≤ δ(1 + log K)`。 -/
theorem upper_sup_small {n0 Mq K0 a δ : ℝ} {m : ℕ} {q0 q qt : ℝ → ℝ}
    (h : InQ n0 Mq (m + 1) q0 q) (ht : InQ n0 Mq (m + 1) q0 qt) (hn0 : 0 < n0) (hm : 4 ≤ m)
    (hq0 : ContDiff ℝ ((m + 1 : ℕ)) q0) (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0)
    (ha : kQ n0 (Mq + K0) (Mq + K0) m ≤ a) (hδ0 : 0 < δ) (hδe : δ ≤ Real.exp (-2))
    (hδk : δ ≤ 1 / kQ n0 (Mq + K0) (Mq + K0) m ^ (m - 1))
    (T Tt : TS a) (hd : ∀ k, T.d k = dq q k) (hdt : ∀ k, Tt.d k = dq qt k)
    (hδ : ∀ k ∈ Icc (-a) a, ‖dq q k - dq qt k‖ ≤ δ) :
    ∀ x ∈ Icc (0:ℝ) 1, |T.q x - Tt.q x| ≤
      max (LamQ n0 (Mq + K0) m) (3 / 2 * Cu0 n0 (Mq + K0) m) * δ *
        (1 + Hamp a δ) := by
  have hs : 3 ≤ m + 1 := by omega
  have hZ := toMed_InZ h hn0 hs hq0 hK0
  have hZt := toMed_InZ ht hn0 hs hq0 hK0
  have hkQ1 : (1:ℝ) ≤ kQ n0 (Mq + K0) (Mq + K0) m := le_max_left _ _
  have ha1 : 1 ≤ a := hkQ1.trans ha
  have hapos : 0 < a := by linarith
  have haA : Obs.a1 n0 (Mq + K0) (Mq + K0) m ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans ha
  have he2 : Real.exp (-2) < 1 := by
    have := Real.exp_lt_exp.2 (show (-2:ℝ) < 0 by norm_num); rwa [Real.exp_zero] at this
  have hδ1 : δ < 1 := lt_of_le_of_lt hδe he2
  have hlogδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_le_one_div hδ0 hδ1.le)
  have hloga : 0 ≤ Real.log a := Real.log_nonneg ha1
  have hH0 : 0 ≤ Hamp a δ := le_min hloga hlogδ
  -- 常数的符号
  obtain ⟨hB, -, -, -⟩ := Obs.chen_pkg (M := toMed h hn0 hs) T hZ (by exact_mod_cast h.1)
    (h.deriv_bound hq0 hK0) hm haA (fun k => hd k)
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hk00 : (0:ℝ) ∈ Icc (-a) a := ⟨by linarith, by linarith⟩
  have hc2 : 0 ≤ c2C n0 (Mq + K0) (Mq + K0) m := (norm_nonneg _).trans (hB.der_p 0 h01 0 hk00)
  have hμ := hZ.hμ
  have hQ := hZ.hQ
  have hb : 0 < bC n0 (Mq + K0) := by unfold bC Med.Ebar; positivity
  have hc1 : 0 ≤ c1C n0 (Mq + K0) (Mq + K0) m := by unfold c1C Med.Ebar; positivity
  have hcH : 0 ≤ cH n0 (Mq + K0) (Mq + K0) m := by
    have := cL_nonneg hZ (by exact_mod_cast h.1) (h.deriv_bound hq0 hK0); unfold cH; positivity
  have hΛ : 0 ≤ LamQ n0 (Mq + K0) m := Lam_nonneg hb hc1 hc2 (by positivity)
  have hmax1 : LamQ n0 (Mq + K0) m ≤ max (LamQ n0 (Mq + K0) m) (3 / 2 * Cu0 n0 (Mq + K0) m) :=
    le_max_left _ _
  have hmax2 : 3 / 2 * Cu0 n0 (Mq + K0) m ≤ max (LamQ n0 (Mq + K0) m) (3 / 2 * Cu0 n0 (Mq + K0) m) :=
    le_max_right _ _
  have hM0 : 0 ≤ max (LamQ n0 (Mq + K0) m) (3 / 2 * Cu0 n0 (Mq + K0) m) := hΛ.trans hmax1
  intro x hx
  rcases le_or_gt (1 / a) δ with hcase | hcase
  · -- `δ ≥ 1/K`：`H = log(1/δ)`
    have hΘ : 1 / a ^ (m - 1) ≤ δ := by
      refine le_trans ?_ hcase
      exact one_div_le_one_div_of_le hapos (le_self_pow₀ ha1 (by omega))
    have hsh := (sharp_upper h ht hn0 hm hq0 hK0 ha hΘ hδe hδk T Tt hd hdt hδ).2 x hx
    have hH : Hamp a δ = Real.log (1 / δ) := by
      unfold Hamp
      refine min_eq_right ?_
      have : 1 / δ ≤ a := by
        rw [div_le_iff₀ hδ0]; rw [div_le_iff₀ hapos] at hcase; linarith
      exact Real.log_le_log (by positivity) this
    rw [hH]
    have hX : 0 ≤ δ * Real.log (1 / δ) := mul_nonneg hδ0.le hlogδ
    calc |T.q x - Tt.q x| ≤ 3 / 2 * Cu0 n0 (Mq + K0) m * δ * Real.log (1 / δ) := hsh
      _ ≤ max (LamQ n0 (Mq + K0) m) (3 / 2 * Cu0 n0 (Mq + K0) m) * δ * Real.log (1 / δ) := by
          have := mul_le_mul_of_nonneg_right hmax2 hX
          linarith
      _ ≤ _ := by
          have := mul_nonneg hM0 hδ0.le
          nlinarith
  · -- `δ < 1/K`：`H = log K`
    have hH : Hamp a δ = Real.log a := by
      unfold Hamp
      refine min_eq_left ?_
      have : a ≤ 1 / δ := by
        rw [le_div_iff₀ hδ0]; rw [lt_div_iff₀ hapos] at hcase; linarith
      exact Real.log_le_log hapos this
    rw [hH]
    have hst := stab_trunc h ht hn0 hm hq0 hK0 haA T Tt hd hdt x hx
    have hcont : Continuous fun k : ℝ => dq q k - dq qt k := by
      have c1 := (data_continuousOn hZ).comp_continuous continuous_ofReal (fun k => by
        show (0:ℝ) ≤ ((k : ℂ)).im
        simp)
      have c2 := (data_continuousOn hZt).comp_continuous continuous_ofReal (fun k => by
        show (0:ℝ) ≤ ((k : ℂ)).im
        simp)
      exact c1.sub c2
    have hN := Nk_le hcont ha1 (fun k hk => hδ k ⟨by linarith [hk.1], hk.2⟩)
    have h1 := mul_le_mul_of_nonneg_left hN hΛ
    have h2 : 0 ≤ δ * (1 + Real.log a) := by positivity
    have h3 := mul_le_mul_of_nonneg_right hmax1 h2
    calc |T.q x - Tt.q x| ≤ LamQ n0 (Mq + K0) m * Nk (fun k : ℝ => dq q k - dq qt k) a := hst
      _ ≤ LamQ n0 (Mq + K0) m * (δ * (1 + Real.log a)) := h1
      _ ≤ max (LamQ n0 (Mq + K0) m) (3 / 2 * Cu0 n0 (Mq + K0) m) * (δ * (1 + Real.log a)) := h3
      _ = _ := by ring

end PaperVerify.IM1

#print axioms PaperVerify.IM1.upper_Lp_small
#print axioms PaperVerify.IM1.stab_trunc
#print axioms PaperVerify.IM1.upper_sup_small
