import PaperVerify.IM1Chi

/-!
# **thm:small**

`c δ (D + min{p,H}) ≤ W_p(K,δ) ≤ C δ (D + min{p,H})`（`2 ≤ p < ∞`），以及 `p = ∞` 时
`c δ (D + H) ≤ W_∞ ≤ C δ (D + H)`；`K ≥ K_*`，`0 < δ ≤ δ_*`。上界不需要内部条件（`thm_small_upper`）。

`W_p` 用 `IM1Defs` 中的定义（`eLpNorm` 于 `(0,1]`，数据条件在 `[0,K]` 上）。由数据的共轭对称
`d(−k) = conj d(k)`，`[0,K]` 上的条件等价于 `[−K,K]` 上的条件（`data_sym`）。
-/

open Complex Set MeasureTheory
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen PaperVerify.Chen.Obs
open scoped ENNReal ComplexConjugate

namespace PaperVerify.IM1

variable {n0 Mq K0 : ℝ} {m : ℕ} {q0 : ℝ → ℝ}

lemma dq_neg {q : ℝ → ℝ} (h : InQ n0 Mq (m + 1) q0 q) (hn0 : 0 < n0) (hm : 2 ≤ m)
    (hq0 : ContDiff ℝ ((m + 1 : ℕ)) q0) (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0)
    (k : ℝ) : dq q (-k) = conj (dq q k) := by
  have hs : 3 ≤ m + 1 := by omega
  have hZ := toMed_InZ h hn0 hs hq0 hK0
  unfold dq
  rw [ofReal_neg]
  exact pz_neg (toMed h hn0 hs).qc (UHP.hN hZ) (UHP.hqN hZ) k ⟨le_rfl, zero_le_one⟩

lemma data_sym {q qt : ℝ → ℝ} (h : InQ n0 Mq (m + 1) q0 q) (ht : InQ n0 Mq (m + 1) q0 qt)
    (hn0 : 0 < n0) (hm : 2 ≤ m) (hq0 : ContDiff ℝ ((m + 1 : ℕ)) q0)
    (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0) {K δ : ℝ}
    (hd : ∀ k ∈ Icc (0:ℝ) K, ‖dq q k - dq qt k‖ ≤ δ) :
    ∀ k ∈ Icc (-K) K, ‖dq q k - dq qt k‖ ≤ δ := by
  intro k hk
  rcases le_total 0 k with h0 | h0
  · exact hd k ⟨h0, hk.2⟩
  · have := hd (-k) ⟨by linarith, by linarith [hk.1]⟩
    rw [dq_neg h hn0 hm hq0 hK0, dq_neg ht hn0 hm hq0 hK0, ← map_sub, RCLike.norm_conj] at this
    exact this

/-- 由一对截断解得到 `W_p` 集合中的元素 -/
lemma mem_WpSet {q qt : ℝ → ℝ} (h : InQ n0 Mq (m + 1) q0 q) (ht : InQ n0 Mq (m + 1) q0 qt)
    {K δ : ℝ} (hd : ∀ k : ℝ, |k| ≤ K → ‖dq q k - dq qt k‖ ≤ δ) (T Tt : TS K)
    (hT : ∀ k, T.d k = dq q k) (hTt : ∀ k, Tt.d k = dq qt k) (p : ℝ≥0∞) :
    (eLpNorm (fun x => T.q x - Tt.q x) p μ01).toReal ∈ WpSet n0 Mq (m + 1) q0 K δ p :=
  ⟨q, qt, T.q, Tt.q, h, ht, fun k hk => hd k (by rw [abs_of_nonneg hk.1]; exact hk.2),
    ⟨T, hT, fun _ _ => rfl⟩, ⟨Tt, hTt, fun _ _ => rfl⟩, rfl⟩

/-- `W_p` 集合中的元素都来自截断解 -/
lemma WpSet_elim {K δ : ℝ} {p : ℝ≥0∞} {r : ℝ} (hr : r ∈ WpSet n0 Mq (m + 1) q0 K δ p) :
    ∃ q qt : ℝ → ℝ, InQ n0 Mq (m + 1) q0 q ∧ InQ n0 Mq (m + 1) q0 qt ∧
      (∀ k ∈ Icc (0:ℝ) K, ‖dq q k - dq qt k‖ ≤ δ) ∧ ∃ T Tt : TS K, (∀ k, T.d k = dq q k) ∧
        (∀ k, Tt.d k = dq qt k) ∧ r = (eLpNorm (fun x => T.q x - Tt.q x) p μ01).toReal := by
  obtain ⟨q, qt, qK, qtK, h, ht, hd, ⟨T, hT, hTq⟩, ⟨Tt, hTt, hTtq⟩, rfl⟩ := hr
  refine ⟨q, qt, h, ht, hd, T, Tt, hT, hTt, ?_⟩
  congr 1
  apply eLpNorm_congr_ae
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  exact ae_of_all _ fun x hx => by
    simp only [hTq x (Ioc_subset_Icc_self hx), hTtq x (Ioc_subset_Icc_self hx)]

lemma CsmQ_pos (μ R : ℝ) (m : ℕ) : 0 < CsmQ μ R m := by
  have h1 : (1:ℝ) ≤ Cu0 μ R m := le_max_right _ _
  have h2 : 3 / 2 * Cu0 μ R m ≤ CsmQ μ R m := (le_max_right _ _).trans (le_max_right _ _)
  linarith

/-- **thm:small，上界（`W_p` 形式，不需要内部条件）** -/
theorem thm_small_upper (cd : ClassData n0 Mq (m + 1) q0) (hm : 4 ≤ m)
    (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0) {K δ : ℝ}
    (hK : kQ n0 (Mq + K0) (Mq + K0) m ≤ K) (hK2 : 2 ≤ K) (hδ0 : 0 < δ)
    (hδe : δ ≤ Real.exp (-2)) (hδk : δ ≤ 1 / kQ n0 (Mq + K0) (Mq + K0) m ^ (m - 1)) :
    (∀ p : ℝ, 2 ≤ p → BddAbove (WpSet n0 Mq (m + 1) q0 K δ (ENNReal.ofReal p)) ∧
      Wp n0 Mq (m + 1) q0 K δ (ENNReal.ofReal p) ≤
        CsmQ n0 (Mq + K0) m * δ * (Damp (m + 1) K δ + min p (Hamp K δ))) ∧
    BddAbove (WpSet n0 Mq (m + 1) q0 K δ ⊤) ∧
    Wp n0 Mq (m + 1) q0 K δ ⊤ ≤ CsmQ n0 (Mq + K0) m * δ * (Damp (m + 1) K δ + Hamp K δ) := by
  have hn0 := cd.n0_pos
  have hq0 : ContDiff ℝ ((m + 1 : ℕ)) q0 := cd.q0_smooth
  have hC := CsmQ_pos n0 (Mq + K0) m
  have hD1 : 1 ≤ Damp (m + 1) K δ := Damp_ge_one (by linarith)
  have he2 : Real.exp (-2) < 1 := by
    have := Real.exp_lt_exp.2 (show (-2:ℝ) < 0 by norm_num); rwa [Real.exp_zero] at this
  have hH0 : 0 ≤ Hamp K δ :=
    le_min (Real.log_nonneg (by linarith)) (Real.log_nonneg (one_le_one_div hδ0 (by linarith)))
  -- 对 `W_p` 集合的每个元素
  have key : ∀ (p : ℝ≥0∞) (r : ℝ), r ∈ WpSet n0 Mq (m + 1) q0 K δ p →
      ∃ q qt : ℝ → ℝ, ∃ T Tt : TS K, InQ n0 Mq (m + 1) q0 q ∧ InQ n0 Mq (m + 1) q0 qt ∧
        (∀ k, T.d k = dq q k) ∧ (∀ k, Tt.d k = dq qt k) ∧
        (∀ k ∈ Icc (-K) K, ‖dq q k - dq qt k‖ ≤ δ) ∧
        r = (eLpNorm (fun x => T.q x - Tt.q x) p μ01).toReal := by
    intro p r hr
    obtain ⟨q, qt, h, ht, hd, T, Tt, hT, hTt, rfl⟩ := WpSet_elim hr
    exact ⟨q, qt, T, Tt, h, ht, hT, hTt, data_sym h ht hn0 (by omega) hq0 hK0 hd, rfl⟩
  have hfin : ∀ p : ℝ, 2 ≤ p → ∀ r ∈ WpSet n0 Mq (m + 1) q0 K δ (ENNReal.ofReal p),
      r ≤ CsmQ n0 (Mq + K0) m * δ * (Damp (m + 1) K δ + min p (Hamp K δ)) := by
    intro p hp r hr
    obtain ⟨q, qt, T, Tt, h, ht, hT, hTt, hd, rfl⟩ := key _ r hr
    have hu := (upper_small h ht hn0 hm hq0 hK0 hK hK2 hδ0 hδe hδk T Tt hT hTt hd).1 p hp
    rw [eLpNorm_toReal_eq (f := fun x => T.q x - Tt.q x) (T.cq.sub Tt.cq) (by linarith)]
    exact hu
  have htop : ∀ r ∈ WpSet n0 Mq (m + 1) q0 K δ ⊤,
      r ≤ CsmQ n0 (Mq + K0) m * δ * (Damp (m + 1) K δ + Hamp K δ) := by
    intro r hr
    obtain ⟨q, qt, T, Tt, h, ht, hT, hTt, hd, rfl⟩ := key _ r hr
    have hu := (upper_small h ht hn0 hm hq0 hK0 hK hK2 hδ0 hδe hδk T Tt hT hTt hd).2
    exact eLpNorm_le_sup (f := fun x => T.q x - Tt.q x) (T.cq.sub Tt.cq)
      (mul_nonneg (mul_nonneg hC.le hδ0.le) (by linarith)) hu ⊤
  refine ⟨fun p hp => ⟨⟨_, hfin p hp⟩, Real.sSup_le (hfin p hp) ?_⟩, ⟨_, htop⟩,
    Real.sSup_le htop (mul_nonneg (mul_nonneg hC.le hδ0.le) (by linarith))⟩
  have : 0 ≤ min p (Hamp K δ) := le_min (by linarith) hH0
  exact mul_nonneg (mul_nonneg hC.le hδ0.le) (by linarith)

lemma sqrt_eq_L2 {f : ℝ → ℝ} (hf : Continuous f) :
    Real.sqrt (∫ x in (0:ℝ)..1, f x ^ 2) = (eLpNorm f (ENNReal.ofReal 2) μ01).toReal := by
  rw [eLpNorm_toReal_eq hf (by norm_num), Real.sqrt_eq_rpow]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  show f x ^ 2 = |f x| ^ (2:ℝ)
  rw [Real.rpow_two, sq_abs]

set_option maxHeartbeats 2000000 in
/-- **thm:small**（内部条件下的双边估计） -/
theorem thm_small (cd : ClassData n0 Mq (m + 1) q0) (hint : Interior n0 Mq (m + 1) q0)
    (hm : 4 ≤ m) (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0) :
    ∃ Kst δst c C : ℝ, 0 < δst ∧ 0 < c ∧ 0 < C ∧ ∀ K δ : ℝ, Kst ≤ K → 0 < δ → δ ≤ δst →
      (∀ p : ℝ, 2 ≤ p →
        c * δ * (Damp (m + 1) K δ + min p (Hamp K δ)) ≤ Wp n0 Mq (m + 1) q0 K δ (ENNReal.ofReal p) ∧
        Wp n0 Mq (m + 1) q0 K δ (ENNReal.ofReal p) ≤
          C * δ * (Damp (m + 1) K δ + min p (Hamp K δ))) ∧
      (c * δ * (Damp (m + 1) K δ + Hamp K δ) ≤ Wp n0 Mq (m + 1) q0 K δ ⊤ ∧
        Wp n0 Mq (m + 1) q0 K δ ⊤ ≤ C * δ * (Damp (m + 1) K δ + Hamp K δ)) := by
  have hn0 := cd.n0_pos
  have hMq := cd.M_pos
  have hq0 : ContDiff ℝ ((m + 1 : ℕ)) q0 := cd.q0_smooth
  obtain ⟨χ, Kχ, hKχ, hχ, hχ1, hχb, hχs, hχ0, hχle⟩ := chi_exists (m + 1)
  obtain ⟨K2, δ2, c2, hδ2, hc2, hS2⟩ := step2_lower (a0 := 1 / 8) (xs := 1 / 2) hn0 hMq hm hq0 hK0
    hint hχ hχ1 hχb hχs hχ0 hχle hKχ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨K3, X3, c3, hc3, hS3⟩ := step3_lower cd hint hm hK0
  set R := Mq + K0 with hR
  set kq := kQ n0 R R m with hkq
  set LX := 1 + max 0 (Real.log X3) with hLX
  have hLX1 : 1 ≤ LX := by rw [hLX]; linarith [le_max_left 0 (Real.log X3)]
  set cD := min c3 (c2 / LX) with hcD
  have hcD : 0 < cD := lt_min hc3 (div_pos hc2 (by linarith))
  set c := min c2 cD / 2 with hc
  have hcp : 0 < c := by rw [hc]; exact div_pos (lt_min hc2 hcD) two_pos
  have hkq1 : (1:ℝ) ≤ kq := le_max_left _ _
  refine ⟨max (max kq 2) (max (max K2 K3) (Real.exp 1)),
    min (min (Real.exp (-2)) (1 / kq ^ (m - 1))) δ2, c, CsmQ n0 R m,
    lt_min (lt_min (Real.exp_pos _) (div_pos one_pos (pow_pos (by linarith) _))) hδ2, hcp, CsmQ_pos _ _ _,
    fun K δ hK hδ hδs => ?_⟩
  have hKkq : kq ≤ K := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
  have hK2 : 2 ≤ K := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have hKK2 : K2 ≤ K := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hK
  have hKK3 : K3 ≤ K := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hK
  have hKe : Real.exp 1 ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  have hδe : δ ≤ Real.exp (-2) := hδs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδk : δ ≤ 1 / kq ^ (m - 1) := hδs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ2' : δ ≤ δ2 := hδs.trans (min_le_right _ _)
  have hobs : max (Obs.a0 n0 R R m) (Ex.a6 n0 R R m) ≤ K := by
    refine max_le ?_ ?_
    · exact ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hKkq)
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans hKkq
  have hup := thm_small_upper (K0 := K0) cd hm hK0 hKkq hK2 hδ hδe hδk
  -- `H ≥ 1`，`D ≥ 1`
  have hH1 : 1 ≤ Hamp K δ := by
    show 1 ≤ min (Real.log K) (Real.log (1 / δ))
    refine le_min ?_ ?_
    · rw [Real.le_log_iff_exp_le (by linarith)]; exact hKe
    · rw [Real.le_log_iff_exp_le (by positivity), one_div, le_inv_comm₀ (Real.exp_pos 1) hδ,
        ← Real.exp_neg]
      exact hδe.trans (Real.exp_le_exp.2 (by norm_num))
  have hD1 : 1 ≤ Damp (m + 1) K δ := Damp_ge_one (by linarith)
  -- Step 2 给出的元素
  have hW2 : ∀ p : ℝ, 2 ≤ p → ∀ pp : ℝ≥0∞, ENNReal.ofReal p ≤ pp →
      BddAbove (WpSet n0 Mq (m + 1) q0 K δ pp) →
      c2 * δ * min p (Hamp K δ) ≤ Wp n0 Mq (m + 1) q0 K δ pp := by
    intro p hp pp hpp hB
    obtain ⟨q, qt, hq, hqt, hd, T, Tt, hT, hTt, hv⟩ := hS2 K hKK2 δ hδ hδ2' p hp
    have hmem := mem_WpSet hq hqt (fun k _ => hd k) T Tt hT hTt pp
    exact hv.trans ((eLpNorm_mono_exp (f := fun x => T.q x - Tt.q x) (T.cq.sub Tt.cq) hpp).trans
      (le_csSup hB hmem))
  -- `D` 部分
  have hWD : ∀ pp : ℝ≥0∞, ENNReal.ofReal 2 ≤ pp → BddAbove (WpSet n0 Mq (m + 1) q0 K δ pp) →
      cD * δ * Damp (m + 1) K δ ≤ Wp n0 Mq (m + 1) q0 K δ pp := by
    intro pp hpp hB
    by_cases hX : X3 ≤ min K (Lamp (m + 1) K δ)
    · obtain ⟨q, qt, hq, hqt, hd, hall⟩ := hS3 K δ hKK3 hδ hX
      obtain ⟨T, hT, -⟩ := prop_obs hq hn0 hm hq0 hK0 hobs
      obtain ⟨Tt, hTt, -⟩ := prop_obs hqt hn0 hm hq0 hK0 hobs
      have hv := hall T Tt hT hTt
      rw [sqrt_eq_L2 (f := fun x => T.q x - Tt.q x) (T.cq.sub Tt.cq)] at hv
      have hmem := mem_WpSet hq hqt hd T Tt hT hTt pp
      have h1 : cD * δ * Damp (m + 1) K δ ≤ c3 * δ * Damp (m + 1) K δ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hδ.le) (by linarith)
      exact h1.trans (hv.trans ((eLpNorm_mono_exp (f := fun x => T.q x - Tt.q x)
        (T.cq.sub Tt.cq) hpp).trans (le_csSup hB hmem)))
    · push_neg at hX
      have hmin1 : 1 ≤ min K (Lamp (m + 1) K δ) := le_min (by linarith) (Lamp_ge_one _ _ _)
      have hDle : Damp (m + 1) K δ ≤ LX := by
        show 1 + Real.log (min K (Lamp (m + 1) K δ)) ≤ LX
        rw [hLX]
        have := Real.log_le_log (by linarith) hX.le
        linarith [le_max_right 0 (Real.log X3)]
      have h2 := hW2 2 le_rfl pp hpp hB
      have hm2 : 1 ≤ min 2 (Hamp K δ) := le_min (by norm_num) hH1
      have h3 : c2 * δ ≤ c2 * δ * min 2 (Hamp K δ) := by
        have : 0 ≤ c2 * δ := mul_nonneg hc2.le hδ.le
        nlinarith
      have h4 : cD * δ * Damp (m + 1) K δ ≤ c2 * δ := by
        have h5 : cD ≤ c2 / LX := min_le_right _ _
        have h6 : cD * Damp (m + 1) K δ ≤ c2 := by
          calc cD * Damp (m + 1) K δ ≤ c2 / LX * LX :=
                mul_le_mul h5 hDle (by linarith) (div_pos hc2 (by linarith)).le
            _ = c2 := by field_simp
        have := mul_le_mul_of_nonneg_right h6 hδ.le
        linarith
      linarith
  have hcc2 : c ≤ c2 / 2 := by rw [hc]; linarith [min_le_left c2 cD]
  have hccD : c ≤ cD / 2 := by rw [hc]; linarith [min_le_right c2 cD]
  constructor
  · intro p hp
    obtain ⟨hB, hU⟩ := hup.1 p hp
    refine ⟨?_, hU⟩
    have hpp : ENNReal.ofReal 2 ≤ ENNReal.ofReal p := ENNReal.ofReal_le_ofReal hp
    have a1 := hW2 p hp _ le_rfl hB
    have a2 := hWD _ hpp hB
    have hP : 0 ≤ min p (Hamp K δ) := le_min (by linarith) (by linarith)
    have b1 : c * δ * min p (Hamp K δ) ≤ c2 / 2 * δ * min p (Hamp K δ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc2 hδ.le) hP
    have b2 : c * δ * Damp (m + 1) K δ ≤ cD / 2 * δ * Damp (m + 1) K δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hccD hδ.le) (by linarith)
    linarith
  · obtain ⟨hB, hU⟩ := hup.2
    refine ⟨?_, hU⟩
    have hpH : 2 ≤ max 2 (Hamp K δ) := le_max_left _ _
    have a1 := hW2 (max 2 (Hamp K δ)) hpH ⊤ le_top hB
    rw [min_eq_right (le_max_right _ _)] at a1
    have a2 := hWD ⊤ le_top hB
    have b1 : c * δ * Hamp K δ ≤ c2 / 2 * δ * Hamp K δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc2 hδ.le) (by linarith)
    have b2 : c * δ * Damp (m + 1) K δ ≤ cD / 2 * δ * Damp (m + 1) K δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hccD hδ.le) (by linarith)
    linarith

end PaperVerify.IM1

#print axioms PaperVerify.IM1.thm_small_upper
#print axioms PaperVerify.IM1.thm_small
