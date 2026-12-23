import PaperVerify.IM1Lead4

/-!
# thm:lead（五）：稠密性、`𝔄_p > 0` 与定理 2

* `dense_flat`：严格容许、在入口段平坦的背景在 `𝒬` 中一致稠密
  （论文：`q` 与 `q₁` 的凸组合 + 截断；这里对凸组合 `q_τ` 所在的小类用 `flat_background`）；
* `Uq_norm_pos`：`U_q(0) = 1 + q(0) > 0` ⇒ `‖U_q‖_p > 0`；
* `Ap_flat`：对每个 `ε > 0` 有平坦背景 `q_b`，`(2/π)‖U_{q_b}‖_p ≥ 𝔄_p − ε`（用 (eq:Ucont)）；
* `thm_lead`：`0 < 𝔄_p ≤ (2/π)C_U`，且 `K → ∞`、`D → ∞` 时 `W_p/(δD) → 𝔄_p`。
-/

open Complex Real MeasureTheory Set Filter Topology intervalIntegral
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen PaperVerify.Chen.Obs
open scoped ENNReal

namespace PaperVerify.IM1

variable {n0 Mq K0 : ℝ} {m : ℕ} {q0 : ℝ → ℝ}

lemma iteratedDeriv_zero_fun (j : ℕ) (x : ℝ) : iteratedDeriv j (fun _ : ℝ => (0:ℝ)) x = 0 := by
  rw [iteratedDeriv_const]; split_ifs <;> rfl

/-- 平坦背景的稠密性 -/
theorem dense_flat {s : ℕ} (cd : ClassData n0 Mq s q0) (hint : Interior n0 Mq s q0) {q : ℝ → ℝ}
    (hq : InQ n0 Mq s q0 q) {η : ℝ} (hη : 0 < η) :
    ∃ qb : ℝ → ℝ, ∃ r0 M' n' : ℝ, 0 < r0 ∧ r0 ≤ 1 ∧ (∀ t ∈ Icc (0:ℝ) r0, qb t = 0) ∧
      InQ n0 Mq s q0 qb ∧ M' < Mq ∧ n0 < n' ∧
      (∀ j ≤ s, ∀ x, |iteratedDeriv j (fun y => qb y - q0 y) x| ≤ M') ∧ (∀ x, n' ≤ 1 + qb x) ∧
      ∀ x, |qb x - q x| ≤ η := by
  obtain ⟨q1, c0, hc0, hq1, hq1M, hq1n⟩ := hint
  have hn0 := cd.n0_pos
  have hn01 := cd.n0_lt
  have hM := cd.M_pos
  obtain ⟨τ, hτd⟩ : ∃ t, t = min (min (1 / 2) (η / (3 * Mq))) ((1 - n0) / c0) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by
    rw [hτd]; exact lt_min (lt_min (by norm_num) (by positivity)) (div_pos (by linarith) hc0)
  have hτh : τ ≤ 1 / 2 := by rw [hτd]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hτη : τ ≤ η / (3 * Mq) := by rw [hτd]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hτc : τ * c0 ≤ 1 - n0 := by
    have : τ ≤ (1 - n0) / c0 := by rw [hτd]; exact min_le_right _ _
    rwa [le_div_iff₀ hc0] at this
  set qt : ℝ → ℝ := fun x => (1 - τ) * q x + τ * q1 x with hqt
  have hqtc : ContDiff ℝ s qt := (contDiff_const.mul hq.1).add (contDiff_const.mul hq1.1)
  have hqts : ∀ x, x ∉ Icc (0:ℝ) 1 → qt x = 0 := fun x hx => by
    show (1 - τ) * q x + τ * q1 x = 0; rw [hq.2.1 x hx, hq1.2.1 x hx]; ring
  have hqtlb : ∀ x, n0 + τ * c0 ≤ 1 + qt x := fun x => by
    show n0 + τ * c0 ≤ 1 + ((1 - τ) * q x + τ * q1 x)
    have a1 := hq.2.2.2 x
    have a2 := hq1n x
    have a3 : (1 - τ) * n0 ≤ (1 - τ) * (1 + q x) := mul_le_mul_of_nonneg_left a1 (by linarith)
    have a4 : τ * (n0 + c0) ≤ τ * (1 + q1 x) := mul_le_mul_of_nonneg_left a2 hτ0.le
    linarith
  set n0' := n0 + τ * c0 / 2 with hn0'
  set M'' := τ * Mq / 4 with hM''
  have hzero : ∀ j ≤ s, ∀ x, |iteratedDeriv j (fun y => qt y - qt y) x| ≤ M'' / 2 := fun j _ x => by
    rw [show (fun y => qt y - qt y) = fun _ => (0:ℝ) from funext fun y => sub_self _,
      iteratedDeriv_zero_fun]
    simp only [abs_zero]; positivity
  have cd' : ClassData n0' M'' s qt :=
    { n0_pos := by positivity
      n0_lt := by rw [hn0']; have := mul_pos hτ0 hc0; linarith
      s_ge := cd.s_ge
      M_pos := by positivity
      q0_smooth := hqtc
      q0_supp := hqts
      q0_lb := fun x => by have := hqtlb x; have := mul_pos hτ0 hc0; rw [hn0']; linarith }
  have hint' : Interior n0' M'' s qt := by
    refine ⟨qt, τ * c0 / 2, by positivity,
      ⟨hqtc, hqts, fun j hj x => (hzero j hj x).trans (by have := mul_pos hτ0 hM; linarith [hM'']),
        fun x => ?_⟩, hzero, fun x => ?_⟩
    · have := hqtlb x; have := mul_pos hτ0 hc0; rw [hn0']; linarith
    · have := hqtlb x; rw [hn0']; linarith
  obtain ⟨qb, r0, hr0, hr01, hflat, hqbQ', M3, hM3, n3, hn3, hM3b, hn3b⟩ := flat_background cd' hint'
  -- 回到原来的类
  have hdec : ∀ j ≤ s, ∀ x, |iteratedDeriv j (fun y => qb y - q0 y) x| ≤ M3 + (Mq - τ * Mq / 2) := by
    intro j hj x
    have c1 : ContDiff ℝ j (fun y => qb y - qt y) := (hqbQ'.1.sub hqtc).of_le (by exact_mod_cast hj)
    have c2 : ContDiff ℝ j (fun y => (1 - τ) * (q y - q0 y)) :=
      (contDiff_const.mul (hq.1.sub cd.q0_smooth)).of_le (by exact_mod_cast hj)
    have c3 : ContDiff ℝ j (fun y => τ * (q1 y - q0 y)) :=
      (contDiff_const.mul (hq1.1.sub cd.q0_smooth)).of_le (by exact_mod_cast hj)
    rw [show (fun y => qb y - q0 y) = (fun y => qb y - qt y) +
        ((fun y => (1 - τ) * (q y - q0 y)) + (fun y => τ * (q1 y - q0 y))) by
        funext y; simp only [Pi.add_apply, hqt]; ring,
      iteratedDeriv_add c1.contDiffAt (show ContDiff ℝ j ((fun y => (1 - τ) * (q y - q0 y)) +
        (fun y => τ * (q1 y - q0 y))) from c2.add c3).contDiffAt,
      iteratedDeriv_add c2.contDiffAt c3.contDiffAt,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
    have a1 := hM3b j hj x
    have a2 := hq.2.2.1 j hj x
    have a3 := hq1M j hj x
    have b2 : |(1 - τ) * iteratedDeriv j (fun y => q y - q0 y) x| ≤ (1 - τ) * Mq := by
      rw [abs_mul, abs_of_nonneg (by linarith)]; exact mul_le_mul_of_nonneg_left a2 (by linarith)
    have b3 : |τ * iteratedDeriv j (fun y => q1 y - q0 y) x| ≤ τ * (Mq / 2) := by
      rw [abs_mul, abs_of_pos hτ0]; exact mul_le_mul_of_nonneg_left a3 hτ0.le
    calc _ ≤ |iteratedDeriv j (fun y => qb y - qt y) x| +
          |(1 - τ) * iteratedDeriv j (fun y => q y - q0 y) x + τ * iteratedDeriv j (fun y => q1 y - q0 y) x| :=
          abs_add_le _ _
      _ ≤ M3 + ((1 - τ) * Mq + τ * (Mq / 2)) := add_le_add a1 ((abs_add_le _ _).trans (add_le_add b2 b3))
      _ = _ := by ring
  have hM'lt : M3 + (Mq - τ * Mq / 2) < Mq := by
    have : τ * Mq / 4 < τ * Mq / 2 := by have := mul_pos hτ0 hM; linarith
    linarith
  have hn' : n0 < n3 := by
    have : 0 < τ * c0 / 2 := by positivity
    linarith
  refine ⟨qb, r0, M3 + (Mq - τ * Mq / 2), n3, hr0, hr01, hflat,
    ⟨hqbQ'.1, hqbQ'.2.1, fun j hj x => (hdec j hj x).trans hM'lt.le, fun x => by linarith [hn3b x]⟩,
    hM'lt, hn', hdec, hn3b, fun x => ?_⟩
  -- 一致接近
  have a1 : |qb x - qt x| ≤ M3 := by
    have := hM3b 0 (Nat.zero_le _) x
    rwa [iteratedDeriv_zero] at this
  have a2 : |q x - q0 x| ≤ Mq := by
    have := hq.2.2.1 0 (Nat.zero_le _) x
    rwa [iteratedDeriv_zero] at this
  have a3 : |q1 x - q0 x| ≤ Mq / 2 := by
    have := hq1M 0 (Nat.zero_le _) x
    rwa [iteratedDeriv_zero] at this
  have a4 : |qt x - q x| ≤ τ * (Mq / 2 + Mq) := by
    have e : qt x - q x = τ * ((q1 x - q0 x) - (q x - q0 x)) := by simp only [hqt]; ring
    rw [e, abs_mul, abs_of_pos hτ0]
    refine mul_le_mul_of_nonneg_left ?_ hτ0.le
    exact (abs_sub _ _).trans (add_le_add a3 a2)
  have a5 : τ * (3 * Mq) ≤ η := by rwa [le_div_iff₀ (by positivity)] at hτη
  have e : qb x - q x = (qb x - qt x) + (qt x - q x) := by ring
  rw [e]
  have := abs_add_le (qb x - qt x) (qt x - q x)
  have : M3 < τ * Mq / 4 := hM3
  have := mul_pos hτ0 hM
  linarith

/-- `‖U_q‖_p > 0` -/
lemma Uq_norm_pos {M : Med} {μ Q K : ℝ} (hG : Good μ Q K m M) (hm : 4 ≤ m) {p : ℝ≥0∞}
    (hp : 1 ≤ p) : 0 < (eLpNorm (Uq M) p μ01).toReal := by
  obtain ⟨hZ, hq, hK⟩ := hG
  have hUc := (Uq_spec hZ hq hK hm).1
  have hU0 : Uq M 0 = 1 + M.q 0 := Uq_zero hZ hq hK hm
  have hpos : μ ≤ Uq M 0 := by rw [hU0]; exact hZ.lb 0
  have hμ := hZ.hμ
  have hev : ∀ᶠ x in 𝓝 (0:ℝ), μ / 2 < Uq M x := by
    have := hUc.tendsto 0
    exact (tendsto_order.1 this).1 _ (by linarith)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set d := min (r / 2) 1 with hd
  have hd0 : 0 < d := lt_min (by linarith) one_pos
  have hd1 : d ≤ 1 := min_le_right _ _
  have hin : ∀ x ∈ Icc (0:ℝ) d, μ / 2 ≤ |Uq M x| := fun x hx => by
    have : dist x 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
      exact lt_of_le_of_lt hx.2 ((min_le_left _ _).trans_lt (by linarith))
    have := hball this
    rw [abs_of_pos (by linarith)]; linarith
  have hI := int01_le_eLpNorm hUc hp
  have hint : IntervalIntegrable (fun t => |Uq M t|) volume 0 d := hUc.abs.intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun t => |Uq M t|) volume d 1 := hUc.abs.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hint hint2] at hI
  have h1 : ∫ t in (0:ℝ)..d, μ / 2 ≤ ∫ t in (0:ℝ)..d, |Uq M t| :=
    intervalIntegral.integral_mono_on hd0.le intervalIntegrable_const hint hin
  have h2 : 0 ≤ ∫ t in d..1, |Uq M t| := intervalIntegral.integral_nonneg hd1 fun t _ => abs_nonneg _
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  have : 0 < d * (μ / 2) := by positivity
  linarith

/-- `(2/π)‖U_{q_b}‖_p` 在平坦背景上的上确界等于 `𝔄_p` -/
theorem Ap_flat (cd : ClassData n0 Mq (m + 1) q0) (hint : Interior n0 Mq (m + 1) q0) (hm : 4 ≤ m)
    (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0) {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ qb : ℝ → ℝ, ∃ r0 M' n' : ℝ, ∃ hqbQ : InQ n0 Mq (m + 1) q0 qb, 0 < r0 ∧ r0 ≤ 1 ∧
      (∀ t ∈ Icc (0:ℝ) r0, qb t = 0) ∧ M' < Mq ∧ n0 < n' ∧
      (∀ j ≤ m + 1, ∀ x, |iteratedDeriv j (fun y => qb y - q0 y) x| ≤ M') ∧ (∀ x, n' ≤ 1 + qb x) ∧
      Ap cd p - ε ≤ 2 / π * (eLpNorm (Uq (toMed hqbQ cd.n0_pos (cd_s3 cd))) (ENNReal.ofReal p) μ01).toReal := by
  have hn0 := cd.n0_pos
  have hπ : (0:ℝ) < 2 / π := div_pos two_pos Real.pi_pos
  set S := {r | ∃ q, ∃ h : InQ n0 Mq (m + 1) q0 q,
    r = (eLpNorm (Uq (toMed h cd.n0_pos (cd_s3 cd))) (ENNReal.ofReal p) μ01).toReal} with hS
  have h00 : InQ n0 Mq (m + 1) q0 q0 := by
    refine ⟨cd.q0_smooth, cd.q0_supp, fun j _ x => ?_, cd.q0_lb⟩
    rw [show (fun y => q0 y - q0 y) = fun _ => (0:ℝ) from funext fun y => sub_self _,
      iteratedDeriv_zero_fun]
    simp [cd.M_pos.le]
  have hne : S.Nonempty := ⟨_, q0, h00, rfl⟩
  have hbd : BddAbove S := ⟨CU n0 (Mq + K0) (Mq + K0) m, by
    rintro r ⟨q', h', rfl⟩
    obtain ⟨hZ, hq, hK⟩ := good_of_InQ cd h' hK0
    exact Uq_Lp hZ hq hK hm _⟩
  have hAp : Ap cd p = 2 / π * sSup S := rfl
  obtain ⟨r, ⟨q, hq, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne
    (show sSup S - ε / 2 / (2 / π) < sSup S by have := div_pos (half_pos hε) hπ; linarith)
  -- 选 `ρ`
  have hG := good_of_InQ cd hq hK0
  set θ := ((m:ℝ) - 3) / ((m:ℝ) + 1) with hθ
  have hm4 : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
  set C := |CUc n0 (Mq + K0) (Mq + K0) m| + 1 with hC
  have hC0 : 0 < C := by positivity
  obtain ⟨ρ, hρd⟩ : ∃ r, r = min 1 ((ε / 2 / (2 / π) / C) ^ (1 / θ)) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by
    rw [hρd]; exact lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _)
  have hρ1 : ρ ≤ 1 := by rw [hρd]; exact min_le_left _ _
  have hρθ : ρ ^ θ ≤ ε / 2 / (2 / π) / C := by
    have a1 : ρ ^ θ ≤ ((ε / 2 / (2 / π) / C) ^ (1 / θ)) ^ θ :=
      Real.rpow_le_rpow hρ0.le (by rw [hρd]; exact min_le_right _ _) hθ0.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hθ0.ne', Real.rpow_one] at a1
  obtain ⟨qb, r0, M', n', hr0, hr01, hflat, hqbQ, hM'lt, hn'gt, hM'b, hn'b, hclose⟩ :=
    dense_flat cd hint hq hρ0
  refine ⟨qb, r0, M', n', hqbQ, hr0, hr01, hflat, hM'lt, hn'gt, hM'b, hn'b, ?_⟩
  have hGb := good_of_InQ cd hqbQ hK0
  have hpw : ∀ x ∈ Icc (0:ℝ) 1, |Uq (toMed hq cd.n0_pos (cd_s3 cd)) x - Uq (toMed hqbQ cd.n0_pos (cd_s3 cd)) x| ≤
      CUc n0 (Mq + K0) (Mq + K0) m * ρ ^ θ := fun x hx =>
    Ucont hG hGb hm hρ0 hρ1 (fun y _ => hclose y) hx
  have hC1 : CUc n0 (Mq + K0) (Mq + K0) m * ρ ^ θ ≤ C * ρ ^ θ :=
    mul_le_mul_of_nonneg_right (by rw [hC]; linarith [le_abs_self (CUc n0 (Mq + K0) (Mq + K0) m)])
      (Real.rpow_nonneg hρ0.le _)
  have hUc := (Uq_spec hG.1 hG.2.1 hG.2.2 hm).1
  have hUbc := (Uq_spec hGb.1 hGb.2.1 hGb.2.2 hm).1
  have hdiff := eLpNorm_le_sup (hUc.sub hUbc) (C := C * ρ ^ θ) (by positivity)
    (fun x hx => (hpw x hx).trans hC1) (ENNReal.ofReal p)
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have htri := eLpNorm_rev_tri hUc hUbc hp1
  have hCρ : C * ρ ^ θ ≤ ε / 2 / (2 / π) := by
    have := mul_le_mul_of_nonneg_left hρθ hC0.le
    rwa [mul_div_cancel₀ _ hC0.ne'] at this
  have e1 : 2 / π * (ε / 2 / (2 / π)) = ε / 2 := by first | (field_simp; ring) | field_simp
  have e2 : 2 / π * (sSup S - ε / 2 / (2 / π)) = Ap cd p - ε / 2 := by rw [hAp]; first | (field_simp; ring) | field_simp
  have k1 : sSup S - ε / 2 / (2 / π) ≤
      (eLpNorm (Uq (toMed hqbQ cd.n0_pos (cd_s3 cd))) (ENNReal.ofReal p) μ01).toReal + ε / 2 / (2 / π) := by
    have : (Uq (toMed hq cd.n0_pos (cd_s3 cd)) - Uq (toMed hqbQ cd.n0_pos (cd_s3 cd))) =
        fun x => Uq (toMed hq cd.n0_pos (cd_s3 cd)) x - Uq (toMed hqbQ cd.n0_pos (cd_s3 cd)) x := rfl
    linarith
  have := mul_le_mul_of_nonneg_left k1 hπ.le
  rw [e2, mul_add, e1] at this
  linarith

/-- **thm:lead**（定理 2） -/
theorem thm_lead (cd : ClassData n0 Mq (m + 1) q0) (hint : Interior n0 Mq (m + 1) q0) (hm : 4 ≤ m)
    (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0) {p : ℝ} (hp : 2 ≤ p) :
    0 < Ap cd p ∧ Ap cd p ≤ 2 / π * CU n0 (Mq + K0) (Mq + K0) m ∧
    ∀ ε > 0, ∃ K1 D1 : ℝ, ∀ K δ : ℝ, K1 ≤ K → 0 < δ → D1 ≤ Damp (m + 1) K δ →
      |Wp n0 Mq (m + 1) q0 K δ (ENNReal.ofReal p) / (δ * Damp (m + 1) K δ) - Ap cd p| ≤ ε := by
  have hn0 := cd.n0_pos
  have hπ : (0:ℝ) < 2 / π := div_pos two_pos Real.pi_pos
  have h00 : InQ n0 Mq (m + 1) q0 q0 := by
    refine ⟨cd.q0_smooth, cd.q0_supp, fun j _ x => ?_, cd.q0_lb⟩
    rw [show (fun y => q0 y - q0 y) = fun _ => (0:ℝ) from funext fun y => sub_self _,
      iteratedDeriv_zero_fun]
    simp [cd.M_pos.le]
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨hA1, hA2⟩ := Uq_le_Ap cd hm hK0 h00 p
  have hpos := Uq_norm_pos (good_of_InQ cd h00 hK0) hm hp1
  have hApp : 0 < Ap cd p := lt_of_lt_of_le (mul_pos hπ hpos) hA1
  refine ⟨hApp, hA2, fun ε hε => ?_⟩
  obtain ⟨Kst, Cup, hKst2, hup⟩ := lem_upper cd hm hK0
  obtain ⟨qb, r0, M', n', hqbQ, hr0, hr01, hflat, hM'lt, hn'gt, hM'b, hn'b, hAb⟩ :=
    Ap_flat cd hint hm hK0 hp (half_pos hε)
  obtain ⟨X0, hX0⟩ := lead_lower cd hm hK0 hr0 hr01 hflat hqbQ hM'lt hn'gt hM'b hn'b hp (half_pos hε)
  refine ⟨max Kst (max X0 1), max (max 3 (1 + Real.log (max X0 1))) (|Cup| * p / ε + 1),
    fun K δ hK hδ hD => ?_⟩
  have hKst : Kst ≤ K := (le_max_left _ _).trans hK
  have hKX : X0 ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hK1 : (1:ℝ) ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  set L := Lamp (m + 1) K δ with hLd
  set D := Damp (m + 1) K δ with hDd
  have hDX : D = 1 + Real.log (min K L) := rfl
  have hD3 : 3 ≤ D := (le_max_left _ _).trans ((le_max_left _ _).trans hD)
  have hDl : 1 + Real.log (max X0 1) ≤ D := (le_max_right _ _).trans ((le_max_left _ _).trans hD)
  have hDC : |Cup| * p / ε + 1 ≤ D := (le_max_right _ _).trans hD
  have hL1 : 1 ≤ L := Lamp_ge_one _ _ _
  have hmin : 0 < min K L := lt_min (by linarith) (by linarith)
  have hminX : max X0 1 ≤ min K L := by
    have : Real.log (max X0 1) ≤ Real.log (min K L) := by linarith
    rwa [Real.log_le_log_iff (by positivity) hmin] at this
  have hmine : Real.exp 2 ≤ min K L := by
    rw [← Real.exp_log hmin]; exact Real.exp_le_exp.2 (by linarith)
  have hLX : X0 ≤ L := ((le_max_left _ _).trans hminX).trans (min_le_right _ _)
  have hLgt : 1 < L := by
    have := (hmine.trans (min_le_right _ _))
    have : (1:ℝ) < Real.exp 2 := by
      have := Real.add_one_le_exp (2:ℝ); linarith
    linarith
  have hδK := Lamp_eq (by linarith : 0 < K) hδ hLgt
  have hδs : δ ≤ 1 / K ^ (m + 1) := by
    rw [le_div_iff₀ (by positivity)]
    rw [hδK]
    exact Real.exp_le_one_iff.2 (by linarith)
  obtain ⟨hB, hW⟩ := hup K hKst δ hδ hδs p hp
  have hlow := hX0 K δ hKX hδ hLX hB
  have hD0 : 0 < D := by linarith
  have hδD : 0 < δ * D := mul_pos hδ hD0
  rw [abs_sub_le_iff]
  constructor
  · -- 上界
    rw [sub_le_iff_le_add, div_le_iff₀ hδD]
    have hLM : Real.log (min K L) = D - 1 := by rw [hDX]; ring
    rw [hLM] at hW
    have hCp : Cup * p ≤ |Cup| * p := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    have hCD : |Cup| * p ≤ ε * D := by
      have : |Cup| * p / ε ≤ D := by linarith
      rw [div_le_iff₀ hε] at this
      linarith
    have : δ * (Ap cd p * (D - 1) + Cup * p) ≤ (ε + Ap cd p) * (δ * D) := by
      have a1 : Ap cd p * (D - 1) ≤ Ap cd p * D := mul_le_mul_of_nonneg_left (by linarith) hApp.le
      have a2 : Ap cd p * (D - 1) + Cup * p ≤ (ε + Ap cd p) * D := by linarith
      calc δ * (Ap cd p * (D - 1) + Cup * p) ≤ δ * ((ε + Ap cd p) * D) :=
            mul_le_mul_of_nonneg_left a2 hδ.le
        _ = (ε + Ap cd p) * (δ * D) := by ring
    linarith
  · -- 下界
    rw [sub_le_comm, le_div_iff₀ hδD]
    have : (Ap cd p - ε) * (δ * D) ≤
        (2 / π * (eLpNorm (Uq (toMed hqbQ cd.n0_pos (cd_s3 cd))) (ENNReal.ofReal p) μ01).toReal - ε / 2) * δ * D := by
      have a1 : Ap cd p - ε ≤ 2 / π * (eLpNorm (Uq (toMed hqbQ cd.n0_pos (cd_s3 cd))) (ENNReal.ofReal p) μ01).toReal - ε / 2 := by
        linarith
      have := mul_le_mul_of_nonneg_right a1 hδD.le
      linarith [show (2 / π * (eLpNorm (Uq (toMed hqbQ cd.n0_pos (cd_s3 cd))) (ENNReal.ofReal p) μ01).toReal - ε / 2) * δ * D =
        (2 / π * (eLpNorm (Uq (toMed hqbQ cd.n0_pos (cd_s3 cd))) (ENNReal.ofReal p) μ01).toReal - ε / 2) * (δ * D) by ring]
    linarith

end PaperVerify.IM1

#print axioms PaperVerify.IM1.dense_flat
#print axioms PaperVerify.IM1.Uq_norm_pos
#print axioms PaperVerify.IM1.Ap_flat
#print axioms PaperVerify.IM1.thm_lead
