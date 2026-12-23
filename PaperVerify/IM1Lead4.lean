import PaperVerify.IM1Lead3

/-!
# thm:lead（四）：取到 `(2/π)‖U_{q_b}‖_p`（固定的严格容许平坦背景）

`lead_lower`：对每个 `ε > 0` 存在 `X₀`，当 `K ≥ X₀`、`L ≥ X₀` 时
`W_p(K,δ) ≥ ((2/π)‖U_{q_b}‖_p − ε) δ D`。
构造：`N = ⌊λ min(K,L)⌋`，`h` 取自 lem:onesided(ii)，`ς = δ/W`，`W = V_b(t₀,t₀) + c₁³δKe^{2AN}`，
对 `(q_b, q_b + ςh)` 用 `pair_lower`，`ℓ` 的下界用 `core_lower`(ii) 与 (eq:logN)。
-/

open Complex Real MeasureTheory Set Filter Topology intervalIntegral
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen PaperVerify.Chen.Obs
open scoped ENNReal

namespace PaperVerify.IM1

variable {n0 Mq K0 : ℝ} {m : ℕ} {q0 : ℝ → ℝ}

set_option maxHeartbeats 4000000 in
theorem lead_lower (cd : ClassData n0 Mq (m + 1) q0) (hm : 4 ≤ m)
    (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0)
    {qb : ℝ → ℝ} {r0 M' n' : ℝ} (hr0 : 0 < r0) (hr01 : r0 ≤ 1)
    (hflat : ∀ t ∈ Icc (0:ℝ) r0, qb t = 0) (hqbQ : InQ n0 Mq (m + 1) q0 qb)
    (hM'lt : M' < Mq) (hn'gt : n0 < n')
    (hM'b : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j (fun y => qb y - q0 y) x| ≤ M')
    (hn'b : ∀ x, n' ≤ 1 + qb x) {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ X0 : ℝ, ∀ K δ : ℝ, X0 ≤ K → 0 < δ → X0 ≤ Lamp (m + 1) K δ →
      BddAbove (WpSet n0 Mq (m + 1) q0 K δ (ENNReal.ofReal p)) →
      (2 / π * (eLpNorm (Uq (toMed hqbQ cd.n0_pos (cd_s3 cd))) (ENNReal.ofReal p) μ01).toReal - ε) *
        δ * Damp (m + 1) K δ ≤ Wp n0 Mq (m + 1) q0 K δ (ENNReal.ofReal p) := by
  have hn0 := cd.n0_pos
  have hn01 := cd.n0_lt
  have hq0 : ContDiff ℝ ((m + 1 : ℕ)) q0 := cd.q0_smooth
  have hs3 : 3 ≤ m + 1 := by omega
  obtain ⟨hZb, hqb', hKb'⟩ := good_of_InQ cd hqbQ hK0
  have hμ := hZb.hμ
  have hQ := hZb.hQ
  have hm4 : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hm3 : (0:ℝ) < (m:ℝ) - 3 := by linarith
  have hπ : (0:ℝ) ≤ 2 / π := (div_pos two_pos Real.pi_pos).le
  -- 常数
  have hEp : 0 < Med.Ebar n0 (Mq + K0) := by unfold Med.Ebar; positivity
  have hc10 : 0 ≤ c1D n0 (Mq + K0) := c1D_nonneg hZb
  have hCd0 : 0 ≤ Decay.Cdec n0 (Mq + K0) (Mq + K0) m := by
    have h1 : (1:ℝ) ≤ |1| := by simp
    have := (norm_nonneg _).trans (d_sub_one_real hZb hqb' hKb' (by omega) h1)
    simpa using this
  have hCl1 : 0 ≤ Cell1 n0 (Mq + K0) (Mq + K0) m := by
    unfold Cell1
    have : 0 ≤ 4 * ((1 + Med.Ebar n0 (Mq + K0)) / 2) + 3 := by positivity
    positivity
  have hCl3 : 0 ≤ Cell3 n0 (Mq + K0) (Mq + K0) (m + 1) (Mq + K0) m := Cell3_nn ⟨hZb, hqb', hKb'⟩
  have hCU0 : 0 ≤ CU n0 (Mq + K0) (Mq + K0) m := CU_nonneg hZb hqb' hKb' hm
  have hCs1 : 0 ≤ Cscal n0 (Mq + K0) (Mq + K0) m 1 :=
    (Cscal_mono hZb.hQ (CKim_nn hZb hqb' hKb' hm) zero_le_one le_rfl).1
  have hcH0 : 0 ≤ cH n0 (Mq + K0) (Mq + K0) m := by
    have := cL_nonneg hZb hqb' hKb'; unfold cH; positivity
  have hcDp : 0 < cD n0 (Mq + K0) (Mq + K0) m := by unfold cD; positivity
  have hCs : 0 ≤ Cside n0 (Mq + K0) := by
    unfold Cside
    have hc2 : 0 ≤ c2D n0 (Mq + K0) := by
      unfold c2D
      exact (norm_nonneg _).trans (deriv_bound_real hZb 0 ⟨le_rfl, zero_le_one⟩)
    positivity
  have hCK : 0 ≤ CKf n0 (Mq + K0) (Mq + K0) m := CKf_nonneg hZb hZb hqb' hKb' hqb' hKb' hm (t := 0) (u := 0)
    ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩
  have hCH : 0 ≤ CHol n0 (Mq + K0) (Mq + K0) m := by
    unfold CHol
    have h2 : 0 ≤ c1D n0 (Mq + K0) ^ 2 * Real.exp (c1D n0 (Mq + K0)) / 2 := by positivity
    have h3 : 0 ≤ 2 * CKf n0 (Mq + K0) (Mq + K0) m / ((m:ℝ) - 3) := div_nonneg (by linarith) hm3.le
    linarith
  set u := (eLpNorm (Uq (toMed hqbQ cd.n0_pos (cd_s3 cd))) (ENNReal.ofReal p) μ01).toReal with hu
  have hu0 : 0 ≤ u := ENNReal.toReal_nonneg
  obtain ⟨A, hA, hos⟩ := onesided_ii (m + 1)
  -- `ε₁`
  obtain ⟨ε1, hε1⟩ : ∃ e, e = min (1 / 4) (ε / (6 * (2 / π * u + 1))) := ⟨_, rfl⟩
  have hPu : 0 ≤ 2 / π * u := mul_nonneg hπ hu0
  have hε1p : 0 < ε1 := by rw [hε1]; exact lt_min (by norm_num) (by positivity)
  have hε1q : ε1 ≤ 1 / 4 := by rw [hε1]; exact min_le_left _ _
  have h1 : 2 / π * u * (2 * ε1) ≤ ε / 3 := by
    have hb : ε1 ≤ ε / (6 * (2 / π * u + 1)) := by rw [hε1]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at hb
    have : 2 / π * u * (2 * ε1) ≤ (2 / π * u + 1) * (2 * ε1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  obtain ⟨t0, ht0, ht01, hVb⟩ := Vb_small (E := Med.Ebar n0 (Mq + K0)) (Cd := Decay.Cdec n0 (Mq + K0) (Mq + K0) m) hε1p
  -- `λ`
  obtain ⟨lam, hlam⟩ : ∃ l, l = min (min t0 (1 / (4 * A))) (min (8 * r0) 1) := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by
    rw [hlam]; exact lt_min (lt_min ht0 (by positivity)) (lt_min (by linarith) one_pos)
  have hlamt : lam ≤ t0 := by rw [hlam]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hlamA : lam ≤ 1 / (4 * A) := by rw [hlam]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hlamr : lam ≤ 8 * r0 := by rw [hlam]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hlam1 : lam ≤ 1 := by rw [hlam]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hAlam : A * lam ≤ 1 / 4 := by
    rw [le_div_iff₀ (by positivity)] at hlamA; linarith
  obtain ⟨N0, hN0⟩ := exists_pow_lt_of_lt_one (by positivity : (0:ℝ) < t0 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  -- `C₂`
  set e1 := Real.exp 1 with he1
  have he1p : 0 < e1 := Real.exp_pos 1
  obtain ⟨C2, hC2d⟩ : ∃ C, C = 10 + Med.Ebar n0 (Mq + K0) / n0 * c1D n0 (Mq + K0) ^ 3 * e1 + Cell1 n0 (Mq + K0) (Mq + K0) m + 1 -
      Real.log (lam / 2) := ⟨_, rfl⟩
  have hlog2 : Real.log (lam / 2) ≤ 0 := Real.log_nonpos (by positivity) (by linarith)
  have hEc : 0 ≤ Med.Ebar n0 (Mq + K0) / n0 * c1D n0 (Mq + K0) ^ 3 * e1 := by positivity
  have hC2 : 0 ≤ C2 := by rw [hC2d]; linarith
  -- `ε₂`
  obtain ⟨ε2, hε2⟩ : ∃ e, e = min (min 1 ((1 + (Mq + K0))⁻¹ / 2))
      (ε / (3 * (Cscal n0 (Mq + K0) (Mq + K0) m 1 * (2 / π) * CU n0 (Mq + K0) (Mq + K0) m * (1 + Cell3 n0 (Mq + K0) (Mq + K0) (m + 1) (Mq + K0) m)) + 3)) :=
    ⟨_, rfl⟩
  have hQ1 : 0 < (1 + (Mq + K0))⁻¹ := inv_pos.2 (by linarith)
  have hXc : 0 ≤ Cscal n0 (Mq + K0) (Mq + K0) m 1 * (2 / π) * CU n0 (Mq + K0) (Mq + K0) m * (1 + Cell3 n0 (Mq + K0) (Mq + K0) (m + 1) (Mq + K0) m) := by
    have := mul_nonneg (mul_nonneg (mul_nonneg hCs1 hπ) hCU0) (by linarith : (0:ℝ) ≤ 1 + Cell3 n0 (Mq + K0) (Mq + K0) (m + 1) (Mq + K0) m)
    exact this
  have hε2p : 0 < ε2 := by
    rw [hε2]; exact lt_min (lt_min one_pos (by positivity)) (by positivity)
  have hε21 : ε2 ≤ 1 := by rw [hε2]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hε2Q : ε2 ≤ (1 + (Mq + K0))⁻¹ / 2 := by rw [hε2]; exact (min_le_left _ _).trans (min_le_right _ _)
  have h2 : Cscal n0 (Mq + K0) (Mq + K0) m 1 * (2 / π) * CU n0 (Mq + K0) (Mq + K0) m * (1 + Cell3 n0 (Mq + K0) (Mq + K0) (m + 1) (Mq + K0) m) * ε2 ≤ ε / 3 := by
    have hb : ε2 ≤ ε / (3 * (Cscal n0 (Mq + K0) (Mq + K0) m 1 * (2 / π) * CU n0 (Mq + K0) (Mq + K0) m *
        (1 + Cell3 n0 (Mq + K0) (Mq + K0) (m + 1) (Mq + K0) m)) + 3) := by rw [hε2]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at hb
    linarith
  -- `D₀`
  obtain ⟨D0, hD0⟩ : ∃ D, D = 3 * (2 / π * u * C2 + Cscal n0 (Mq + K0) (Mq + K0) m 1 * (2 / π) * |CdecX n0 (Mq + K0) (Mq + K0) m| * p) / ε :=
    ⟨_, rfl⟩
  -- `ρ_*`
  set θ := ((m:ℝ) - 3) / ((m:ℝ) + 1) with hθ
  have hθ0 : 0 < θ := div_pos hm3 (by linarith)
  set CHp := 4 / π * CHol n0 (Mq + K0) (Mq + K0) m + 1 with hCHpd
  have hCHp : 0 < CHp := by
    have : 0 ≤ 4 / π * CHol n0 (Mq + K0) (Mq + K0) m := mul_nonneg (div_pos (by norm_num) Real.pi_pos).le hCH
    linarith
  obtain ⟨ρ1, hρ1d⟩ : ∃ r, r = (ε2 / (4 * CHp)) ^ (1 / θ) := ⟨_, rfl⟩
  have hρ1p : 0 < ρ1 := by rw [hρ1d]; exact Real.rpow_pos_of_pos (by positivity) _
  have hρ1θ : ρ1 ^ θ = ε2 / (4 * CHp) := by
    rw [hρ1d, ← Real.rpow_mul (by positivity), one_div_mul_cancel hθ0.ne', Real.rpow_one]
  obtain ⟨ρs, hρsd⟩ : ∃ r, r = min (min (min 1 (n0 ^ 2 * ε2 / 8)) ρ1) (min (Mq - M') (n' - n0)) :=
    ⟨_, rfl⟩
  have hρsp : 0 < ρs := by
    rw [hρsd]
    exact lt_min (lt_min (lt_min one_pos (by positivity)) hρ1p) (lt_min (by linarith) (by linarith))
  have hρs1 : ρs ≤ 1 := by rw [hρsd]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρs2 : ρs ≤ n0 ^ 2 * ε2 / 8 := by
    rw [hρsd]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρs3 : ρs ≤ ρ1 := by rw [hρsd]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hρs4 : ρs ≤ Mq - M' := by rw [hρsd]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hρs5 : ρs ≤ n' - n0 := by rw [hρsd]; exact (min_le_right _ _).trans (min_le_right _ _)
  set G1 := 2 / π * (4 * Cside n0 (Mq + K0) * cD n0 (Mq + K0) (Mq + K0) m + 2 * (CKf n0 (Mq + K0) (Mq + K0) m / ((m:ℝ) - 3))) with hG1
  have hG10 : 0 ≤ G1 := by
    have : 0 ≤ CKf n0 (Mq + K0) (Mq + K0) m / ((m:ℝ) - 3) := div_nonneg hCK hm3.le
    positivity
  -- 阈值
  obtain ⟨X0, hX0⟩ : ∃ X, X = max (max (max (max (Obs.a1 n0 (Mq + K0) (Mq + K0) m) (Ex.a6 n0 (Mq + K0) (Mq + K0) m)) 2)
      (max (cD n0 (Mq + K0) (Mq + K0) m) (4 * (G1 + 2 * cH n0 (Mq + K0) (Mq + K0) m / n0 ^ 2) / ε2)))
      (max (max (Real.exp (max D0 C2)) (max (N0 : ℝ) 2 / lam))
        (max (max (4 / 3 * (1 - Real.log ρs)) (2 * (1 - Real.log (ε1 / (c1D n0 (Mq + K0) ^ 3 + 1))))) 2)) :=
    ⟨_, rfl⟩
  refine ⟨X0, fun K δ hK hδ hL hB => ?_⟩
  rw [hX0] at hK hL
  set L := Lamp (m + 1) K δ with hLdef
  have hKa : max (Obs.a1 n0 (Mq + K0) (Mq + K0) m) (Ex.a6 n0 (Mq + K0) (Mq + K0) m) ≤ K :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hK))
  have hK2 : 2 ≤ K := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hK))
  have hKcD : cD n0 (Mq + K0) (Mq + K0) m ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hK))
  have hKG : 4 * (G1 + 2 * cH n0 (Mq + K0) (Mq + K0) m / n0 ^ 2) / ε2 ≤ K :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hK))
  have hXK : max (Real.exp (max D0 C2)) (max (N0 : ℝ) 2 / lam) ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hK)
  have hXL : max (Real.exp (max D0 C2)) (max (N0 : ℝ) 2 / lam) ≤ L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLth := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hLρ : 4 / 3 * (1 - Real.log ρs) ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hLth)
  have hLε : 2 * (1 - Real.log (ε1 / (c1D n0 (Mq + K0) ^ 3 + 1))) ≤ L :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hLth)
  have hL2 : 2 ≤ L := (le_max_right _ _).trans hLth
  have hK1 : (1:ℝ) ≤ K := by linarith
  have hKp : 0 < K := by linarith
  have hL1 : 1 < L := by linarith
  have hδK : δ * K ^ (m + 1) = Real.exp (1 - L) := Lamp_eq hKp hδ hL1
  set M1 := min K L with hM1
  have hM1X : max (Real.exp (max D0 C2)) (max (N0 : ℝ) 2 / lam) ≤ M1 := le_min hXK hXL
  have hM1K : M1 ≤ K := min_le_left _ _
  have hM1L : M1 ≤ L := min_le_right _ _
  have hlM : max (N0 : ℝ) 2 ≤ lam * M1 := by
    have := (le_max_right _ _).trans hM1X
    rw [div_le_iff₀ hlam0] at this; linarith
  have hM1p : 0 < M1 := by
    have := (le_max_left _ _).trans hM1X
    linarith [Real.exp_pos (max D0 C2)]
  -- `N`
  set N : ℕ := ⌊lam * M1⌋₊ with hN
  have hN2 : 2 ≤ N := by rw [hN]; exact Nat.le_floor (by push_cast; linarith [le_max_right (N0:ℝ) 2])
  have hNN0 : N0 ≤ N := by rw [hN]; exact Nat.le_floor (by linarith [le_max_left (N0:ℝ) 2])
  have hNle : (N : ℝ) ≤ lam * M1 := Nat.floor_le (by positivity)
  have hNge : lam * M1 / 2 ≤ N := by
    have := Nat.lt_floor_add_one (lam * M1)
    rw [← hN] at this
    linarith [le_max_right (N0:ℝ) 2]
  have hlK : lam * M1 ≤ lam * K := mul_le_mul_of_nonneg_left hM1K hlam0.le
  have hlM1 : lam * M1 ≤ M1 := by
    have := mul_le_mul_of_nonneg_right hlam1 hM1p.le; linarith
  have hNK : (N : ℝ) ≤ K := by linarith
  have hNt : (N : ℝ) / K ≤ t0 := by
    rw [div_le_iff₀ hKp]
    have := mul_le_mul_of_nonneg_right hlamt hKp.le
    linarith
  have hAN : A * N ≤ L / 4 := by
    have h1' : A * N ≤ A * (lam * M1) := mul_le_mul_of_nonneg_left hNle hA.le
    have h2' : A * lam * M1 ≤ 1 / 4 * M1 := mul_le_mul_of_nonneg_right hAlam hM1p.le
    have e : A * (lam * M1) = A * lam * M1 := by ring
    linarith
  obtain ⟨h, hhC, hhs, hhd, hhL1, hhH0, hhU, hhS, hhI⟩ := hos K hK2 N hN2 hNK
  have hpowN : 2 * (1 / 2 : ℝ) ^ N ≤ t0 := by
    have : (1 / 2 : ℝ) ^ N ≤ (1 / 2) ^ N0 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hNN0
    linarith
  -- `ς`
  have hτ : δ * K * Real.exp (2 * A * N) ≤ Real.exp (1 - L / 2) := by
    have hKK : K ≤ K ^ (m + 1) := le_self_pow₀ hK1 (by omega)
    calc δ * K * Real.exp (2 * A * N) ≤ δ * K ^ (m + 1) * Real.exp (2 * A * N) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKK hδ.le) (Real.exp_pos _).le
      _ = Real.exp (1 - L + 2 * A * N) := by rw [hδK, ← Real.exp_add]
      _ ≤ Real.exp (1 - L / 2) := Real.exp_le_exp.2 (by linarith)
  have hτ1 : Real.exp (1 - L / 2) ≤ ε1 / (c1D n0 (Mq + K0) ^ 3 + 1) := by
    have hp1 : 0 < ε1 / (c1D n0 (Mq + K0) ^ 3 + 1) := by positivity
    rw [← Real.exp_log hp1]
    exact Real.exp_le_exp.2 (by linarith)
  have hτe : Real.exp (1 - L / 2) ≤ e1 := Real.exp_le_exp.2 (by linarith)
  set W := Vb (Med.Ebar n0 (Mq + K0)) (Decay.Cdec n0 (Mq + K0) (Mq + K0) m) t0 t0 + c1D n0 (Mq + K0) ^ 3 * (δ * K * Real.exp (2 * A * N))
    with hW
  have hc3 : 0 ≤ c1D n0 (Mq + K0) ^ 3 := pow_nonneg hc10 3
  have hτ0 : 0 ≤ δ * K * Real.exp (2 * A * N) := by positivity
  have hW1 : 1 ≤ W := by
    have := Vb_ge_one (E := Med.Ebar n0 (Mq + K0)) hCd0 ht0.le
    have := mul_nonneg hc3 hτ0
    linarith
  have hW2 : W ≤ 1 + 2 * ε1 := by
    have a1 : c1D n0 (Mq + K0) ^ 3 * (δ * K * Real.exp (2 * A * N)) ≤ c1D n0 (Mq + K0) ^ 3 * (ε1 / (c1D n0 (Mq + K0) ^ 3 + 1)) :=
      mul_le_mul_of_nonneg_left (hτ.trans hτ1) hc3
    have a2 : c1D n0 (Mq + K0) ^ 3 * (ε1 / (c1D n0 (Mq + K0) ^ 3 + 1)) ≤ ε1 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
    linarith
  set ς := δ / W with hςd
  have hWp : 0 < W := by linarith
  have hςp : 0 < ς := div_pos hδ hWp
  have hςδ : ς ≤ δ := div_le_self hδ.le hW1
  have hςW : ς * W = δ := div_mul_cancel₀ δ hWp.ne'
  have hδς : δ ≤ ς * (1 + 2 * ε1) := by
    rw [← hςW]; exact mul_le_mul_of_nonneg_left hW2 hςp.le
  -- `ρ`
  set ρ := ς * (K ^ (m + 1) * Real.exp (A * N)) with hρd
  have hρ0 : 0 < ρ := by positivity
  have hρs : ρ ≤ ρs := by
    have a1 : ρ ≤ δ * (K ^ (m + 1) * Real.exp (A * N)) :=
      mul_le_mul_of_nonneg_right hςδ (by positivity)
    have a2 : δ * (K ^ (m + 1) * Real.exp (A * N)) = Real.exp (1 - L + A * N) := by
      rw [← mul_assoc, hδK, ← Real.exp_add]
    have a3 : Real.exp (1 - L + A * N) ≤ ρs := by
      rw [← Real.exp_log hρsp]; exact Real.exp_le_exp.2 (by linarith)
    linarith
  -- 支集与 `q_ς ∈ 𝒬`
  have hNr0 : (N : ℝ) / (8 * K) ≤ r0 := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hlamr hKp.le
    linarith
  have hsuppI : ∀ x, x ∉ Icc (0:ℝ) 1 → h x = 0 := fun x hx => by
    apply hhs x
    rcases not_and_or.1 hx with h' | h'
    · left; push_neg at h'; linarith
    · right; push_neg at h'; linarith
  have hsuppR : ∀ t ∈ Ioc r0 1, h t = 0 := fun t ht => hhs t (Or.inr (by linarith [ht.1]))
  have hhρ : ∀ j ≤ m + 1, ∀ x, ς * |iteratedDeriv j h x| ≤ ρ := fun j hj x =>
    mul_le_mul_of_nonneg_left (hhd j hj x) hςp.le
  have hqQ : InQ n0 Mq (m + 1) q0 (fun x => qb x + ς * h x) := by
    refine perturb_InQ hqbQ hq0 hM'b hn'b hhC hsuppI hςp.le (fun j hj x => ?_) (fun x => ?_)
    · linarith [hhρ j hj x]
    · have := hhρ 0 (Nat.zero_le _) x
      rw [iteratedDeriv_zero] at this
      linarith
  set qs := fun x => qb x + ς * h x with hqs
  have hZt := toMed_InZ hqQ hn0 hs3 hq0 hK0
  -- 精确的数据界
  set g : ℝ → ℝ := fun x => ς * h x with hg
  have hHg : ∀ k, Hh g k = (ς : ℂ) * Hh h k := fun k => Hh_const_mul ς h k
  have hkg : ∀ k : ℝ, ‖(k : ℂ) * Hh g k‖ = ς * ‖(k : ℂ) * Hh h k‖ := fun k => by
    rw [hHg, mul_left_comm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hςp.le]
  have hgu : ∀ k : ℝ, |k| ≤ K → ‖(k : ℂ) * Hh g k‖ ≤ ς * (1 + t0) := fun k hk => by
    rw [hkg]; exact mul_le_mul_of_nonneg_left (by linarith [hhU k hk]) hςp.le
  have hgs : ∀ k : ℝ, |k| ≤ K → ‖(k : ℂ) * Hh g k‖ ≤ ς * t0 * |k| := fun k hk => by
    rw [hkg]
    have a1 := hhS k hk
    have a2 : (N : ℝ) * |k| / K ≤ t0 * |k| := by
      rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right hNt (abs_nonneg k)
    calc ς * ‖(k : ℂ) * Hh h k‖ ≤ ς * (t0 * |k|) := mul_le_mul_of_nonneg_left (a1.trans a2) hςp.le
      _ = ς * t0 * |k| := by ring
  have hg0 : ‖Hh g 0‖ ≤ ς * t0 := by
    rw [hHg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hςp.le]
    exact mul_le_mul_of_nonneg_left (hhH0.trans hNt) hςp.le
  have hLg : ∫ t in (0:ℝ)..1, |g t| ≤ ς * (Real.exp (A * N) / K) := by
    have e : ∫ t in (0:ℝ)..1, |g t| = ς * ∫ t in (0:ℝ)..1, |h t| := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext t; rw [hg, abs_mul, abs_of_nonneg hςp.le]
    rw [e]; exact mul_le_mul_of_nonneg_left hhL1 hςp.le
  have hLg0 : 0 ≤ ∫ t in (0:ℝ)..1, |g t| :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => abs_nonneg _
  have hsq : c1D n0 (Mq + K0) ^ 3 * K ^ 3 * (∫ t in (0:ℝ)..1, |g t|) ^ 2 ≤
      ς * (c1D n0 (Mq + K0) ^ 3 * (δ * K * Real.exp (2 * A * N))) := by
    have a1 : (∫ t in (0:ℝ)..1, |g t|) ^ 2 ≤ (ς * (Real.exp (A * N) / K)) ^ 2 :=
      pow_le_pow_left₀ hLg0 hLg 2
    have a2 : K ^ 3 * (ς * (Real.exp (A * N) / K)) ^ 2 = ς * (ς * K * Real.exp (2 * A * N)) := by
      rw [show 2 * A * (N:ℝ) = A * N + A * N by ring, Real.exp_add]
      field_simp
    have a3 : ς * (ς * K * Real.exp (2 * A * N)) ≤ ς * (δ * K * Real.exp (2 * A * N)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hςδ hKp.le) (Real.exp_pos _).le) hςp.le
    calc c1D n0 (Mq + K0) ^ 3 * K ^ 3 * (∫ t in (0:ℝ)..1, |g t|) ^ 2 ≤
          c1D n0 (Mq + K0) ^ 3 * (K ^ 3 * (ς * (Real.exp (A * N) / K)) ^ 2) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left a1 (by positivity)) hc3
      _ ≤ c1D n0 (Mq + K0) ^ 3 * (ς * (δ * K * Real.exp (2 * A * N))) := by
          rw [a2]; exact mul_le_mul_of_nonneg_left a3 hc3
      _ = _ := by ring
  have hdata : ∀ k : ℝ, |k| ≤ K → ‖dq qb k - dq qs k‖ ≤ δ := by
    intro k hk
    have hes := eps_sharp (M := toMed hqbQ hn0 hs3) (Mt := toMed hqQ hn0 hs3) hZb hZt hqb' hKb'
      (by omega) (g := g) (continuous_const.mul hhC.continuous) (fun x => rfl) hr01 hflat
      (fun t ht => by show ς * h t = 0; rw [hsuppR t ht, mul_zero])
      hςp.le ht0.le ht0.le ht01 hgu hgs hg0 hk
    have e : dq qb k - dq qs k = -(pz (toMed hqQ hn0 hs3).q (k : ℂ) 0 - pz (toMed hqbQ hn0 hs3).q (k : ℂ) 0) := by
      simp only [toMed_q, dq]; ring
    rw [e, norm_neg]
    have hVb' : ς * Vb (Med.Ebar n0 (Mq + K0)) (Decay.Cdec n0 (Mq + K0) (Mq + K0) m) t0 t0 +
        ς * (c1D n0 (Mq + K0) ^ 3 * (δ * K * Real.exp (2 * A * N))) = ς * W := by rw [hW]; ring
    linarith
  -- 截断解
  have hobs : max (Obs.a0 n0 (Mq + K0) (Mq + K0) m) (Ex.a6 n0 (Mq + K0) (Mq + K0) m) ≤ K :=
    le_trans (max_le_max (le_max_left _ _) le_rfl) hKa
  obtain ⟨T, hT, -⟩ := prop_obs hqbQ hn0 hm hq0 hK0 hobs
  obtain ⟨Tt, hTt, -⟩ := prop_obs hqQ hn0 hm hq0 hK0 hobs
  have hmem := mem_WpSet hqbQ hqQ hdata T Tt hT hTt (ENNReal.ofReal p)
  have hWp := le_csSup hB hmem
  -- 阈值条件
  have hKm1 : K ≤ K ^ (m - 1) := le_self_pow₀ hK1 (by omega)
  have hcHK : cH n0 (Mq + K0) (Mq + K0) m / K ^ (m - 1) ≤ cH n0 (Mq + K0) (Mq + K0) m / K :=
    div_le_div_of_nonneg_left hcH0 hKp hKm1
  have hGK : (G1 + 2 * cH n0 (Mq + K0) (Mq + K0) m / n0 ^ 2) / K ≤ ε2 / 4 := by
    rw [div_le_iff₀ hKp]
    rw [div_le_iff₀ hε2p] at hKG
    linarith
  have hρθ : 4 / π * CHol n0 (Mq + K0) (Mq + K0) m * ρ ^ θ ≤ ε2 / 4 := by
    have a1 : ρ ^ θ ≤ ρ1 ^ θ := Real.rpow_le_rpow hρ0.le (hρs.trans hρs3) hθ0.le
    rw [hρ1θ] at a1
    have a2 : 4 / π * CHol n0 (Mq + K0) (Mq + K0) m ≤ CHp := by rw [hCHpd]; linarith
    have a3 : 0 ≤ ρ ^ θ := Real.rpow_nonneg hρ0.le _
    have a4 := mul_le_mul a2 a1 a3 hCHp.le
    have a5 : CHp * (ε2 / (4 * CHp)) = ε2 / 4 := by field_simp
    linarith
  obtain ⟨hdB0, hdBle⟩ := dBnd_le2 (Kc := (Mq + K0)) (K := K) hm hK1 hCs hcDp.le hCK hCH hρ0.le
  rw [← hG1] at hdBle
  have hG1K : G1 / K ≤ (G1 + 2 * cH n0 (Mq + K0) (Mq + K0) m / n0 ^ 2) / K := by
    apply div_le_div_of_nonneg_right _ hKp.le
    have : 0 ≤ 2 * cH n0 (Mq + K0) (Mq + K0) m / n0 ^ 2 := by positivity
    linarith
  have hdB : dBnd n0 (Mq + K0) (Mq + K0) K ρ m ≤ ε2 / 2 := by linarith
  have hεr : 2 * (cH n0 (Mq + K0) (Mq + K0) m / K ^ (m - 1) + ρ) / n0 ^ 2 ≤ ε2 / 2 := by
    have a1 : 2 * (cH n0 (Mq + K0) (Mq + K0) m / K ^ (m - 1)) / n0 ^ 2 ≤ (G1 + 2 * cH n0 (Mq + K0) (Mq + K0) m / n0 ^ 2) / K := by
      have : 2 * (cH n0 (Mq + K0) (Mq + K0) m / K ^ (m - 1)) / n0 ^ 2 ≤ 2 * (cH n0 (Mq + K0) (Mq + K0) m / K) / n0 ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have e : 2 * (cH n0 (Mq + K0) (Mq + K0) m / K) / n0 ^ 2 = (2 * cH n0 (Mq + K0) (Mq + K0) m / n0 ^ 2) / K := by
        field_simp
      have : (2 * cH n0 (Mq + K0) (Mq + K0) m / n0 ^ 2) / K ≤ (G1 + 2 * cH n0 (Mq + K0) (Mq + K0) m / n0 ^ 2) / K :=
        div_le_div_of_nonneg_right (by linarith) hKp.le
      linarith
    have a2 : 2 * ρ / n0 ^ 2 ≤ ε2 / 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have e : 2 * (cH n0 (Mq + K0) (Mq + K0) m / K ^ (m - 1) + ρ) / n0 ^ 2 =
        2 * (cH n0 (Mq + K0) (Mq + K0) m / K ^ (m - 1)) / n0 ^ 2 + 2 * ρ / n0 ^ 2 := by ring
    linarith
  have hr : cH n0 (Mq + K0) (Mq + K0) m / K ^ (m - 1) + ρ ≤ n0 / 2 := by
    have e : cH n0 (Mq + K0) (Mq + K0) m / K ^ (m - 1) + ρ = n0 ^ 2 / 2 * (2 * (cH n0 (Mq + K0) (Mq + K0) m / K ^ (m - 1) + ρ) / n0 ^ 2) := by
      field_simp
    rw [e]
    have a1 : n0 ^ 2 / 2 * (2 * (cH n0 (Mq + K0) (Mq + K0) m / K ^ (m - 1) + ρ) / n0 ^ 2) ≤ n0 ^ 2 / 2 * (ε2 / 2) :=
      mul_le_mul_of_nonneg_left hεr (by positivity)
    have b1 : n0 ^ 2 * ε2 ≤ n0 ^ 2 := mul_le_of_le_one_right (sq_nonneg _) hε21
    have b2 : n0 ^ 2 ≤ n0 := by
      rw [sq]; have := mul_le_mul_of_nonneg_left hn01.le hn0.le; linarith
    linarith
  have hεs : 2 * (cH n0 (Mq + K0) (Mq + K0) m / K ^ (m - 1) + ρ) / n0 ^ 2 ≤ (1 + (Mq + K0))⁻¹ / 2 := by linarith
  have hηa : K * etaT n0 (Mq + K0) (Mq + K0) K m ≤ 1 := by
    unfold etaT
    have hp2 : K ^ (m - 1) = K ^ (m - 2) * K := by rw [← pow_succ]; congr 1; omega
    have hK2' : K ≤ K ^ (m - 2) := le_self_pow₀ hK1 (by omega)
    rw [hp2, mul_div_assoc', mul_comm (K ^ (m - 2)) K, mul_div_mul_left _ _ hKp.ne']
    rw [div_le_one (by positivity)]; linarith
  have hρ1 : ρ ≤ 1 := hρs.trans hρs1
  have hρq : ∀ x ∈ Icc (0:ℝ) 1, |qs x - qb x| ≤ ρ := fun x _ => by
    have := hhρ 0 (Nat.zero_le _) x
    rw [iteratedDeriv_zero] at this
    show |(qb x + ς * h x) - qb x| ≤ ρ
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hςp]; exact this
  have hpl := pair_lower cd hm hK0 hqbQ hqQ T Tt hT hTt hδ (fun k hk => hdata k (abs_le.2 hk)) hp
    ((le_max_left _ _).trans hKa) hK2 hρq hρ0 hρ1 hηa hr hεs hdB0 (by linarith)
  -- `ℓ` 的下界
  have hH6 : ∀ k : ℝ, |k| ≤ K → ‖(k : ℂ) * Hh h k‖ ≤ 6 := fun k hk => by
    have := hhU k hk
    have : (1 / 2 : ℝ) ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hH06 : ‖Hh h 0‖ ≤ 6 := by
    have : (N : ℝ) / K ≤ 1 := by rw [div_le_one hKp]; exact hNK
    linarith
  obtain ⟨-, hcore2⟩ := core_lower (K0 := K0) hqbQ hqQ hn0 hm hq0 hK0 hr01 hflat
    hhC.continuous hsuppR hK1 hςp.le hhL1 hH6 hH06
  have hℓ1 := hcore2 Tt T hTt hT
  rw [← ell_norm_swap T Tt (M := toMed hqbQ hn0 hs3) (Mt := toMed hqQ hn0 hs3) hK1
    (fun k => hT k) (fun k => hTt k)] at hℓ1
  set D := Damp (m + 1) K δ with hD
  have hDX : D = 1 + Real.log M1 := rfl
  have hlogN : Real.log M1 + Real.log (lam / 2) ≤ Real.log N := by
    rw [← Real.log_mul hM1p.ne' (div_pos hlam0 two_pos).ne']
    exact Real.log_le_log (mul_pos hM1p (div_pos hlam0 two_pos)) (by linarith)
  have hI : Real.log N - 10 ≤ ∫ k in (1:ℝ)..K, ((k : ℂ) * Hh h k).re / k := by
    have := (abs_le.1 hhI).1; linarith
  have hsq2 : Med.Ebar n0 (Mq + K0) / n0 * (c1D n0 (Mq + K0) ^ 3 * (ς * (Real.exp (A * N) / K)) ^ 2 * K ^ 3) ≤
      ς * (Med.Ebar n0 (Mq + K0) / n0 * c1D n0 (Mq + K0) ^ 3 * e1) := by
    have a2 : (ς * (Real.exp (A * N) / K)) ^ 2 * K ^ 3 = ς * (ς * K * Real.exp (2 * A * N)) := by
      rw [show 2 * A * (N:ℝ) = A * N + A * N by ring, Real.exp_add]
      field_simp
    have a3 : ς * K * Real.exp (2 * A * N) ≤ e1 :=
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hςδ hKp.le)
        (Real.exp_pos _).le).trans hτ).trans hτe
    have a4 : 0 ≤ Med.Ebar n0 (Mq + K0) / n0 * c1D n0 (Mq + K0) ^ 3 := by positivity
    calc Med.Ebar n0 (Mq + K0) / n0 * (c1D n0 (Mq + K0) ^ 3 * (ς * (Real.exp (A * N) / K)) ^ 2 * K ^ 3) =
          Med.Ebar n0 (Mq + K0) / n0 * c1D n0 (Mq + K0) ^ 3 * ((ς * (Real.exp (A * N) / K)) ^ 2 * K ^ 3) := by ring
      _ = Med.Ebar n0 (Mq + K0) / n0 * c1D n0 (Mq + K0) ^ 3 * (ς * (ς * K * Real.exp (2 * A * N))) := by rw [a2]
      _ ≤ Med.Ebar n0 (Mq + K0) / n0 * c1D n0 (Mq + K0) ^ 3 * (ς * e1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a3 hςp.le) a4
      _ = _ := by ring
  have hell : ς * (D - C2) ≤ ‖Bao.ell T Tt (eps T Tt)‖ := by
    have a1 : ς * (Real.log N - 10) ≤ ς * ∫ k in (1:ℝ)..K, ((k : ℂ) * Hh h k).re / k :=
      mul_le_mul_of_nonneg_left hI hςp.le
    have a2 : ς * (D - C2) ≤ ς * (Real.log N - 10) - ς * (Med.Ebar n0 (Mq + K0) / n0 * c1D n0 (Mq + K0) ^ 3 * e1) -
        Cell1 n0 (Mq + K0) (Mq + K0) m * ς := by
      have : D - C2 ≤ Real.log N - 10 - Med.Ebar n0 (Mq + K0) / n0 * c1D n0 (Mq + K0) ^ 3 * e1 - Cell1 n0 (Mq + K0) (Mq + K0) m := by
        rw [hDX, hC2d]; linarith
      have := mul_le_mul_of_nonneg_left this hςp.le
      linarith
    linarith
  -- 收尾
  have hDM : max D0 C2 ≤ Real.log M1 := by
    rw [← Real.exp_le_exp, Real.exp_log hM1p]; exact (le_max_left _ _).trans hM1X
  have hDC : C2 ≤ D := by rw [hDX]; linarith [le_max_right D0 C2]
  have hDD0 : D0 ≤ D := by rw [hDX]; linarith [le_max_left D0 C2]
  have hD1 : 1 ≤ D := by rw [hDX]; linarith [le_max_right D0 C2]
  have h3 : 2 / π * u * C2 + Cscal n0 (Mq + K0) (Mq + K0) m 1 * (2 / π) * |CdecX n0 (Mq + K0) (Mq + K0) m| * p ≤ ε / 3 * D := by
    rw [hD0, div_le_iff₀ hε] at hDD0; linarith
  have hLM : Real.log (min K (Lamp (m + 1) K δ)) ≤ D := by rw [hDX]; linarith
  have hS0 : 0 ≤ dBnd n0 (Mq + K0) (Mq + K0) K ρ m + 2 * (cH n0 (Mq + K0) (Mq + K0) m / K ^ (m - 1) + ρ) / n0 ^ 2 := by
    have : 0 ≤ 2 * (cH n0 (Mq + K0) (Mq + K0) m / K ^ (m - 1) + ρ) / n0 ^ 2 := by
      have : 0 ≤ cH n0 (Mq + K0) (Mq + K0) m / K ^ (m - 1) := div_nonneg hcH0 (by positivity)
      have : 0 ≤ cH n0 (Mq + K0) (Mq + K0) m / K ^ (m - 1) + ρ := by linarith
      positivity
    linarith
  have hfin := lower_arith (P := 2 / π) hπ hu0 hδ hε1p.le (by linarith) hδς hell hDC hC2 hD1 hLM hS0
    (by linarith : dBnd n0 (Mq + K0) (Mq + K0) K ρ m + 2 * (cH n0 (Mq + K0) (Mq + K0) m / K ^ (m - 1) + ρ) / n0 ^ 2 ≤ ε2)
    hCs1 hCU0 hCl3 (by linarith) h1 (by linarith [h2]) (by linarith [h3]) hpl
  exact hfin.trans hWp

end PaperVerify.IM1

#print axioms PaperVerify.IM1.lead_lower
