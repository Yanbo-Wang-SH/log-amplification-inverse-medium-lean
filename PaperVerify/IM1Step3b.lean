import PaperVerify.IM1Step3a

/-!
# thm:small Step 3：组装 `W₂ ≥ cδD`

存在 `K_*, X_*, c > 0`：若 `K ≥ K_*`、`min(K, L) ≥ X_*`，则有 `q, q̃ ∈ 𝒬`，数据在 `[−K,K]` 上相差
不超过 `δ`，并且对任意以它们为数据的截断系统，`‖q_K − q̃_K‖₂ ≥ cδD`（`step3_lower`）。
取法与论文相同：`N = ⌊λ min(K,L)⌋`，`ς = α₀δ`，`h` 取自 lem:onesided(i)。
-/

open Complex Real MeasureTheory Set Filter Topology intervalIntegral
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen PaperVerify.Chen.Obs

namespace PaperVerify.IM1

lemma Lamp_ge_one (s : ℕ) (K δ : ℝ) : 1 ≤ Lamp s K δ := by
  unfold Lamp; linarith [le_max_left 0 (Real.log (1 / (δ * K ^ s)))]

lemma Lamp_eq {s : ℕ} {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) (h1 : 1 < Lamp s K δ) :
    δ * K ^ s = Real.exp (1 - Lamp s K δ) := by
  have hx : 0 < δ * K ^ s := by positivity
  unfold Lamp at h1 ⊢
  have hpos : 0 < Real.log (1 / (δ * K ^ s)) := by
    by_contra hc; push_neg at hc
    rw [max_eq_left hc] at h1; linarith
  rw [max_eq_right hpos.le, show 1 - (1 + Real.log (1 / (δ * K ^ s))) =
    -Real.log (1 / (δ * K ^ s)) by ring, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp

/-- 数据差的算术 -/
lemma data_arith {Ce c1 a0 δ ς e1 T : ℝ} (hς : ς = a0 * δ) (hδ : 0 < δ) (ha0 : 0 < a0)
    (ha01 : a0 ≤ 1) (ha0Ce : a0 * Ce ≤ 1 / 2) (ha0c1 : a0 * (c1 ^ 3 * e1) ≤ 1 / 2)
    (hT : T ≤ c1 ^ 3 * (ς * (a0 * e1))) : Ce * ς + T ≤ δ := by
  have h2 : Ce * ς ≤ δ / 2 := by
    have e : Ce * ς = δ * (a0 * Ce) := by rw [hς]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left ha0Ce hδ.le
    linarith
  have h3 : c1 ^ 3 * (ς * (a0 * e1)) ≤ δ / 2 := by
    have e : c1 ^ 3 * (ς * (a0 * e1)) = δ * (a0 * (a0 * (c1 ^ 3 * e1))) := by rw [hς]; ring
    rw [e]
    have h4 : a0 * (a0 * (c1 ^ 3 * e1)) ≤ 1 / 2 := by
      rcases le_total 0 (c1 ^ 3 * e1) with h5 | h5
      · have : a0 * (a0 * (c1 ^ 3 * e1)) ≤ 1 * (a0 * (c1 ^ 3 * e1)) :=
          mul_le_mul_of_nonneg_right ha01 (mul_nonneg ha0.le h5)
        linarith
      · have : a0 * (a0 * (c1 ^ 3 * e1)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos ha0.le (mul_nonpos_of_nonneg_of_nonpos ha0.le h5)
        linarith
    have := mul_le_mul_of_nonneg_left h4 hδ.le
    linarith
  linarith

/-- `ℓ` 下界的算术 -/
lemma ell_arith {ς I ℓn En Q Cl c1 a0 e1 logN logX loglam D : ℝ}
    (hℓ1 : ς * I - (En * Q + Cl * ς) ≤ ℓn) (hQ : En * Q ≤ En * c1 ^ 3 * (ς * (a0 * e1)))
    (hI : (1 / 4) * logN - 3 ≤ I) (hς : 0 ≤ ς) (hlogN : logX + loglam ≤ logN)
    (hT1 : 8 * (3 + En * (c1 ^ 3 * (a0 * e1)) + Cl) - 2 * loglam + 1 ≤ logX)
    (hD : D = 1 + logX) : ς * (D / 8) ≤ ℓn := by
  have h2 : D / 8 ≤ (1 / 4) * logN - 3 - En * (c1 ^ 3 * (a0 * e1)) - Cl := by
    rw [hD]; linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hς
  have h4 := mul_le_mul_of_nonneg_left hI hς
  have e5 : En * c1 ^ 3 * (ς * (a0 * e1)) = ς * (En * (c1 ^ 3 * (a0 * e1))) := by ring
  nlinarith

/-- 最后一步的算术 -/
lemma final_arith {ς ℓn Co1 Co2 I2 a0 δ D : ℝ} (hell : ς * (D / 8) ≤ ℓn)
    (hℓ2 : ℓn ^ 2 ≤ Co1 * I2 + Co2 * δ ^ 2) (hς : ς = a0 * δ) (ha0 : 0 < a0) (hδ : 0 < δ)
    (hD1 : 1 ≤ D) (hT2D : Real.sqrt (128 * Co2) ≤ a0 * D) (hCo1 : 0 < Co1) (hCo2 : 0 ≤ Co2) :
    a0 / Real.sqrt (128 * Co1) * δ * D ≤ Real.sqrt I2 := by
  have hsqℓ : (ς * (D / 8)) ^ 2 ≤ ℓn ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by rw [hς]; positivity) (by linarith)) hell 2
  have h128 : 128 * Co2 ≤ (a0 * D) ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hT2D 2
    rwa [Real.sq_sqrt (by linarith)] at this
  have hI2' : a0 ^ 2 * δ ^ 2 * D ^ 2 / 128 ≤ Co1 * I2 := by
    have e : (ς * (D / 8)) ^ 2 = a0 ^ 2 * δ ^ 2 * D ^ 2 / 64 := by rw [hς]; ring
    rw [e] at hsqℓ
    have := mul_le_mul_of_nonneg_right h128 (sq_nonneg δ)
    have e2 : (a0 * D) ^ 2 * δ ^ 2 = a0 ^ 2 * δ ^ 2 * D ^ 2 := by ring
    linarith
  have hcc : 0 < a0 / Real.sqrt (128 * Co1) := div_pos ha0 (Real.sqrt_pos.2 (by linarith))
  have hpos : 0 ≤ a0 / Real.sqrt (128 * Co1) * δ * D :=
    mul_nonneg (mul_nonneg hcc.le hδ.le) (by linarith)
  rw [← Real.sqrt_sq hpos]
  apply Real.sqrt_le_sqrt
  have e : (a0 / Real.sqrt (128 * Co1) * δ * D) ^ 2 = a0 ^ 2 * δ ^ 2 * D ^ 2 / 128 / Co1 := by
    rw [show (a0 / Real.sqrt (128 * Co1) * δ * D) ^ 2 =
      (a0 / Real.sqrt (128 * Co1)) ^ 2 * (δ ^ 2 * D ^ 2) by ring, div_pow,
      Real.sq_sqrt (by linarith)]
    first | (field_simp; ring) | field_simp
  rw [e, div_le_iff₀ hCo1]
  linarith

set_option maxHeartbeats 4000000 in
theorem step3_lower {n0 Mq K0 : ℝ} {m : ℕ} {q0 : ℝ → ℝ}
    (cd : ClassData n0 Mq (m + 1) q0) (hint : Interior n0 Mq (m + 1) q0) (hm : 4 ≤ m)
    (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0) :
    ∃ Kst Xst c : ℝ, 0 < c ∧ ∀ K δ : ℝ, Kst ≤ K → 0 < δ → Xst ≤ min K (Lamp (m + 1) K δ) →
      ∃ q qt : ℝ → ℝ, InQ n0 Mq (m + 1) q0 q ∧ InQ n0 Mq (m + 1) q0 qt ∧
        (∀ k : ℝ, |k| ≤ K → ‖dq q k - dq qt k‖ ≤ δ) ∧
        ∀ (T Tt : TS K), (∀ k, T.d k = dq q k) → (∀ k, Tt.d k = dq qt k) →
          c * δ * Damp (m + 1) K δ ≤ Real.sqrt (∫ x in (0:ℝ)..1, (T.q x - Tt.q x) ^ 2) := by
  have hn0 := cd.n0_pos
  have hq0 : ContDiff ℝ ((m + 1 : ℕ)) q0 := cd.q0_smooth
  obtain ⟨qb, r0, hr0, hr01, hflat, hqbQ, M', hM'lt, n', hn'gt, hM'b, hn'b⟩ :=
    flat_background cd hint
  obtain ⟨A, hA, hos⟩ := onesided_i (m + 1)
  set R := Mq + K0 with hR
  set η := min (Mq - M') (n' - n0) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  set E := Med.Ebar n0 R with hE
  set c1 := c1D n0 R with hc1
  set Ce := Ceps n0 R R m with hCe
  set Cl := Cell1 n0 R R m with hCl
  set Co1 := CLo1 n0 R R m with hCo1
  set Co2 := CLo2 n0 R R m with hCo2
  -- 正性
  have hqbZ := toMed_InZ hqbQ hn0 (by omega : 3 ≤ m + 1) hq0 hK0
  have hEp : 0 < E := Ebar_pos (M := toMed hqbQ hn0 (by omega)) hqbZ
  have hc10 : 0 ≤ c1 := c1D_nonneg hqbZ
  have hCo1p : 0 < Co1 := by
    rw [hCo1]; unfold CLo1
    have hx : 0 < π / 2 / (n0 / 2) := div_pos (by positivity) (by linarith)
    exact mul_pos four_pos (add_pos_of_pos_of_nonneg (pow_pos hx 2) (sq_nonneg _))
  have hCo20 : 0 ≤ Co2 := by rw [hCo2]; unfold CLo2; positivity
  set e1 := Real.exp 1 with he1
  have he1p : 0 < e1 := Real.exp_pos 1
  -- `λ` 与 `α₀`
  set lam := min (min (8 * r0) (1 / (2 * A))) 1 with hlam
  have hlam0 : 0 < lam :=
    lt_min (lt_min (by linarith) (div_pos one_pos (by linarith))) one_pos
  have hlam1 : lam ≤ 1 := min_le_right _ _
  have hlamr : lam ≤ 8 * r0 := (min_le_left _ _).trans (min_le_left _ _)
  have hlamA : lam ≤ 1 / (2 * A) := (min_le_left _ _).trans (min_le_right _ _)
  set a0 := min (min 1 (η / e1)) (min (1 / (2 * (|Ce| + 1))) (1 / (2 * (|c1 ^ 3| * e1 + 1))))
    with ha0
  have ha0p : 0 < a0 :=
    lt_min (lt_min one_pos (div_pos hη0 he1p)) (lt_min (by positivity) (by positivity))
  have ha01 : a0 ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have ha0η : a0 * e1 ≤ η := by
    have : a0 ≤ η / e1 := (min_le_left _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ he1p] at this
  have ha0Ce : a0 * Ce ≤ 1 / 2 := by
    have h1 : a0 ≤ 1 / (2 * (|Ce| + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self Ce) ha0p.le]
  have ha0c1 : a0 * (c1 ^ 3 * e1) ≤ 1 / 2 := by
    have h1 : a0 ≤ 1 / (2 * (|c1 ^ 3| * e1 + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    have : c1 ^ 3 * e1 ≤ |c1 ^ 3| * e1 := mul_le_mul_of_nonneg_right (le_abs_self _) he1p.le
    nlinarith [mul_le_mul_of_nonneg_left this ha0p.le]
  set C2 := 3 + E / n0 * (c1 ^ 3 * (a0 * e1)) + Cl with hC2
  set T1 := 8 * C2 - 2 * Real.log (lam / 2) + 1 with hT1
  set T2 := Real.sqrt (128 * Co2) / a0 with hT2
  set cc := a0 / Real.sqrt (128 * Co1) with hcc
  have hccp : 0 < cc := div_pos ha0p (Real.sqrt_pos.2 (by linarith))
  refine ⟨max 2 (max (Obs.a1 n0 R R m) (2 * cH n0 R R m / n0)),
    max (4 / lam) (Real.exp (max T1 T2)), cc, hccp, fun K δ hK hδ hX => ?_⟩
  -- 记号与基本不等式
  set L := Lamp (m + 1) K δ with hL
  set X := min K L with hXdef
  have hK2 : 2 ≤ K := (le_max_left _ _).trans hK
  have hK0p : 0 < K := by linarith
  have hKa1 : Obs.a1 n0 R R m ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hKcH : 2 * cH n0 R R m / n0 ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  have hX4 : 4 / lam ≤ X := (le_max_left _ _).trans hX
  have hXe : Real.exp (max T1 T2) ≤ X := (le_max_right _ _).trans hX
  have hXK : X ≤ K := min_le_left _ _
  have hXL : X ≤ L := min_le_right _ _
  have hlamX : 4 ≤ lam * X := by rw [div_le_iff₀ hlam0] at hX4; linarith
  have hXp : 0 < X := by
    have : 0 < 4 / lam := div_pos (by norm_num) hlam0
    linarith
  have hlXX : lam * X ≤ X := by nlinarith
  have hL1 : 1 < L := by linarith
  have hδK : δ * K ^ (m + 1) = Real.exp (1 - L) := Lamp_eq hK0p hδ hL1
  -- `N`
  set N : ℕ := ⌊lam * X⌋₊ with hN
  have hN2 : 2 ≤ N := by
    rw [hN]; exact Nat.le_floor (by push_cast; linarith)
  have hNle : (N : ℝ) ≤ lam * X := Nat.floor_le (by linarith)
  have hNge : lam * X / 2 ≤ N := by
    have := Nat.lt_floor_add_one (lam * X)
    rw [← hN] at this
    linarith
  have hNK : (N : ℝ) ≤ K := by linarith
  have hAN : A * N ≤ L / 2 := by
    have h1 : A * N ≤ A * (lam * X) := mul_le_mul_of_nonneg_left hNle hA.le
    have h2 : A * lam ≤ 1 / 2 := by
      rw [le_div_iff₀ (by linarith)] at hlamA
      nlinarith
    have h3 : A * (lam * X) ≤ X / 2 := by nlinarith
    linarith
  obtain ⟨h, hhC, hhs, hhd, hhL1, hhH0, hhH, hhI⟩ := hos K hK2 N hN2 hNK
  -- `ς`
  set ς := a0 * δ with hς
  have hςp : 0 < ς := mul_pos ha0p hδ
  have hkey : ς * (K ^ (m + 1) * Real.exp (A * N)) ≤ η := by
    have e : ς * (K ^ (m + 1) * Real.exp (A * N)) = a0 * Real.exp (1 - L + A * N) := by
      rw [hς, Real.exp_add, ← hδK]; ring
    rw [e]
    have h2 : Real.exp (1 - L + A * N) ≤ e1 := Real.exp_le_exp.2 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h2 ha0p.le]
  have hkey2 : δ * K * Real.exp (2 * A * N) ≤ e1 := by
    have hKK : K ≤ K ^ (m + 1) := le_self_pow₀ (by linarith) (by omega)
    calc δ * K * Real.exp (2 * A * N) ≤ δ * K ^ (m + 1) * Real.exp (2 * A * N) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKK hδ.le) (Real.exp_pos _).le
      _ = Real.exp (1 - L + 2 * A * N) := by rw [hδK, ← Real.exp_add]
      _ ≤ e1 := Real.exp_le_exp.2 (by linarith)
  -- 支集
  have hNr0 : (N : ℝ) / (8 * K) ≤ r0 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : lam * X ≤ lam * K := mul_le_mul_of_nonneg_left hXK hlam0.le
    have h2 : lam * K ≤ 8 * r0 * K := mul_le_mul_of_nonneg_right hlamr hK0p.le
    linarith
  have hsuppI : ∀ x, x ∉ Icc (0:ℝ) 1 → h x = 0 := fun x hx => by
    apply hhs x
    rcases not_and_or.1 hx with h' | h'
    · left; push_neg at h'; linarith
    · right; push_neg at h'; linarith
  have hsuppR : ∀ t ∈ Ioc r0 1, h t = 0 := fun t ht => hhs t (Or.inr (by linarith [ht.1]))
  -- `q_ς ∈ 𝒬`
  have hqQ : InQ n0 Mq (m + 1) q0 (fun x => qb x + ς * h x) := by
    refine perturb_InQ hqbQ hq0 hM'b hn'b hhC hsuppI hςp.le (fun j hj x => ?_) (fun x => ?_)
    · have := hhd j hj x
      have h1 : ς * |iteratedDeriv j h x| ≤ ς * (K ^ (m + 1) * Real.exp (A * N)) :=
        mul_le_mul_of_nonneg_left this hςp.le
      linarith [min_le_left (Mq - M') (n' - n0)]
    · have := hhd 0 (Nat.zero_le _) x
      rw [iteratedDeriv_zero] at this
      have h1 : ς * |h x| ≤ ς * (K ^ (m + 1) * Real.exp (A * N)) :=
        mul_le_mul_of_nonneg_left this hςp.le
      linarith [min_le_right (Mq - M') (n' - n0)]
  -- 两条核心估计
  have hHI : ∫ t in (0:ℝ)..1, |h t| ≤ Real.exp (A * N) / K := hhL1
  have hH0' : ‖Hh h 0‖ ≤ 6 := by
    have : (N : ℝ) / K ≤ 1 := by rw [div_le_one hK0p]; exact hNK
    linarith
  obtain ⟨hcore1, hcore2⟩ := core_lower (K0 := K0) hqbQ hqQ hn0 hm hq0 hK0 hr01 hflat
    hhC.continuous hsuppR (by linarith) hςp.le hHI hhH hH0'
  rw [← hR] at hcore1 hcore2
  rw [← hCe, ← hc1] at hcore1
  rw [← hE, ← hc1, ← hCl] at hcore2
  have hsq : (ς * (Real.exp (A * N) / K)) ^ 2 * K ^ 3 ≤ ς * (a0 * e1) := by
    have e : (ς * (Real.exp (A * N) / K)) ^ 2 * K ^ 3 =
        ς * (a0 * (δ * K * Real.exp (2 * A * N))) := by
      rw [hς, show 2 * A * (N:ℝ) = A * N + A * N by ring, Real.exp_add]
      first | (field_simp; ring) | field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkey2 ha0p.le) hςp.le
  have hdata : ∀ k : ℝ, |k| ≤ K → ‖dq (fun x => qb x + ς * h x) k - dq qb k‖ ≤ δ := by
    intro k hk
    refine (hcore1 k hk).trans (data_arith hς hδ ha0p ha01 ha0Ce ha0c1 ?_)
    have : c1 ^ 3 * K ^ 3 * (ς * (Real.exp (A * N) / K)) ^ 2 =
        c1 ^ 3 * ((ς * (Real.exp (A * N) / K)) ^ 2 * K ^ 3) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hsq (pow_nonneg hc10 3)
  refine ⟨fun x => qb x + ς * h x, qb, hqQ, hqbQ, hdata, fun T Tt hT hTt => ?_⟩
  -- `ℓ` 与 `‖q̂‖₂`
  have hℓ1 := hcore2 T Tt hT hTt
  have hℓ2 := ell_lower_class hqQ hqbQ hn0 hm hq0 hK0 hKa1 hKcH T Tt hT hTt
    (δ := δ) (fun k hk => hdata k (abs_le.2 hk))
  rw [← hR] at hℓ2
  rw [← hCo1, ← hCo2] at hℓ2
  set D := Damp (m + 1) K δ with hD
  have hDX : D = 1 + Real.log X := rfl
  have hD1 : 1 ≤ D := Damp_ge_one (by linarith)
  have hlogX : max T1 T2 ≤ Real.log X := by
    rw [← Real.exp_le_exp, Real.exp_log hXp]; exact hXe
  have hlogN : Real.log X + Real.log (lam / 2) ≤ Real.log N := by
    rw [← Real.log_mul hXp.ne' (div_pos hlam0 two_pos).ne']
    exact Real.log_le_log (mul_pos hXp (div_pos hlam0 two_pos)) (by linarith)
  have hEc : 0 ≤ E / n0 * c1 ^ 3 := mul_nonneg (div_nonneg hEp.le hn0.le) (pow_nonneg hc10 3)
  have hell : ς * (D / 8) ≤ ‖Bao.ell T Tt (eps T Tt)‖ := by
    have hT1x : 8 * (3 + E / n0 * (c1 ^ 3 * (a0 * e1)) + Cl) - 2 * Real.log (lam / 2) + 1 ≤
        Real.log X := by
      have := (le_max_left T1 T2).trans hlogX
      rw [hT1, hC2] at this; exact this
    refine ell_arith hℓ1 ?_ hhI hςp.le hlogN hT1x hDX
    have : E / n0 * (c1 ^ 3 * (ς * (Real.exp (A * N) / K)) ^ 2 * K ^ 3) =
        E / n0 * c1 ^ 3 * ((ς * (Real.exp (A * N) / K)) ^ 2 * K ^ 3) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hsq hEc
  have hT2D : Real.sqrt (128 * Co2) ≤ a0 * D := by
    have h1 : T2 ≤ D := by
      have := le_max_right T1 T2
      rw [hDX]; linarith
    rw [hT2, div_le_iff₀ ha0p] at h1; linarith
  exact final_arith hell hℓ2 hς ha0p hδ hD1 hT2D hCo1p hCo20

end PaperVerify.IM1

#print axioms PaperVerify.IM1.step3_lower
