import PaperVerify.IM1Flat

/-!
# thm:small Step 3：扰动介质的两条核心估计（类层）

`q_ς = q_b + ςh`，`q_b` 在入口段平坦，`h` 支集在入口段内。
* `perturb_InQ`：导数与下界有余量时 `q_ς ∈ 𝒬`；
* `core_lower`：(i) `|d_ς − d_b| ≤ C_ε ς + c₁³K³(ςL₁)²`（`|k| ≤ K`）；
  (ii) `ς∫₁ᴷ Re(k𝓗) dk/k − (E/μ)(c₁³(ςL₁)²K³ + 6ςC_d(4A+3)) ≤ |ℓ|`。
-/

open Complex Real MeasureTheory Set Filter Topology intervalIntegral
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen PaperVerify.Chen.Obs

namespace PaperVerify.IM1

lemma perturb_InQ {n0 Mq : ℝ} {s : ℕ} {q0 qb h : ℝ → ℝ} {ς M' n' : ℝ}
    (hqb : InQ n0 Mq s q0 qb) (hq0 : ContDiff ℝ s q0)
    (hM' : ∀ j ≤ s, ∀ x, |iteratedDeriv j (fun y => qb y - q0 y) x| ≤ M')
    (hn' : ∀ x, n' ≤ 1 + qb x) (hh : ContDiff ℝ s h) (hsupp : ∀ x, x ∉ Icc (0:ℝ) 1 → h x = 0)
    (hς : 0 ≤ ς) (hbd : ∀ j ≤ s, ∀ x, ς * |iteratedDeriv j h x| ≤ Mq - M')
    (hbd0 : ∀ x, ς * |h x| ≤ n' - n0) :
    InQ n0 Mq s q0 (fun x => qb x + ς * h x) := by
  refine ⟨hqb.1.add (contDiff_const.mul hh), fun x hx => ?_, fun j hj x => ?_, fun x => ?_⟩
  · show qb x + ς * h x = 0
    rw [hqb.2.1 x hx, hsupp x hx]; ring
  · have h1 : ContDiff ℝ j (fun y => qb y - q0 y) := (hqb.1.sub hq0).of_le (by exact_mod_cast hj)
    have h2 : ContDiff ℝ j (fun y => ς * h y) :=
      (contDiff_const.mul hh).of_le (by exact_mod_cast hj)
    rw [show (fun y => (qb y + ς * h y) - q0 y) = (fun y => qb y - q0 y) + (fun y => ς * h y) by
        funext y; simp only [Pi.add_apply]; ring,
      iteratedDeriv_add h1.contDiffAt h2.contDiffAt, iteratedDeriv_const_mul_field]
    have a1 := hM' j hj x
    have a2 := hbd j hj x
    calc _ ≤ |iteratedDeriv j (fun y => qb y - q0 y) x| + |ς * iteratedDeriv j h x| := abs_add_le _ _
      _ ≤ M' + (Mq - M') := by rw [abs_mul, abs_of_nonneg hς]; linarith
      _ = Mq := by ring
  · show n0 ≤ 1 + (qb x + ς * h x)
    have := hn' x
    have := hbd0 x
    have : -(ς * |h x|) ≤ ς * h x := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) hς
    linarith

/-- `C_ε` -/
noncomputable def Ceps (μ Q K : ℝ) (m : ℕ) : ℝ :=
  6 * (2 * ((1 + Med.Ebar μ Q) / 2) ^ 2 + 2 * ((1 + Med.Ebar μ Q) / 2) *
    ((1 + Med.Ebar μ Q) / 2 + Decay.Cdec μ Q K m))

/-- `ℓ` 误差项中 `ς` 的系数 -/
noncomputable def Cell1 (μ Q K : ℝ) (m : ℕ) : ℝ :=
  Med.Ebar μ Q / μ * (6 * Decay.Cdec μ Q K m * (4 * ((1 + Med.Ebar μ Q) / 2) + 3))

set_option maxHeartbeats 1000000 in
theorem core_lower {n0 Mq K0 : ℝ} {m : ℕ} {q0 qb h : ℝ → ℝ} {ς Kc r0 L1 : ℝ}
    (hqb : InQ n0 Mq (m + 1) q0 qb) (hq : InQ n0 Mq (m + 1) q0 (fun x => qb x + ς * h x))
    (hn0 : 0 < n0) (hm : 4 ≤ m)
    (hq0 : ContDiff ℝ ((m + 1 : ℕ)) q0) (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0)
    (hr1 : r0 ≤ 1) (hflat : ∀ t ∈ Icc (0:ℝ) r0, qb t = 0) (hh : Continuous h)
    (hsupp : ∀ t ∈ Ioc r0 1, h t = 0) (hKc : 1 ≤ Kc) (hς : 0 ≤ ς)
    (hL1 : ∫ t in (0:ℝ)..1, |h t| ≤ L1)
    (hH : ∀ k : ℝ, |k| ≤ Kc → ‖(k : ℂ) * Hh h k‖ ≤ 6) (hH0 : ‖Hh h 0‖ ≤ 6) :
    (∀ k : ℝ, |k| ≤ Kc → ‖dq (fun x => qb x + ς * h x) k - dq qb k‖ ≤
        Ceps n0 (Mq + K0) (Mq + K0) m * ς + c1D n0 (Mq + K0) ^ 3 * Kc ^ 3 * (ς * L1) ^ 2) ∧
    ∀ (T Tt : TS Kc), (∀ k, T.d k = dq (fun x => qb x + ς * h x) k) → (∀ k, Tt.d k = dq qb k) →
      ς * (∫ k in (1:ℝ)..Kc, ((k : ℂ) * Hh h k).re / k) -
        (Med.Ebar n0 (Mq + K0) / n0 * (c1D n0 (Mq + K0) ^ 3 * (ς * L1) ^ 2 * Kc ^ 3) +
          Cell1 n0 (Mq + K0) (Mq + K0) m * ς) ≤ ‖Bao.ell T Tt (eps T Tt)‖ := by
  have hs : 3 ≤ m + 1 := by omega
  set M := toMed hqb hn0 hs with hMdef
  set Mt := toMed hq hn0 hs with hMtdef
  have hZ : M.InZ n0 (Mq + K0) := toMed_InZ hqb hn0 hs hq0 hK0
  have hZt : Mt.InZ n0 (Mq + K0) := toMed_InZ hq hn0 hs hq0 hK0
  have hcq : ContDiff ℝ (m + 1) M.q := by exact_mod_cast hqb.1
  have hcqt : ContDiff ℝ (m + 1) Mt.q := by exact_mod_cast hq.1
  have hKq := hqb.deriv_bound hq0 hK0
  have hKqt := hq.deriv_bound hq0 hK0
  set g : ℝ → ℝ := fun x => ς * h x with hg
  have hgc : Continuous g := continuous_const.mul hh
  have hqg : ∀ x, Mt.q x = M.q x + g x := fun x => rfl
  have hflat' : ∀ t ∈ Icc (0:ℝ) r0, M.q t = 0 := hflat
  have hsupp' : ∀ t ∈ Ioc r0 1, g t = 0 := fun t ht => by
    show ς * h t = 0; rw [hsupp t ht, mul_zero]
  have hHg : ∀ k, Hh g k = (ς : ℂ) * Hh h k := fun k => Hh_const_mul ς h k
  have hβ : ∀ k : ℝ, |k| ≤ Kc → ‖(k : ℂ) * Hh g k‖ ≤ 6 * ς := fun k hk => by
    rw [hHg, mul_left_comm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hς]
    have := hH k hk; nlinarith
  have hβ0 : ‖Hh g 0‖ ≤ 6 * ς := by
    rw [hHg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hς]; nlinarith
  have hLg : ∫ t in (0:ℝ)..1, |g t| ≤ ς * L1 := by
    have e : ∫ t in (0:ℝ)..1, |g t| = ς * ∫ t in (0:ℝ)..1, |h t| := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext t; rw [hg, abs_mul, abs_of_nonneg hς]
    rw [e]; exact mul_le_mul_of_nonneg_left hL1 hς
  have hLg0 : 0 ≤ ∫ t in (0:ℝ)..1, |g t| :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => abs_nonneg _
  have hLg2 : (∫ t in (0:ℝ)..1, |g t|) ^ 2 ≤ (ς * L1) ^ 2 := pow_le_pow_left₀ hLg0 hLg 2
  have hc10 := c1D_nonneg hZ
  constructor
  · intro k hk
    have := eps_sup hZ hZt hcq hKq (by omega) hgc hqg hr1 hflat' hsupp' hβ hβ0 hk
    unfold Ceps
    have hc3 : c1D n0 (Mq + K0) ^ 3 * Kc ^ 3 * (∫ t in (0:ℝ)..1, |g t|) ^ 2 ≤
        c1D n0 (Mq + K0) ^ 3 * Kc ^ 3 * (ς * L1) ^ 2 :=
      mul_le_mul_of_nonneg_left hLg2 (by positivity)
    calc _ = ‖pz Mt.q (k : ℂ) 0 - pz M.q (k : ℂ) 0‖ := rfl
      _ ≤ _ := this
      _ ≤ _ := by nlinarith
  · intro T Tt hT hTt
    have hKc1 : (1:ℝ) ≤ Kc := hKc
    have hp := ell_perturb hZ hZt hcq hKq hcqt hKqt (by omega) hgc hqg hr1 hflat' hsupp' hKc hβ hβ0
    rw [ell_eq_gam (M := Mt) (Mt := M) T Tt hKc (fun k => hT k) (fun k => hTt k)]
    have hI : ∫ k in (1:ℝ)..Kc, ((k : ℂ) * Hh g k).re / k =
        ς * ∫ k in (1:ℝ)..Kc, ((k : ℂ) * Hh h k).re / k := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun k _ => ?_
      show ((k : ℂ) * Hh g k).re / k = ς * (((k : ℂ) * Hh h k).re / k)
      rw [hHg, mul_left_comm, Complex.re_ofReal_mul]; ring
    rw [hI] at hp
    have hE : 0 < Med.Ebar n0 (Mq + K0) := Ebar_pos (M := M) hZ
    have hE0 : 0 ≤ Med.Ebar n0 (Mq + K0) / n0 := by positivity
    have h3 : Med.Ebar n0 (Mq + K0) / n0 * (c1D n0 (Mq + K0) ^ 3 * (∫ t in (0:ℝ)..1, |g t|) ^ 2 * Kc ^ 3) ≤
        Med.Ebar n0 (Mq + K0) / n0 * (c1D n0 (Mq + K0) ^ 3 * (ς * L1) ^ 2 * Kc ^ 3) := by
      apply mul_le_mul_of_nonneg_left _ hE0
      have : 0 ≤ c1D n0 (Mq + K0) ^ 3 := pow_nonneg hc10 3
      have hK3 : 0 ≤ Kc ^ 3 := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLg2 this) hK3
    unfold Cell1
    linarith

end PaperVerify.IM1

#print axioms PaperVerify.IM1.core_lower
