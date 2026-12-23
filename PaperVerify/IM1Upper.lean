import PaperVerify.IM1Inter5

/-!
# thm:small 的上界（有限 `p`）

旧证明 `Bao.thm_Lp` 的结构是 `‖q̂‖_p ≤ C‖E‖_p ≤ C(2‖E − ℓ‖_p + 2|ℓ|)`，`|ℓ|` 的界（`ell_bound`）在
最后代入。这里平行地写出三层（`thm_Lp_ell`、`thm_Lp_ell_chen`、`thm_Lp_ell_exact`，证明取自
`thm_Lp`、`thm_Lp_chen`、`thm_Lp_exact`），把 `|ℓ| ≤ X` 作为假设；再由 lem:intermediate(ii)
（`ell_intermediate`）代入 `X = CδD`，得 `‖q_K − q̃_K‖_p ≤ Cδ(p + D)`（`upper_Lp_small`）。
-/

open Complex Real MeasureTheory Set Filter Topology intervalIntegral
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen PaperVerify.Chen.Obs

namespace PaperVerify.IM1

theorem thm_Lp_ell {k0 : ℝ} {M Mt : TS k0} {b B c1 c2 c3 c5 n2 Cr σ0 δ p : ℝ} {m : ℕ}
    (hM : ChenBd M b B c1 c2) (hMt : ChenBd Mt b B c1 c2) (hS : Symm M) (hSt : Symm Mt)
    (hC : Close M m c5) (hCt : Close Mt m c5) (hm : 4 ≤ m) (hk0 : 1 ≤ k0) (hc5 : 0 ≤ c5) (hb : 0 < b)
    (hc2 : 0 ≤ c2) (hn : ∀ x ∈ Icc (0:ℝ) 1, 1 + M.q x ≤ n2) (hnt : ∀ x ∈ Icc (0:ℝ) 1, 1 + Mt.q x ≤ n2)
    (H : DecHyp M Mt c3 Cr) (ha : ∀ x ∈ Icc (0:ℝ) 1, |H.a x| ≤ 1 / 2)
    {σd : ℝ → ℝ} (hσ : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt H.σ (σd x) x) (hσd : ContinuousOn σd (uIcc 0 1))
    (hσ0 : 0 < σ0) (hlow : ∀ x ∈ Icc (0:ℝ) 1, σ0 ≤ σd x) (hp : 2 ≤ p)
    (hHY : ∫ y in H.σ 0..H.σ 1, ‖ghat (k0 := k0) (eps M Mt) y‖ ^ p ≤
      2 * π * (HiR (k0 := k0) fun k => ‖eps M Mt k * gk k‖ ^ (p / (p - 1))) ^ (p - 1))
    (hδ : ∀ k ∈ Icc (-k0) k0, ‖eps M Mt k‖ ≤ δ) {X : ℝ}
    (hℓ : ‖Bao.ell M Mt (eps M Mt)‖ ≤ X) :
    (∫ x in (0:ℝ)..1, |M.q x - Mt.q x| ^ p) ^ (1 / p) ≤
      CEL c1 c5 n2 * (2 * (Cdec b c1 c2 c3 Cr σ0 * p * δ) + 2 * X) := by
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hn2 : 0 ≤ n2 := ((M.pos 0 h01).le).trans (hn 0 h01)
  have hc1 : 0 ≤ c1 := c1_nonneg' hM hMt (by linarith)
  have hCK : 0 ≤ CK c1 c5 := by unfold CK; positivity
  have he := cont_eps M Mt
  have hpi : (0:ℝ) < 2 / π := by positivity
  -- (EL2) with `φ = |q̂|`, `ψ = ‖E‖`
  have hEc : Continuous fun x => ‖Edata M Mt x‖ := (cont_EdE M Mt he).norm
  have key : ∀ x ∈ Icc (0:ℝ) 1, |qh M Mt x| ≤
      n2 * (2 / π) * ‖Edata M Mt x‖ + n2 * (2 / π) * CK c1 c5 * ∫ t in (0:ℝ)..x, |qh M Mt t| := by
    intro x hx
    have hr := congrArg norm (rep M Mt hx)
    rw [Complex.norm_real, Real.norm_eq_abs] at hr
    have e1 : ‖(2:ℂ) / (π:ℂ)‖ = 2 / π := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]; simp
    have e2 : ‖(2:ℂ) * I / (π:ℂ)‖ = 2 / π := by
      rw [norm_div, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]; simp
    have hlog : |Real.log (1 + M.q x) - Real.log (1 + Mt.q x)| ≤
        2 / π * ‖Edata M Mt x‖ + 2 / π * (CK c1 c5 * ∫ t in (0:ℝ)..x, |qh M Mt t|) := by
      rw [hr]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, e1, e2]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (kterm_bound M Mt hM hMt hS hSt hC hCt hm hk0 hc5 hx) hpi.le)
    have hq := abs_sub_le_log (M.pos x hx) (Mt.pos x hx) (hn x hx) (hnt x hx)
    have e3 : (1 + M.q x) - (1 + Mt.q x) = qh M Mt x := by simp [qh]
    rw [e3] at hq
    calc |qh M Mt x| ≤ n2 * |Real.log (1 + M.q x) - Real.log (1 + Mt.q x)| := hq
      _ ≤ n2 * (2 / π * ‖Edata M Mt x‖ + 2 / π * (CK c1 c5 * ∫ t in (0:ℝ)..x, |qh M Mt t|)) :=
          mul_le_mul_of_nonneg_left hlog hn2
      _ = _ := by ring
  have hEL := EL2 (p := p) (cont_qh M Mt).abs hEc (fun _ => abs_nonneg _) (fun _ => norm_nonneg _)
    (by positivity : 0 ≤ n2 * (2 / π)) (by positivity : 0 ≤ n2 * (2 / π) * CK c1 c5) (by linarith) key
  -- `‖E‖_p ≤ 2‖E - ℓ‖_p + 2|ℓ|`
  have hvc : Continuous fun x => ‖Edata M Mt x - Bao.ell M Mt (eps M Mt)‖ :=
    ((cont_EdE M Mt he).sub continuous_const).norm
  have hEℓ := Lp_le_two hEc hvc (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) (norm_nonneg (Bao.ell M Mt (eps M Mt))) (by linarith : (1:ℝ) ≤ p)
    fun x _ => by
      have := norm_sub_le (Edata M Mt x - Bao.ell M Mt (eps M Mt)) (-Bao.ell M Mt (eps M Mt))
      rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at this
      exact this
  have hdecp := decomp_Lp hM hMt H hb he hk0 hc2 hp hδ ha hσ hσd hσ0 hlow hHY
  -- assemble
  have hCEL : 0 ≤ CEL c1 c5 n2 := by unfold CEL; positivity
  have h1 : (∫ x in (0:ℝ)..1, ‖Edata M Mt x‖ ^ p) ^ (1 / p) ≤
      2 * (Cdec b c1 c2 c3 Cr σ0 * p * δ) + 2 * X := by
    refine hEℓ.trans ?_
    have : (∫ x in (0:ℝ)..1, ‖Edata M Mt x - Bao.ell M Mt (eps M Mt)‖ ^ p) ^ (1 / p) ≤
        Cdec b c1 c2 c3 Cr σ0 * p * δ := hdecp
    linarith [this, hℓ]
  calc (∫ x in (0:ℝ)..1, |M.q x - Mt.q x| ^ p) ^ (1 / p)
      = (∫ x in (0:ℝ)..1, |qh M Mt x| ^ p) ^ (1 / p) := rfl
    _ ≤ 2 * (n2 * (2 / π)) * (1 + n2 * (2 / π) * CK c1 c5 * Real.exp (n2 * (2 / π) * CK c1 c5)) *
        (∫ x in (0:ℝ)..1, ‖Edata M Mt x‖ ^ p) ^ (1 / p) := hEL
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hCEL


theorem thm_Lp_ell_chen {k0 : ℝ} {M Mt : TS k0} {q q1 qt qt1 : ℝ → ℝ} {b B c1 c2 c3 c5 n2 δ p Kq n1 dq0 dq1 D0 D1 : ℝ}
    {m : ℕ} (hM : ChenBd M b B c1 c2) (hMt : ChenBd Mt b B c1 c2) (hS : Symm M) (hSt : Symm Mt)
    (hC : Close M m c5) (hCt : Close Mt m c5) (hm : 4 ≤ m) (hk0 : 1 ≤ k0) (hc5 : 0 ≤ c5) (hb : 0 < b)
    (hc2 : 0 ≤ c2) (hn : ∀ x ∈ Icc (0:ℝ) 1, 1 + M.q x ≤ n2) (hnt : ∀ x ∈ Icc (0:ℝ) 1, 1 + Mt.q x ≤ n2)
    (E : ExpHyp M q q1 c3 Kq n1) (Et : ExpHyp Mt qt qt1 c3 Kq n1) (hn1 : 0 < n1) (hc3 : 0 ≤ c3)
    (hKq : 0 ≤ Kq) (hn2 : ∀ x ∈ Icc (0:ℝ) 1, 1 + q x ≤ n2) (hnt2 : ∀ x ∈ Icc (0:ℝ) 1, 1 + qt x ≤ n2)
    (hΔ : ∀ x ∈ Icc (0:ℝ) 1, |M.q x - q x| ≤ dq0) (hΔt : ∀ x ∈ Icc (0:ℝ) 1, |Mt.q x - qt x| ≤ dq0)
    (hΔ1 : ∀ x ∈ Icc (0:ℝ) 1, |qdF M x - q1 x| ≤ dq1) (hΔt1 : ∀ x ∈ Icc (0:ℝ) 1, |qdF Mt x - qt1 x| ≤ dq1)
    (hD0 : k0 ^ 2 * dq0 ≤ D0) (hD1 : k0 * dq1 ≤ D1) (hp : 2 ≤ p)
    (hHY : ∫ y in sig q qt 0..sig q qt 1, ‖ghat (k0 := k0) (eps M Mt) y‖ ^ p ≤
      2 * π * (HiR (k0 := k0) fun k => ‖eps M Mt k * gk k‖ ^ (p / (p - 1))) ^ (p - 1))
    (hδ : ∀ k ∈ Icc (-k0) k0, ‖eps M Mt k‖ ≤ δ)
    {X : ℝ} (hℓ : ‖Bao.ell M Mt (eps M Mt)‖ ≤ X) :
    (∫ x in (0:ℝ)..1, |M.q x - Mt.q x| ^ p) ^ (1 / p) ≤
      CEL c1 c5 n2 * (2 * (Cdec b c1 c2 (C3c B c3 Kq n1 n2 D0 D1) (Crc b c3 Kq n1 n2)
        (2 * Real.sqrt n1) * p * δ) + 2 * X) := by
  set H := decHyp_of hM hMt hb E Et hn1 hc3 hKq hn2 hnt2 hΔ hΔt hΔ1 hΔt1 hD0 hD1
  obtain ⟨ha, hσ, hσd, hlow⟩ := side_of E Et hn1
  exact thm_Lp_ell hM hMt hS hSt hC hCt hm hk0 hc5 hb hc2 hn hnt H ha hσ hσd
    (by have := Real.sqrt_pos.2 hn1; linarith) hlow hp hHY hδ hℓ


theorem thm_Lp_ell_exact {a μ Q K δ p : ℝ} {m : ℕ} {M Mt : Med} (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q)
    (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
    (hqt : ContDiff ℝ (m + 1) Mt.q) (hKt : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i Mt.q x| ≤ K)
    (hm : 4 ≤ m) (ha : a1 μ Q K m ≤ a) (T Tt : TS a)
    (hd : ∀ k, T.d k = pz M.q k 0) (hdt : ∀ k, Tt.d k = pz Mt.q k 0) (hp : 2 ≤ p)
    (hδ : ∀ k ∈ Icc (-a) a, ‖pz M.q k 0 - pz Mt.q k 0‖ ≤ δ) {X : ℝ}
    (hℓ : ‖Bao.ell T Tt (eps T Tt)‖ ≤ X) :
    (∫ x in (0:ℝ)..1, |T.q x - Tt.q x| ^ p) ^ (1 / p) ≤
      CEL (c1C μ Q K m) (c5C μ Q K m) (1 + Q + cH μ Q K m) *
        (2 * (Cdec (bC μ Q) (c1C μ Q K m) (c2C μ Q K m)
          (C3c (BC μ Q) (c3C μ Q K m) Q μ (1 + Q + cH μ Q K m) (cH μ Q K m) (cH' μ Q K m))
          (Crc (bC μ Q) (c3C μ Q K m) Q μ (1 + Q + cH μ Q K m)) (2 * Real.sqrt μ) * p * δ) + 2 * X) := by
  have ha0 : a0 μ Q K m ≤ a := (le_max_left _ _).trans ha
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha0
  have hapos : 0 < a := by linarith
  obtain ⟨hB, hS, hC, E⟩ := chen_pkg T hZ hq hK hm ha hd
  obtain ⟨hBt, hSt, hCt, Et⟩ := chen_pkg Tt hZt hqt hKt hm ha hdt
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hk00 : (0:ℝ) ∈ Icc (-a) a := ⟨by linarith, by linarith⟩
  have hc2 : 0 ≤ c2C μ Q K m := (norm_nonneg _).trans (hB.der_p 0 h01 0 hk00)
  have hc5 : 0 ≤ c5C μ Q K m := (Cdec_nonneg hZ hq hK).trans (le_max_left _ _)
  have hE := Ebar_pos (M := M) hZ
  have hμ := hZ.hμ
  have hQ := hZ.hQ
  have hb : 0 < bC μ Q := by unfold bC; positivity
  have hcL := cL_nonneg hZ hq hK
  have hcH : 0 ≤ cH μ Q K m := by unfold cH; positivity
  have hcH' : 0 ≤ cH' μ Q K m := by
    have := cA_pos hZ hq hK; have := cTr_nonneg hZ hq hK
    have : 0 ≤ Q / μ := div_nonneg hQ hμ.le
    unfold cH'; positivity
  have hc3 : 0 ≤ c3C μ Q K m := by
    have : 0 ≤ c3C μ Q K m := (norm_nonneg _).trans
      (by have := E.exp 0 h01 1 (by simp) (by simpa using ha1); simpa using this)
    exact this
  set s := a ^ (m - 1) with hs_def
  have hs1 : 1 ≤ s := one_le_pow₀ ha1
  have hs2 : a ^ 2 ≤ s := pow_le_pow_right₀ ha1 (by omega)
  have hspos : 0 < s := by linarith
  -- bounds on `q_a - q` and `q_a' - q'`
  have hΔ : ∀ (N : Med) (U : TS a), N.InZ μ Q → ContDiff ℝ (m + 1) N.q →
      (∀ i ≤ m + 1, ∀ x, |iteratedDeriv i N.q x| ≤ K) → (∀ k, U.d k = pz N.q k 0) →
      ∀ x ∈ Icc (0:ℝ) 1, |U.q x - N.q x| ≤ cH μ Q K m / s := fun N U hN hNq hNK hUd x hx =>
    (prop24 U hN hNq hNK hm ha0 (fun k _ => hUd k) hx).1
  have hΔ1 : ∀ (N : Med) (U : TS a), N.InZ μ Q → ContDiff ℝ (m + 1) N.q →
      (∀ i ≤ m + 1, ∀ x, |iteratedDeriv i N.q x| ≤ K) → (∀ k, U.d k = pz N.q k 0) →
      ∀ x ∈ Icc (0:ℝ) 1, |qdF U x - N.q1 x| ≤ cH' μ Q K m / s := fun N U hN hNq hNK hUd x hx =>
    prop24_deriv U hN hNq hNK hm ha0 (fun k _ => hUd k) hx
  have hn : ∀ (N : Med) (U : TS a), N.InZ μ Q → ContDiff ℝ (m + 1) N.q →
      (∀ i ≤ m + 1, ∀ x, |iteratedDeriv i N.q x| ≤ K) → (∀ k, U.d k = pz N.q k 0) →
      ∀ x ∈ Icc (0:ℝ) 1, 1 + U.q x ≤ 1 + Q + cH μ Q K m := by
    intro N U hN hNq hNK hUd x hx
    have h1 := hΔ N U hN hNq hNK hUd x hx
    have h2 := hN.b0 x hx
    have h3 : cH μ Q K m / s ≤ cH μ Q K m := div_le_self hcH hs1
    linarith [(abs_le.1 h1).2, (abs_le.1 h2).2]
  have hn2 : ∀ (N : Med), N.InZ μ Q → ∀ x ∈ Icc (0:ℝ) 1, 1 + N.q x ≤ 1 + Q + cH μ Q K m :=
    fun N hN x hx => by linarith [(abs_le.1 (hN.b0 x hx)).2]
  have hD0 : a ^ 2 * (cH μ Q K m / s) ≤ cH μ Q K m := by
    rw [mul_div_assoc', div_le_iff₀ hspos]; nlinarith
  have hD1 : a * (cH' μ Q K m / s) ≤ cH' μ Q K m := by
    rw [mul_div_assoc', div_le_iff₀ hspos]
    have : a ≤ s := (le_self_pow₀ ha1 (by norm_num : (2:ℕ) ≠ 0)).trans hs2
    nlinarith
  have heps : ∀ k ∈ Icc (-a) a, ‖eps T Tt k‖ ≤ δ := fun k hk => by
    simp only [eps, hd, hdt]; exact hδ k hk
  exact thm_Lp_ell_chen hB hBt hS hSt hC hCt hm ha1 hc5 hb hc2 (hn M T hZ hq hK hd)
    (hn Mt Tt hZt hqt hKt hdt) E Et hμ hc3 hQ (hn2 M hZ) (hn2 Mt hZt)
    (hΔ M T hZ hq hK hd) (hΔ Mt Tt hZt hqt hKt hdt)
    (hΔ1 M T hZ hq hK hd) (hΔ1 Mt Tt hZt hqt hKt hdt) hD0 hD1 hp
    (hy_gen (cont_eps T Tt) ha1 hp _ _) heps hℓ


/-- `ℓ`（无因子 `2/π`）与 `∫_{1≤|k|≤a} γ(k)/k` 的关系 -/
lemma ell_eq_gam {a : ℝ} (T Tt : TS a) {M Mt : Med} (ha : 1 ≤ a)
    (hd : ∀ k, T.d k = pz M.q k 0) (hdt : ∀ k, Tt.d k = pz Mt.q k 0) :
    ‖Bao.ell T Tt (eps T Tt)‖ =
      ‖(∫ k in -a..(-1), gam M Mt k / k) + ∫ k in (1:ℝ)..a, gam M Mt k / k‖ := by
  have hpt : ∀ k : ℝ, k ≠ 0 → eps T Tt k * (I * k)⁻¹ * (PP T Tt 0 k)⁻¹ = -I * (gam M Mt k / k) :=
    fun k hk => by
      have h1 : eps T Tt k = pz M.q k 0 - pz Mt.q k 0 := by simp only [eps, hd, hdt]
      have h2 : PP T Tt 0 k = pz M.q k 0 + pz Mt.q k 0 := by simp only [PP, T.init, Tt.init, hd, hdt]
      rw [h1, h2, gam, mul_inv, Complex.inv_I]
      ring
  have e1 : ∫ k in -a..(-1), eps T Tt k * (I * k)⁻¹ * (PP T Tt 0 k)⁻¹ =
      ∫ k in -a..(-1), -I * (gam M Mt k / k) := intervalIntegral.integral_congr fun k hk => by
    rw [uIcc_of_le (by linarith)] at hk; exact hpt k (by linarith [hk.2])
  have e2 : ∫ k in (1:ℝ)..a, eps T Tt k * (I * k)⁻¹ * (PP T Tt 0 k)⁻¹ =
      ∫ k in (1:ℝ)..a, -I * (gam M Mt k / k) := intervalIntegral.integral_congr fun k hk => by
    rw [uIcc_of_le ha] at hk; exact hpt k (by linarith [hk.1])
  unfold Bao.ell Hi
  rw [e1, e2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← mul_add,
    norm_mul, norm_neg, Complex.norm_I, one_mul]

/-- 算术：`C_E (2 C_d p δ + 2 C_ℓ δ D) ≤ C_E (2 max(0,C_d) + 2 C_ℓ) δ (p + D)` -/
lemma arith_up {CE Cd Cl δ p D : ℝ} (hCE : 0 ≤ CE) (hCl : 0 ≤ Cl) (hδ : 0 < δ) (hp : 2 ≤ p)
    (hD : 1 ≤ D) : CE * (2 * (Cd * p * δ) + 2 * (Cl * δ * D)) ≤
      CE * (2 * max 0 Cd + 2 * Cl) * δ * (p + D) := by
  have hm0 : 0 ≤ max 0 Cd := le_max_left _ _
  have hcd : Cd ≤ max 0 Cd := le_max_right _ _
  have hpδ : 0 ≤ p * δ := mul_nonneg (by linarith) hδ.le
  have e1 := mul_le_mul_of_nonneg_right hcd hpδ
  have e2 : 0 ≤ max 0 Cd * δ * D := by positivity
  have e3 : 0 ≤ Cl * δ * p := mul_nonneg (mul_nonneg hCl hδ.le) (by linarith)
  have h : 2 * (Cd * p * δ) + 2 * (Cl * δ * D) ≤ (2 * max 0 Cd + 2 * Cl) * δ * (p + D) := by
    nlinarith
  calc CE * (2 * (Cd * p * δ) + 2 * (Cl * δ * D)) ≤ CE * ((2 * max 0 Cd + 2 * Cl) * δ * (p + D)) :=
        mul_le_mul_of_nonneg_left h hCE
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- 组装：`‖q_K − q̃_K‖_p ≤ C_E (2 C_d p δ + 2 C_ℓ δ D)` -/
theorem upper_Lp_core {n0 Mq K0 a δ p : ℝ} {m : ℕ} {q0 q qt : ℝ → ℝ}
    (h : InQ n0 Mq (m + 1) q0 q) (ht : InQ n0 Mq (m + 1) q0 qt) (hn0 : 0 < n0) (hm : 4 ≤ m)
    (hq0 : ContDiff ℝ ((m + 1 : ℕ)) q0) (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0)
    (ha : Obs.a1 n0 (Mq + K0) (Mq + K0) m ≤ a) (ha2 : 2 ≤ a) (hδ0 : 0 < δ) (hp : 2 ≤ p)
    (T Tt : TS a) (hd : ∀ k, T.d k = dq q k) (hdt : ∀ k, Tt.d k = dq qt k)
    (hδ : ∀ k ∈ Icc (-a) a, ‖dq q k - dq qt k‖ ≤ δ) :
    (∫ x in (0:ℝ)..1, |T.q x - Tt.q x| ^ p) ^ (1 / p) ≤
      CEL (c1C n0 (Mq + K0) (Mq + K0) m) (c5C n0 (Mq + K0) (Mq + K0) m)
          (1 + (Mq + K0) + cH n0 (Mq + K0) (Mq + K0) m) *
        (2 * (Cdec (bC n0 (Mq + K0)) (c1C n0 (Mq + K0) (Mq + K0) m) (c2C n0 (Mq + K0) (Mq + K0) m)
          (C3c (BC n0 (Mq + K0)) (c3C n0 (Mq + K0) (Mq + K0) m) (Mq + K0) n0
            (1 + (Mq + K0) + cH n0 (Mq + K0) (Mq + K0) m) (cH n0 (Mq + K0) (Mq + K0) m)
            (cH' n0 (Mq + K0) (Mq + K0) m))
          (Crc (bC n0 (Mq + K0)) (c3C n0 (Mq + K0) (Mq + K0) m) (Mq + K0) n0
            (1 + (Mq + K0) + cH n0 (Mq + K0) (Mq + K0) m)) (2 * Real.sqrt n0) * p * δ) +
          2 * (CellQ n0 (Mq + K0) (Mq + K0) (m + 1) * δ * Damp (m + 1) a δ)) := by
  have hs : 3 ≤ m + 1 := by omega
  have hZ := toMed_InZ h hn0 hs hq0 hK0
  have hZt := toMed_InZ ht hn0 hs hq0 hK0
  have hℓ := ell_intermediate (M := toMed h hn0 hs) (Mt := toMed ht hn0 hs) hZ hZt (s := m + 1)
    (R := Mq + K0) (by exact_mod_cast h.1) (h.deriv_bound hq0 hK0 (m + 1) le_rfl)
    (by exact_mod_cast ht.1) (ht.deriv_bound hq0 hK0 (m + 1) le_rfl) ha2 hδ0
    (fun x hx => hδ x (abs_le.1 hx))
  rw [← ell_eq_gam (M := toMed h hn0 hs) (Mt := toMed ht hn0 hs) T Tt (by linarith)
    (fun k => hd k) (fun k => hdt k)] at hℓ
  exact thm_Lp_ell_exact (M := toMed h hn0 hs) (Mt := toMed ht hn0 hs) hZ hZt
    (by exact_mod_cast h.1) (h.deriv_bound hq0 hK0) (by exact_mod_cast ht.1) (ht.deriv_bound hq0 hK0)
    hm ha T Tt (fun k => hd k) (fun k => hdt k) hp hδ hℓ

end PaperVerify.IM1

#print axioms PaperVerify.IM1.thm_Lp_ell
#print axioms PaperVerify.IM1.upper_Lp_core
