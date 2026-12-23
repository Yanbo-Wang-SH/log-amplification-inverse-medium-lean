import PaperVerify.ChenLin

/-!
# Chen's Proposition 2.1 (d): `|p̄₊ - p₋| ≤ c|k|^{-m}`, uniformly over the class

Step 1: the reflection coefficient `r = (ν - p₊)/(ν + p₊)` satisfies `|r(0)| ≤ C|k|^{-m}`
(compare with `R_m = Σ bₐ k^{-a}`, whose coefficients vanish at `0` and `1`).
Step 2: `r̄` and `s = (ν - p₋)/(ν + p₋)` solve the same Riccati equation, so `r̄ - s` propagates
from `x = 0` with a bounded factor; `p̄₊ - p₋ = -2ν(r̄ - s)/((1 + r̄)(1 + s))`.
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory
open PaperVerify.RLM
open scoped ComplexConjugate

namespace PaperVerify.Chen

namespace Decay

variable (M : Med)

/-- `ρ` -/
noncomputable def ρc (x : ℝ) : ℂ := ((rhoR M.q x : ℝ) : ℂ)
/-- `ν` -/
noncomputable def νc (x : ℝ) : ℂ := ((nu M.q x : ℝ) : ℂ)
/-- `q'` -/
noncomputable def qd (x : ℝ) : ℂ := ((deriv M.q x : ℝ) : ℂ)
/-- `w = q'ρ³/4` -/
noncomputable def wc (x : ℝ) : ℂ := (1 / 4 : ℂ) * (qd M x * ρc M x ^ 3)
/-- `γ = q'ρ²/4` -/
noncomputable def γc (x : ℝ) : ℂ := (1 / 4 : ℂ) * (qd M x * ρc M x ^ 2)

lemma qd_eq (x : ℝ) : deriv M.q x = M.q1 x := (M.hd x).deriv

lemma νρ (x : ℝ) : νc M x * ρc M x = 1 := by
  simp only [νc, ρc, rhoR, nu]
  have : Real.sqrt (1 + M.q x) ≠ 0 := (M.nu_pos x).ne'
  push_cast; field_simp

lemma νw (x : ℝ) : νc M x * wc M x = γc M x := by
  have h := νρ M x
  simp only [wc, γc]
  linear_combination (1 / 4 * qd M x * ρc M x ^ 2) * h

lemma wc_eq (x : ℝ) : wc M x = ((UHP.wf M x : ℝ) : ℂ) := by
  simp only [wc, qd, ρc, UHP.wf, UHP.rr, rhoR, qd_eq, nu]; push_cast; ring

lemma q1_vanish {x : ℝ} (hx : x ∉ Ioo (0:ℝ) 1) : M.q1 x = 0 := by
  simp only [mem_Ioo, not_and_or, not_lt] at hx
  rcases hx with hx | hx
  · rcases hx.lt_or_eq with h | rfl
    · exact M.q1_zero_of_lt h
    · exact M.q1_zero
  · rcases hx.lt_or_eq with h | rfl
    · exact M.q1_zero_of_gt h
    · exact M.q1_one

lemma wc_vanish {x : ℝ} (hx : x ∉ Ioo (0:ℝ) 1) : wc M x = 0 := by
  simp [wc, qd, qd_eq, q1_vanish M hx]

lemma γc_vanish {x : ℝ} (hx : x ∉ Ioo (0:ℝ) 1) : γc M x = 0 := by
  simp [γc, qd, qd_eq, q1_vanish M hx]

/-- the constants -/
noncomputable def Kρ (μ K : ℝ) (m : ℕ) : ℝ := Krho μ K m
noncomputable def Kw (μ K : ℝ) (m : ℕ) : ℝ :=
  1 / 4 * (2 ^ m * K * (2 ^ m * Kρ μ K m * (2 ^ m * Kρ μ K m * Kρ μ K m)))
noncomputable def Kγ (μ K : ℝ) (m : ℕ) : ℝ := 1 / 4 * (2 ^ m * K * (2 ^ m * Kρ μ K m * Kρ μ K m))
noncomputable def MB (μ K : ℝ) (m : ℕ) : ℝ := Mb m (Kρ μ K m) (Kγ μ K m) (Kw μ K m) m
noncomputable def βd (μ K : ℝ) (m : ℕ) : ℝ := Kγ μ K m * (1 + (m + 1) * MB μ K m)
noncomputable def Cres (μ K : ℝ) (m : ℕ) : ℝ := MB μ K m + Kγ μ K m * ((m + 1) * MB μ K m) ^ 2
noncomputable def Cr0 (μ K : ℝ) (m : ℕ) : ℝ := Real.exp (βd μ K m) * Cres μ K m

variable {M} {μ Q K : ℝ} {m : ℕ} (hZ : M.InZ μ Q) (hq : ContDiff ℝ (m + 1) M.q)
  (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
include hZ hq hK

lemma ρ_Bd : Bd m (Kρ μ K m) (ρc M) := rho_Bd hq hK hZ.hμ hZ.lb m le_rfl

lemma qd_Bd' : Bd m K (qd M) := qd_Bd hq hK hZ.hμ hZ.lb

lemma wc_Bd : Bd m (Kw μ K m) (wc M) := by
  have h := ((qd_Bd' hZ hq hK).mul (ρ_Bd hZ hq hK).pow3).const_mul (1 / 4 : ℂ)
  have hn : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by rw [norm_div, norm_one, Complex.norm_ofNat]
  rw [hn] at h; exact h

lemma γc_Bd : Bd m (Kγ μ K m) (γc M) := by
  have h2 : Bd m (2 ^ m * Kρ μ K m * Kρ μ K m) (fun x => ρc M x ^ 2) := by
    simpa [sq] using (ρ_Bd hZ hq hK).mul (ρ_Bd hZ hq hK)
  have h := ((qd_Bd' hZ hq hK).mul h2).const_mul (1 / 4 : ℂ)
  have hn : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by rw [norm_div, norm_one, Complex.norm_ofNat]
  rw [hn] at h; exact h

lemma b_Bd {a : ℕ} (ha : a ≤ m) :
    Bd (m + 1 - a) (MB μ K m) (bco (ρc M) (γc M) (wc M) a) :=
  bco_Bd (ρ_Bd hZ hq hK) (γc_Bd hZ hq hK) (wc_Bd hZ hq hK) m le_rfl a ha

lemma b_vanish {a : ℕ} (ha : a ≤ m) {x : ℝ} (hx : x ∉ Ioo (0:ℝ) 1) :
    bco (ρc M) (γc M) (wc M) a x = 0 :=
  bco_vanish (ρ_Bd hZ hq hK) (γc_Bd hZ hq hK) (wc_Bd hZ hq hK) (fun x hx => γc_vanish M hx)
    (fun x hx => wc_vanish M hx) a ha x hx

lemma b_C1 {a : ℕ} (ha : a ≤ m) : ContDiff ℝ 1 (bco (ρc M) (γc M) (wc M) a) :=
  (b_Bd hZ hq hK ha).1.of_le (by norm_cast; omega)

lemma MB_nonneg : 0 ≤ MB μ K m :=
  Mb_nonneg (ρ_Bd hZ hq hK) (γc_Bd hZ hq hK) (wc_Bd hZ hq hK) m

/-- **Step 1**: `|r(0)| ≤ C|k|^{-m}` -/
theorem r0_decay (hm : 1 ≤ m) {k : ℝ} (hk : 1 ≤ |k|) :
    ‖UHP.rf M (k : ℂ) 0‖ ≤ Cr0 μ K m / |k| ^ m := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; linarith
  have hkp : 0 < |k| := abs_pos.2 hk0
  set κ : ℂ := (k : ℂ)⁻¹
  have hkκ : (k : ℂ) * κ = 1 := mul_inv_cancel₀ (by exact_mod_cast hk0)
  have hκn : ‖κ‖ = 1 / |k| := by simp [κ]
  have hκ : ‖κ‖ ≤ 1 := by rw [hκn, div_le_one hkp]; exact hk
  have D := UHP.rdata hZ (k := (k : ℂ)) (by simp)
  set b := bco (ρc M) (γc M) (wc M)
  set R : ℝ → ℂ := fun x => Rs (ρc M) (γc M) (wc M) m κ x
  set Dr : ℝ → ℂ := fun x => ∑ a ∈ Finset.range (m + 1), deriv (b a) x * κ ^ a
  have hMB := MB_nonneg hZ hq hK
  have hRd : ∀ x, HasDerivAt R (Dr x) x := fun x => by
    have := HasDerivAt.fun_sum (u := Finset.range (m + 1)) (A := fun a y => b a y * κ ^ a)
      (A' := fun a => deriv (b a) x * κ ^ a) (x := x) fun a ha => by
        have ha' : a ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
        exact ((b_C1 hZ hq hK ha').differentiable (by simp) x).hasDerivAt.mul_const _
    simpa [R, Rs] using this
  have hRc : Continuous R := continuous_iff_continuousAt.2 fun x => (hRd x).continuousAt
  have hDrc : Continuous Dr := continuous_finsetSum _ fun a ha => by
    have ha' : a ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    exact (contDiff_one_iff_deriv.1 (b_C1 hZ hq hK ha')).2.mul continuous_const
  have hνC : Continuous (νc M) := continuous_ofReal.comp M.nu_cont
  have hγC : Continuous (γc M) := (γc_Bd hZ hq hK).1.continuous
  have hR1 : R 1 = 0 := by
    simp only [R, Rs]; exact Finset.sum_eq_zero fun a ha => by
      rw [b_vanish hZ hq hK (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)) (by simp), zero_mul]
  have hR0 : R 0 = 0 := by
    simp only [R, Rs]; exact Finset.sum_eq_zero fun a ha => by
      rw [b_vanish hZ hq hK (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)) (by simp), zero_mul]
  -- bounds on `R` and `Res`
  have hRle : ∀ x, ‖R x‖ ≤ (m + 1) * MB μ K m := fun x => by
    simp only [R, Rs]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ a ∈ Finset.range (m + 1), ‖b a x * κ ^ a‖ ≤ ∑ a ∈ Finset.range (m + 1), MB μ K m :=
          Finset.sum_le_sum fun a ha => by
            rw [norm_mul, norm_pow]
            have h1 := (b_Bd hZ hq hK (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))).le x
            have h2 : ‖κ‖ ^ a ≤ 1 := pow_le_one₀ (norm_nonneg _) hκ
            nlinarith [norm_nonneg (b a x), pow_nonneg (norm_nonneg κ) a]
      _ = _ := by simp
  have hRes : ∀ x, ‖Res (ρc M) (γc M) (wc M) m κ k (νc M) x‖ ≤ ‖κ‖ ^ m * Cres μ K m := fun x => by
    rw [res_eq (νρ M) (νw M) hkκ x hm]
    have hd : ‖deriv (b m) x‖ ≤ MB μ K m := by
      have := (b_Bd hZ hq hK le_rfl).2 1 (by omega) x
      simpa [iteratedDeriv_one] using this
    have hγ : ‖γc M x‖ ≤ Kγ μ K m := (γc_Bd hZ hq hK).le x
    have hsq := sq_sub_le (ρ := ρc M) (γ := γc M) (w := wc M) hκ x m
    have hsum : ∑ a ∈ Finset.range (m + 1), ‖b a x‖ ≤ (m + 1) * MB μ K m := by
      calc _ ≤ ∑ a ∈ Finset.range (m + 1), MB μ K m := Finset.sum_le_sum fun a ha =>
            (b_Bd hZ hq hK (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))).le x
        _ = _ := by simp
    have hsum2 : (∑ a ∈ Finset.range (m + 1), ‖b a x‖) ^ 2 ≤ ((m + 1) * MB μ K m) ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hsum 2
    have hKγ : 0 ≤ Kγ μ K m := (γc_Bd hZ hq hK).nonneg
    have hκm : 0 ≤ ‖κ‖ ^ m := pow_nonneg (norm_nonneg _) m
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    calc ‖deriv (b m) x‖ * ‖κ‖ ^ m + ‖γc M x‖ * ‖Rs (ρc M) (γc M) (wc M) m κ x ^ 2 -
          ∑ n ∈ Finset.range m, cco (ρc M) (γc M) (wc M) n x * κ ^ n‖
        ≤ MB μ K m * ‖κ‖ ^ m + Kγ μ K m * (‖κ‖ ^ m * ((m + 1) * MB μ K m) ^ 2) := by
          gcongr
          exact hsq.trans (mul_le_mul_of_nonneg_left hsum2 hκm)
      _ = ‖κ‖ ^ m * Cres μ K m := by simp only [Cres]; ring
  -- the error equation
  set e : ℝ → ℂ := fun x => UHP.rf M k x - R x
  set A : ℝ → ℂ := fun x => -(2 * I * k * νc M x + γc M x * (UHP.rf M k x + R x))
  set g : ℝ → ℂ := fun x => -Res (ρc M) (γc M) (wc M) m κ k (νc M) x
  have hResC : Continuous fun x => Res (ρc M) (γc M) (wc M) m κ k (νc M) x := by
    unfold Res
    exact (hDrc.add ((continuous_const.mul hνC).mul hRc)).sub (hγC.mul (continuous_const.sub (hRc.pow 2)))
  have hlin := lin_back (e := e) (A := A) (g := g) (D.rc.sub hRc.continuousOn)
    (((continuous_const.mul hνC).continuousOn.add (hγC.continuousOn.mul (D.rc.add hRc.continuousOn))).neg)
    hResC.neg.continuousOn
    (fun x hx => by
      have h := (D.dr x hx).sub (hRd x)
      refine h.congr_deriv ?_
      have hw : ((nu M.q x : ℝ) : ℂ) * ((UHP.wf M x : ℝ) : ℂ) = γc M x := by
        rw [← wc_eq M x]; exact νw M x
      simp only [A, e, g, Res, R, Dr]
      rw [show ((nu M.q x : ℝ) : ℂ) * ((UHP.wf M x : ℝ) : ℂ) * (1 - UHP.rf M k x ^ 2) =
        γc M x * (1 - UHP.rf M k x ^ 2) by rw [hw]]
      simp only [νc]; ring)
    (by simp only [e]; rw [D.r_one, hR1, sub_zero])
    (β := βd μ K m) (G := ‖κ‖ ^ m * Cres μ K m)
    (by simp only [βd]; have := (γc_Bd hZ hq hK).nonneg; positivity)
    (fun x hx => by
      simp only [A, Complex.neg_re, Complex.add_re]
      have h1 : (2 * I * (k : ℂ) * νc M x).re = 0 := by simp [νc, Complex.mul_re]
      rw [h1, zero_add, neg_le_neg_iff]
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul]
      have hγ : ‖γc M x‖ ≤ Kγ μ K m := (γc_Bd hZ hq hK).le x
      have hrR : ‖UHP.rf M k x + R x‖ ≤ 1 + (m + 1) * MB μ K m :=
        (norm_add_le _ _).trans (add_le_add (D.rle x hx) (hRle x))
      calc ‖γc M x‖ * ‖UHP.rf M k x + R x‖ ≤ Kγ μ K m * (1 + (m + 1) * MB μ K m) :=
            mul_le_mul hγ hrR (norm_nonneg _) (γc_Bd hZ hq hK).nonneg
        _ = βd μ K m := rfl)
    (fun x _ => by simp only [g, norm_neg]; exact hRes x)
  have h0 := hlin 0 ⟨le_rfl, zero_le_one⟩
  simp only [e, hR0, sub_zero] at h0
  refine h0.trans (le_of_eq ?_)
  rw [hκn, div_pow, one_pow, Cr0]; ring

omit hq hK in
lemma one_add_rf_ge {k : ℝ} {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    2 * Real.sqrt μ / (Med.Nbar Q + Med.Ebar μ Q) ≤ ‖1 + UHP.rf M (k : ℂ) x‖ := by
  have hd := UHP.den_ne hZ (k := (k : ℂ)) (by simp) hx
  have hn : (nu M.q x : ℂ) ≠ 0 := by exact_mod_cast (M.nu_pos x).ne'
  have e : 1 + UHP.rf M (k : ℂ) x = 2 * nu M.q x / (nu M.q x + pz M.q k x) := by
    rw [UHP.rf]; field_simp; ring
  rw [e, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (M.nu_pos x)]
  have hp := (pz_bound_real hZ k hx).1
  have hden : ‖(nu M.q x : ℂ) + pz M.q k x‖ ≤ Med.Nbar Q + Med.Ebar μ Q := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (M.nu_pos x)]
    linarith [hZ.nu_le x]
  have hpos : 0 < ‖(nu M.q x : ℂ) + pz M.q k x‖ := norm_pos_iff.2 hd
  exact div_le_div₀ (by linarith [M.nu_pos x]) (by linarith [hZ.nu_ge x]) hpos hden

/-- the reflection coefficient of `p₋` -/
noncomputable def sf (M : Med) (k : ℂ) (x : ℝ) : ℂ := UHP.rf (Med.refl M) k (1 - x)

omit hq hK in
lemma sf_eq (k : ℂ) (x : ℝ) :
    sf M k x = ((nu M.q x : ℂ) - pm M k x) / ((nu M.q x : ℂ) + pm M k x) := by
  simp only [sf, UHP.rf, pm, nu_refl]

omit hq hK in
lemma sf_deriv {k : ℝ} {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (sf M k) (2 * I * k * nu M.q x * sf M k x +
      nu M.q x * UHP.wf M x * (1 - sf M k x ^ 2)) x := by
  have h1x : 1 - x ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h := (UHP.rf_deriv hZ.refl (k := (k : ℂ)) (by simp) h1x).comp_const_sub 1 x
  refine h.congr_deriv ?_
  have hw : UHP.wf (Med.refl M) (1 - x) = -UHP.wf M x := by
    simp only [UHP.wf, UHP.rr, Med.refl, sub_sub_cancel]
    rw [show nu (fun x => M.q (1 - x)) (1 - x) = nu M.q x by simp [nu]]; ring
  rw [hw, nu_refl]; simp only [sf]; push_cast; ring

/-- the propagation constant -/
noncomputable def Cdec (μ Q K : ℝ) (m : ℕ) : ℝ :=
  2 * Med.Nbar Q * (Real.exp (2 * Kγ μ K m) * Cr0 μ K m) /
    (2 * Real.sqrt μ / (Med.Nbar Q + Med.Ebar μ Q)) ^ 2

/-- **Proposition 2.1 (d)**: `|p̄₊ - p₋| ≤ c|k|^{-m}` for real `|k| ≥ 1`, uniformly -/
theorem chen_d (hm : 1 ≤ m) {k : ℝ} (hk : 1 ≤ |k|) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖conj (pz M.q k x) - pm M k x‖ ≤ Cdec μ Q K m / |k| ^ m := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; linarith
  have hkp : 0 < |k| := abs_pos.2 hk0
  have D := UHP.rdata hZ (k := (k : ℂ)) (by simp)
  have Dr := UHP.rdata hZ.refl (k := (k : ℂ)) (by simp)
  set r := UHP.rf M (k : ℂ)
  set δ : ℝ → ℂ := fun x => conj (r x) - sf M k x
  have hsc : ContinuousOn (sf M k) (Icc 0 1) :=
    Dr.rc.comp (continuous_const.sub continuous_id).continuousOn fun x hx => mem_refl hx
  have hrc : ContinuousOn (fun x => conj (r x)) (Icc 0 1) := Complex.continuous_conj.comp_continuousOn D.rc
  have hνC : Continuous fun x => (nu M.q x : ℂ) := continuous_ofReal.comp M.nu_cont
  have hγC : Continuous (γc M) := (γc_Bd hZ hq hK).1.continuous
  have hKγ := (γc_Bd hZ hq hK).nonneg
  have hsle : ∀ x ∈ Icc (0:ℝ) 1, ‖sf M k x‖ ≤ 1 := fun x hx => Dr.rle _ (mem_refl hx)
  -- `δ' = (2ikν - γ(r̄ + s)) δ`
  have hlin := lin_fwd (δ := δ) (B := fun x => 2 * I * k * nu M.q x - γc M x * (conj (r x) + sf M k x))
    (hrc.sub hsc) (((continuous_const.mul hνC).continuousOn).sub (hγC.continuousOn.mul (hrc.add hsc)))
    (fun x hx => by
      have h1 := HasDerivAt.star (D.dr x hx)
      have h2 := sf_deriv hZ hx (k := k)
      have h := h1.sub h2
      refine h.congr_deriv ?_
      have hw : ((nu M.q x : ℝ) : ℂ) * ((UHP.wf M x : ℝ) : ℂ) = γc M x := by
        rw [← wc_eq M x]; exact νw M x
      simp only [δ, star_add, star_neg, star_mul', star_sub, star_one, star_pow, Complex.star_def,
        Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      rw [← hw]; ring)
    (β := 2 * Kγ μ K m) (by linarith)
    (fun x hx => by
      simp only [Complex.sub_re]
      have h1 : (2 * I * (k : ℂ) * (nu M.q x : ℂ)).re = 0 := by simp [Complex.mul_re]
      rw [h1, zero_sub]
      refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ?_)
      rw [norm_mul]
      have hγ : ‖γc M x‖ ≤ Kγ μ K m := (γc_Bd hZ hq hK).le x
      have hs : ‖conj (r x) + sf M k x‖ ≤ 2 := (norm_add_le _ _).trans (by
        rw [Complex.norm_conj]; linarith [D.rle x hx, hsle x hx])
      nlinarith [norm_nonneg (γc M x), norm_nonneg (conj (r x) + sf M k x)])
  have hδ0 : δ 0 = conj (r 0) := by
    simp only [δ, sf, sub_zero]; rw [Dr.r_one, sub_zero]
  have hδx := hlin x hx
  rw [hδ0, Complex.norm_conj] at hδx
  have hr0 := r0_decay hZ hq hK hm hk
  have hδ : ‖δ x‖ ≤ Real.exp (2 * Kγ μ K m) * Cr0 μ K m / |k| ^ m := by
    refine hδx.trans ?_
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hr0 (Real.exp_pos _).le
  -- the algebraic identity
  obtain ⟨he, h1r⟩ := UHP.pz_eq_rf hZ (k := (k : ℂ)) (by simp) hx
  obtain ⟨hem, h1s⟩ := UHP.pz_eq_rf hZ.refl (k := (k : ℂ)) (by simp) (mem_refl hx)
  rw [nu_refl] at hem
  have hpm : pm M k x = nu M.q x * (1 - sf M k x) / (1 + sf M k x) := hem
  have h1s' : 1 + sf M k x ≠ 0 := h1s
  have h1rc : 1 + conj (r x) ≠ 0 := by
    rw [show 1 + conj (r x) = conj (1 + r x) by simp]; exact (map_ne_zero _).2 h1r
  have hid : conj (pz M.q k x) - pm M k x = -2 * nu M.q x * δ x / ((1 + conj (r x)) * (1 + sf M k x)) := by
    rw [he, hpm]
    have h1r' : 1 + conj (UHP.rf M (k : ℂ) x) ≠ 0 := h1rc
    simp only [map_div₀, map_mul, map_sub, map_add, map_one, Complex.conj_ofReal, δ, r]
    field_simp; ring
  rw [hid]
  simp only [norm_div, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (M.nu_pos x)]
  have hℓ := one_add_rf_ge hZ (k := k) hx
  have hℓs : 2 * Real.sqrt μ / (Med.Nbar Q + Med.Ebar μ Q) ≤ ‖1 + sf M k x‖ := by
    have := one_add_rf_ge hZ.refl (k := k) (mem_refl hx); simpa [sf] using this
  have hℓ' : ‖1 + conj (r x)‖ = ‖1 + r x‖ := by
    rw [show 1 + conj (r x) = conj (1 + r x) by simp, Complex.norm_conj]
  rw [hℓ']
  have hℓpos : 0 < 2 * Real.sqrt μ / (Med.Nbar Q + Med.Ebar μ Q) := by
    have : 0 < Med.Ebar μ Q := by unfold Med.Ebar; positivity
    have := Real.sqrt_pos.2 hZ.hμ
    have := Real.sqrt_nonneg (1 + Q)
    unfold Med.Nbar; positivity
  set ℓ := 2 * Real.sqrt μ / (Med.Nbar Q + Med.Ebar μ Q)
  have hden : ℓ ^ 2 ≤ ‖1 + r x‖ * ‖1 + sf M k x‖ := by
    rw [sq]; exact mul_le_mul hℓ hℓs hℓpos.le (hℓpos.le.trans hℓ)
  rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hden) (by positivity)]
  have hN := hZ.nu_le x
  have hn0 := (M.nu_pos x).le
  have hδ' := hδ
  rw [le_div_iff₀ (by positivity)] at hδ'
  calc 2 * nu M.q x * ‖δ x‖ * |k| ^ m ≤ 2 * Med.Nbar Q * (Real.exp (2 * Kγ μ K m) * Cr0 μ K m) := by
        have : ‖δ x‖ * |k| ^ m ≤ Real.exp (2 * Kγ μ K m) * Cr0 μ K m := hδ'
        have h0 : 0 ≤ ‖δ x‖ * |k| ^ m := by positivity
        have : 0 ≤ Med.Nbar Q := Real.sqrt_nonneg _
        calc 2 * nu M.q x * ‖δ x‖ * |k| ^ m = 2 * nu M.q x * (‖δ x‖ * |k| ^ m) := by ring
          _ ≤ 2 * Med.Nbar Q * (Real.exp (2 * Kγ μ K m) * Cr0 μ K m) := by gcongr
    _ = Cdec μ Q K m * ℓ ^ 2 := by
        have hs : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.2 hZ.hμ).ne'
        have hNE : Med.Nbar Q + Med.Ebar μ Q ≠ 0 := by
          have : 0 < Med.Ebar μ Q := by unfold Med.Ebar; positivity
          have : 0 ≤ Med.Nbar Q := Real.sqrt_nonneg _
          linarith
        simp only [Cdec, ℓ]; field_simp
    _ ≤ Cdec μ Q K m * (‖1 + r x‖ * ‖1 + sf M k x‖) := by
        have : 0 ≤ Cdec μ Q K m := by
          unfold Cdec; have := Real.exp_pos (2 * Kγ μ K m)
          have : 0 ≤ Cr0 μ K m := by
            unfold Cr0 Cres; have := MB_nonneg hZ hq hK; positivity
          have : 0 ≤ Med.Nbar Q := Real.sqrt_nonneg _
          positivity
        exact mul_le_mul_of_nonneg_left hden this

end Decay

end PaperVerify.Chen
