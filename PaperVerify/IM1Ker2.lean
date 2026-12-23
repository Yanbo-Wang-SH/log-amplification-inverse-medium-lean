import PaperVerify.IM1Ker1

/-!
# lem:kernels(i)：`|Im Kf(k)| ≤ C|k|^{2−m}`（`|k| ≥ 1`）

`e^{A₋ᵉ} = e^z · conj(e^{−A₊ᵉ})`，`z = ik(J₋ − conj J₊)`，由 prop:chen(d)
`|z| ≤ 2C_d|k|^{1−m}`；`k(w + conj w)` 为实数，故 `|Im Kf| ≤ |k| c₁ |e^z − 1|`。
-/

open Complex Set MeasureTheory intervalIntegral Filter Topology
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen
open scoped ComplexConjugate

namespace PaperVerify.IM1

variable {M Mt : Med} {μ Q K : ℝ} {m : ℕ}

lemma Ape_eq (t u k : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    Ape M Mt t u k = I * k * ∫ τ in t..u, (pz M.q k τ + pz Mt.q k τ) := by
  unfold Ape
  congr 1
  exact integral_congr fun τ hτ => by
    have h := uIcc_subset_Icc ht hu hτ
    simp only [pzE_eq k h]

lemma Ame_eq (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q) (t u k : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Icc (0:ℝ) 1) :
    Ame M Mt t u k = I * k * ∫ τ in t..u, (pm M k τ + pm Mt k τ) := by
  unfold Ame
  congr 1
  exact integral_congr fun τ hτ => by
    have h := mem_refl (uIcc_subset_Icc ht hu hτ)
    simp only [pm, pzE_eq k h]

set_option maxHeartbeats 1000000 in
theorem abs_im_Kf_le (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q)
    (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
    (hqt : ContDiff ℝ (m + 1) Mt.q) (hKt : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i Mt.q x| ≤ K)
    (hm : 2 ≤ m) {t u : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) {k : ℝ} (hk : 1 ≤ |k|) :
    |(Kf M Mt t u k).im| ≤
      2 * c1D μ Q * Decay.Cdec μ Q K m * Real.exp (2 * Decay.Cdec μ Q K m) / |k| ^ (m - 2) := by
  set Cd := Decay.Cdec μ Q K m with hCd
  set c1 := c1D μ Q with hc1
  have hkp : 0 < |k| := by linarith
  have hkm : 0 < |k| ^ m := by positivity
  -- 两个积分
  set Jp := ∫ τ in t..u, (pz M.q k τ + pz Mt.q k τ) with hJp
  set Jm := ∫ τ in t..u, (pm M k τ + pm Mt k τ) with hJm
  have hsub : uIcc t u ⊆ Icc (0:ℝ) 1 := uIcc_subset_Icc ht hu
  -- `conj J₊ = ∫ conj p₊ + conj p̃₊`
  have hcJp : conj Jp = ∫ τ in t..u, (conj (pz M.q k τ) + conj (pz Mt.q k τ)) := by
    have e1 : Jp = ∫ τ in t..u, (pzE M.q k τ + pzE Mt.q k τ) := by
      rw [hJp]; exact integral_congr fun τ hτ => by simp only [pzE_eq k (hsub hτ)]
    rw [e1, conj_int (g := fun τ => pzE M.q k τ + pzE Mt.q k τ)
      ((pzE_cont_τ hZ k).add (pzE_cont_τ hZt k))]
    exact integral_congr fun τ hτ => by simp only [map_add, pzE_eq k (hsub hτ)]
  have hCd0 : 0 ≤ Cd := by
    have := (norm_nonneg _).trans (Decay.chen_d hZ hq hK (by omega) hk ht)
    rwa [le_div_iff₀ hkm, zero_mul] at this
  -- `‖J₋ − conj J₊‖ ≤ 2C_d/|k|^m`
  have hdiff : ‖Jm - conj Jp‖ ≤ 2 * Cd / |k| ^ m := by
    have hcm : ContinuousOn (fun τ => pm M k τ + pm Mt k τ) (uIcc t u) := by
      have h1 : ContinuousOn (fun τ => pm M k τ) (uIcc t u) :=
        ((pzE_refl_cont_τ hZ k).continuousOn).congr fun τ hτ => by
          simp only [pm, pzE_eq k (mem_refl (hsub hτ))]
      have h2 : ContinuousOn (fun τ => pm Mt k τ) (uIcc t u) :=
        ((pzE_refl_cont_τ hZt k).continuousOn).congr fun τ hτ => by
          simp only [pm, pzE_eq k (mem_refl (hsub hτ))]
      exact h1.add h2
    have hcp : ContinuousOn (fun τ => conj (pz M.q k τ) + conj (pz Mt.q k τ)) (uIcc t u) := by
      have h1 : ContinuousOn (fun τ => pz M.q k τ) (uIcc t u) :=
        ((pzE_cont_τ hZ k).continuousOn).congr fun τ hτ => by simp only [pzE_eq k (hsub hτ)]
      have h2 : ContinuousOn (fun τ => pz Mt.q k τ) (uIcc t u) :=
        ((pzE_cont_τ hZt k).continuousOn).congr fun τ hτ => by simp only [pzE_eq k (hsub hτ)]
      exact (continuous_conj.comp_continuousOn h1).add (continuous_conj.comp_continuousOn h2)
    rw [hJm, hcJp, ← intervalIntegral.integral_sub hcm.intervalIntegrable hcp.intervalIntegrable]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := u)
      (C := 2 * Cd / |k| ^ m)
      (f := fun τ => (pm M k τ + pm Mt k τ) - (conj (pz M.q k τ) + conj (pz Mt.q k τ)))
      fun τ hτ => by
        have hτ' : τ ∈ Icc (0:ℝ) 1 := hsub (uIoc_subset_uIcc hτ)
        have a1 := Decay.chen_d hZ hq hK (by omega) hk hτ'
        have a2 := Decay.chen_d hZt hqt hKt (by omega) hk hτ'
        rw [norm_sub_rev] at a1 a2
        calc ‖(pm M k τ + pm Mt k τ) - (conj (pz M.q k τ) + conj (pz Mt.q k τ))‖
            = ‖(pm M k τ - conj (pz M.q k τ)) + (pm Mt k τ - conj (pz Mt.q k τ))‖ := by ring_nf
          _ ≤ ‖pm M k τ - conj (pz M.q k τ)‖ + ‖pm Mt k τ - conj (pz Mt.q k τ)‖ := norm_add_le _ _
          _ ≤ Cd / |k| ^ m + Cd / |k| ^ m := add_le_add a1 a2
          _ = 2 * Cd / |k| ^ m := by ring
    refine hb.trans ?_
    have h1 : |u - t| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hu.1, hu.2]
    have h2 : 0 ≤ 2 * Cd / |k| ^ m := by positivity
    nlinarith
  -- `z`
  set w := cexp (-Ape M Mt t u k) with hw
  set z := I * k * (Jm - conj Jp) with hz
  have hAp : Ape M Mt t u k = I * k * Jp := Ape_eq t u k ht hu
  have hAm : Ame M Mt t u k = I * k * Jm := Ame_eq hZ hZt t u k ht hu
  have hexp : cexp (Ame M Mt t u k) = cexp z * conj w := by
    rw [hw, ← Complex.exp_conj, ← Complex.exp_add, hAm, hAp, hz]
    congr 1
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hzn : ‖z‖ ≤ 2 * Cd * |k| / |k| ^ m := by
    rw [hz, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |k| * ‖Jm - conj Jp‖ ≤ |k| * (2 * Cd / |k| ^ m) := mul_le_mul_of_nonneg_left hdiff hkp.le
      _ = 2 * Cd * |k| / |k| ^ m := by ring
  have hkk : |k| ≤ |k| ^ m := le_self_pow₀ hk (by omega)
  have hzn1 : ‖z‖ ≤ 2 * Cd := by
    refine hzn.trans ?_
    rw [div_le_iff₀ hkm]
    exact mul_le_mul_of_nonneg_left hkk (by positivity)
  have hwn : ‖w‖ ≤ c1 := norm_exp_negApe hZ hZt ht hu k
  -- `Im Kf = Im(k conj w (e^z − 1))`
  have hKf : Kf M Mt t u k = (k : ℂ) * (w + conj w) + (k : ℂ) * conj w * (cexp z - 1) := by
    unfold Kf; rw [hexp, ← hw]; ring
  have hre : ((k : ℂ) * (w + conj w)).im = 0 := by
    rw [Complex.add_conj]; simp
  rw [hKf, Complex.add_im, hre, zero_add]
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
  have he := norm_cexp_sub_one_le z
  have he2 : ‖z‖ * Real.exp ‖z‖ ≤ 2 * Cd * |k| / |k| ^ m * Real.exp (2 * Cd) :=
    mul_le_mul hzn (Real.exp_le_exp.2 hzn1) (Real.exp_pos _).le (by positivity)
  have hpow : |k| ^ m = |k| ^ (m - 2) * |k| ^ 2 := by rw [← pow_add]; congr 1; omega
  calc |k| * ‖w‖ * ‖cexp z - 1‖ ≤ |k| * c1 * (2 * Cd * |k| / |k| ^ m * Real.exp (2 * Cd)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hwn hkp.le) (he.trans he2) (norm_nonneg _)
          (mul_nonneg hkp.le ((norm_nonneg _).trans hwn))
    _ = 2 * c1 * Cd * Real.exp (2 * Cd) / |k| ^ (m - 2) := by
        rw [hpow]; first | (field_simp; ring) | field_simp

end PaperVerify.IM1

#print axioms PaperVerify.IM1.abs_im_Kf_le
