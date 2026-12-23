import PaperVerify.ChenObs6

/-!
# Proposition 2.4: the bound for `ℓ'`
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory
open PaperVerify.RLM PaperVerify.Bao
open scoped ComplexConjugate Real

namespace PaperVerify.Chen

namespace Obs

variable {a : ℝ} (T : TS a) {M : Med} {μ Q : ℝ} (hZ : M.InZ μ Q)
include hZ

lemma FT_split {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    FT T x = (∫ k in (-a)..a, (epE T (M := M) k x - emE T (M := M) k x)) +
      ∫ k in (-a)..a, fTr M x (k : ℂ) := by
  have hep := (cont_epE T hZ).comp (continuous_id.prodMk (continuous_const (y := x)))
  have hem := (cont_emE T hZ).comp (continuous_id.prodMk (continuous_const (y := x)))
  have hp1 := (continuous_pzE hZ).comp (continuous_id.prodMk (continuous_const (y := x)))
  have hp2 := (continuous_pzE hZ.refl).comp (continuous_id.prodMk (continuous_const (y := 1 - x)))
  have e1 : FT T x = ∫ k in (-a)..a, ((epE T (M := M) k x - emE T (M := M) k x) +
      (pzE M.q k x - pzE (Med.refl M).q k (1 - x))) := by
    unfold FT; refine integral_congr fun k _ => ?_
    simp only [epE, emE]; ring
  rw [e1, intervalIntegral.integral_add (f := fun k => epE T (M := M) k x - emE T (M := M) k x)
    (g := fun k => pzE M.q k x - pzE (Med.refl M).q k (1 - x))
    ((hep.sub hem).intervalIntegrable _ _) ((hp1.sub hp2).intervalIntegrable _ _)]
  congr 1
  refine integral_congr fun k _ => ?_
  simp only [fTr, pm, pzE_eq k hx, pzE_eq k (mem_refl hx)]

variable {K : ℝ} {m : ℕ} (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
include hq hK

omit T in
lemma Cdec_nonneg : 0 ≤ Decay.Cdec μ Q K m := by
  unfold Decay.Cdec; have := Real.exp_pos (2 * Decay.Kγ μ K m)
  have : 0 ≤ Decay.Cr0 μ K m := by
    have h1 := Decay.MB_nonneg hZ hq hK
    have h2 : 0 ≤ Decay.Kγ μ K m := (Decay.γc_Bd hZ hq hK).nonneg
    unfold Decay.Cr0 Decay.Cres
    exact mul_nonneg (Real.exp_pos _).le (add_nonneg h1 (mul_nonneg h2 (sq_nonneg _)))
  have : 0 ≤ Med.Nbar Q := Real.sqrt_nonneg _
  positivity

omit T in
lemma c7_nonneg : 0 ≤ c7 μ Q K m := by
  have h1 := Cdec_nonneg hZ hq hK
  have hE : 0 ≤ Med.Ebar μ Q ^ 2 / μ := div_nonneg (sq_nonneg _) hZ.hμ.le
  unfold c7
  exact add_nonneg (mul_nonneg (by norm_num) hE)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hE) h1) (Real.exp_pos _).le)

/-- `A` and `B` of the Gronwall step -/
noncomputable def cA (μ Q K : ℝ) (m : ℕ) : ℝ := 2 / π * (c7 μ Q K m * (2 * (1 + Q)))
noncomputable def cB (μ Q K : ℝ) (m : ℕ) (a η : ℝ) : ℝ :=
  2 / π * (4 * a ^ 2 * (Med.Ebar μ Q ^ 2 / μ) * η ^ 2) + 4 / π * Decay.Cdec μ Q K m / a ^ (m - 1)

theorem ell'_le (hm : 4 ≤ m) (ha : 1 ≤ a) (hd : ∀ k, |k| ≤ a → T.d k = pz M.q k 0) {X η : ℝ}
    (hX : X ≤ 1) (hη : 0 ≤ η)
    (H : ∀ t ∈ Icc 0 X, ∀ k ∈ Icc (-a) a, ‖epE T (M := M) k t‖ ≤ η ∧ ‖emE T (M := M) k t‖ ≤ η)
    (Hl : ∀ t ∈ Icc 0 X, |ell T M t| ≤ 1) {x : ℝ} (hx : x ∈ Icc 0 X) :
    |ell' T M x| ≤ cA μ Q K m * (∫ t in (0:ℝ)..x, |ell T M t|) + cB μ Q K m a η := by
  have hx1 : x ∈ Icc (0:ℝ) 1 := ⟨hx.1, hx.2.trans hX⟩
  set S := ∫ k in (-a)..a, (epE T (M := M) k x - emE T (M := M) k x)
  set R := ∫ k in (-a)..a, fTr M x (k : ℂ)
  have hS := sum_bound T hZ hq hK hm ha hd hX hη H hx
  have hR := trace_trunc hZ hq hK (by omega : 2 ≤ m) hx1 ha
  have hell : ell' T M x = (2 / π * S).re + (2 / π * R - ((M.q1 x / (1 + M.q x) : ℝ) : ℂ)).re := by
    simp only [ell', FT_split T hZ hx1, sub_re, ofReal_re, mul_add, add_re]; ring
  -- `∫|h| ≤ 2(1+Q)∫|ℓ|`
  have hint : (∫ t in (0:ℝ)..x, |hh T M t|) ≤ 2 * (1 + Q) * ∫ t in (0:ℝ)..x, |ell T M t| := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hx.1 ((cont_hh T hZ).abs.intervalIntegrable _ _) ?_ ?_
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hx.1]
      exact (continuousOn_const.mul ((cont_ell T M hZ).abs)).mono (Icc_subset_Icc le_rfl hx1.2)
    · intro t ht
      exact hh_le T M hZ ⟨ht.1, ht.2.trans hx1.2⟩ (Hl t ⟨ht.1, ht.2.trans hx.2⟩)
  have hpi : 0 < 2 / π := by positivity
  have hc7 := c7_nonneg hZ hq hK
  rw [hell]
  refine (abs_add_le _ _).trans ?_
  have h1 : |(2 / π * S).re| ≤ 2 / π * ‖S‖ := by
    refine (abs_re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  have h2 : |(2 / π * R - ((M.q1 x / (1 + M.q x) : ℝ) : ℂ)).re| ≤ 4 / π * Decay.Cdec μ Q K m / a ^ (m - 1) :=
    (abs_re_le_norm _).trans (by rw [norm_sub_rev]; exact hR)
  have h3 : ‖S‖ ≤ c7 μ Q K m * (2 * (1 + Q) * ∫ t in (0:ℝ)..x, |ell T M t|) +
      4 * a ^ 2 * (Med.Ebar μ Q ^ 2 / μ) * η ^ 2 :=
    hS.trans (by gcongr)
  unfold cA cB
  have := mul_le_mul_of_nonneg_left h3 hpi.le
  nlinarith

end Obs

end PaperVerify.Chen
