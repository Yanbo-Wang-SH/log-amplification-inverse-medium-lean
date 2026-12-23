import PaperVerify.ChenObs8

/-!
# Proposition 2.4: one bootstrap step
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory
open PaperVerify.RLM PaperVerify.Bao
open scoped ComplexConjugate Real

namespace PaperVerify.Chen

namespace Obs

/-- the constants of Proposition 2.4 -/
noncomputable def cTr (μ Q K : ℝ) (m : ℕ) : ℝ := 4 / π * Decay.Cdec μ Q K m
noncomputable def cL (μ Q K : ℝ) (m : ℕ) : ℝ := Real.exp (cA μ Q K m) * (cTr μ Q K m + 1)
noncomputable def cH (μ Q K : ℝ) (m : ℕ) : ℝ := 2 * (1 + Q) * cL μ Q K m
noncomputable def cH' (μ Q K : ℝ) (m : ℕ) : ℝ :=
  3 * (1 + Q) * (cA μ Q K m * cL μ Q K m + cTr μ Q K m + 1) + Q / μ * cH μ Q K m
noncomputable def cD (μ Q K : ℝ) (m : ℕ) : ℝ := 2 * (|Ce μ Q (cH μ Q K m) (cH' μ Q K m)| + 1)
noncomputable def a0 (μ Q K : ℝ) (m : ℕ) : ℝ :=
  max 1 (max (8 / π * (Med.Ebar μ Q ^ 2 / μ) * cD μ Q K m ^ 2)
    (max (Med.Ebar μ Q ^ 2 / μ * cD μ Q K m ^ 2) (2 * cL μ Q K m)))

lemma Ce_div {μ Q H H' s : ℝ} (hμ : 0 < μ) (hs : 0 < s) :
    Ce μ Q (H / s) (H' / s) = Ce μ Q H H' / s := by
  have hE : 0 < Med.Ebar μ Q := by unfold Med.Ebar; positivity
  unfold Ce; field_simp

variable {a : ℝ} (T : TS a) {M : Med} {μ Q : ℝ} (hZ : M.InZ μ Q)
  {K : ℝ} {m : ℕ} (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
include hZ hq hK

omit T in
lemma cA_pos : 0 < cA μ Q K m := by
  have h1 := Cdec_nonneg hZ hq hK
  have hE : 0 < Med.Ebar μ Q ^ 2 / μ := div_pos (pow_pos (Ebar_pos hZ) 2) hZ.hμ
  have hc7 : 0 < c7 μ Q K m := by
    unfold c7
    exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) hE)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hE.le) h1) (Real.exp_pos _).le)
  unfold cA
  exact mul_pos (by positivity) (mul_pos hc7 (by linarith [hZ.hQ]))

omit T in
lemma cTr_nonneg : 0 ≤ cTr μ Q K m := by
  have := Cdec_nonneg hZ hq hK; unfold cTr; positivity

omit T in
lemma cL_nonneg : 0 ≤ cL μ Q K m := by
  have := cTr_nonneg hZ hq hK; unfold cL; positivity

theorem boot_step (hm : 4 ≤ m) (ha : a0 μ Q K m ≤ a) (hd : ∀ k, |k| ≤ a → T.d k = pz M.q k 0)
    {X : ℝ} (hX : X ≤ 1)
    (P : ∀ t ∈ Icc 0 X, |ell T M t| ≤ 1 ∧ ∀ k ∈ Icc (-a) a,
      ‖epE T (M := M) k t‖ ≤ cD μ Q K m / a ^ (m - 1) ∧ ‖emE T (M := M) k t‖ ≤ cD μ Q K m / a ^ (m - 1)) :
    ∀ t ∈ Icc 0 X, |ell T M t| ≤ 1 / 2 ∧ |hh T M t| ≤ cH μ Q K m / a ^ (m - 1) ∧
      |dh T M t| ≤ cH' μ Q K m / a ^ (m - 1) ∧ ∀ k ∈ Icc (-a) a,
      ‖epE T (M := M) k t‖ ≤ cD μ Q K m / 2 / a ^ (m - 1) ∧
      ‖emE T (M := M) k t‖ ≤ cD μ Q K m / 2 / a ^ (m - 1) := by
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha
  have ha8 : 8 / π * (Med.Ebar μ Q ^ 2 / μ) * cD μ Q K m ^ 2 ≤ a :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ha
  have haE : Med.Ebar μ Q ^ 2 / μ * cD μ Q K m ^ 2 ≤ a :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans ha
  have haL : 2 * cL μ Q K m ≤ a :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans ha
  have ha0 : 0 < a := by linarith
  set s := a ^ (m - 1) with hs_def
  have hs3 : a ^ 3 ≤ s := pow_le_pow_right₀ ha1 (by omega)
  have hspos : 0 < s := by positivity
  have hs1 : a ≤ s := by nlinarith [pow_le_pow_right₀ ha1 (show 1 ≤ 3 by norm_num), pow_one a]
  have hs2 : a ^ 2 ≤ s := (pow_le_pow_right₀ ha1 (show 2 ≤ 3 by norm_num)).trans hs3
  set E2 := Med.Ebar μ Q ^ 2 / μ with hE2
  have hE2p : 0 ≤ E2 := div_nonneg (sq_nonneg _) hZ.hμ.le
  set D := cD μ Q K m with hD
  have hDp : 0 < D := by rw [hD]; unfold cD; positivity
  set η := D / s with hη
  have hηp : 0 ≤ η := by positivity
  have hX1 : ∀ t ∈ Icc 0 X, t ∈ Icc (0:ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans hX⟩
  have H : ∀ t ∈ Icc 0 X, ∀ k ∈ Icc (-a) a, ‖epE T (M := M) k t‖ ≤ η ∧ ‖emE T (M := M) k t‖ ≤ η :=
    fun t ht k hk => (P t ht).2 k hk
  have Hl : ∀ t ∈ Icc 0 X, |ell T M t| ≤ 1 := fun t ht => (P t ht).1
  have hdd : ∀ k, |k| ≤ a → T.d k = pz M.q k 0 := hd
  -- the constant `B`
  have hTr := cTr_nonneg hZ hq hK
  have hB : cB μ Q K m a η ≤ (cTr μ Q K m + 1) / s := by
    unfold cB
    have e : 2 / π * (4 * a ^ 2 * E2 * η ^ 2) = (8 / π * E2 * D ^ 2) * a ^ 2 / s / s := by
      rw [hη]; field_simp; ring
    have h1 : (8 / π * E2 * D ^ 2) * a ^ 2 / s / s ≤ 1 / s := by
      have : (8 / π * E2 * D ^ 2) * a ^ 2 ≤ s := by
        calc (8 / π * E2 * D ^ 2) * a ^ 2 ≤ a * a ^ 2 := by gcongr
          _ = a ^ 3 := by ring
          _ ≤ s := hs3
      calc (8 / π * E2 * D ^ 2) * a ^ 2 / s / s ≤ s / s / s := by gcongr
        _ = 1 / s := by rw [div_self hspos.ne']
    have h2 : 4 / π * Decay.Cdec μ Q K m / s = cTr μ Q K m / s := rfl
    rw [e, h2, add_div]; linarith
  have hBnn : 0 ≤ cB μ Q K m a η := by
    have := Cdec_nonneg hZ hq hK
    unfold cB; positivity
  -- Gronwall for `ℓ`
  have hAp := cA_pos hZ hq hK
  have hG := gronwall_int (f := ell T M) (f' := ell' T M) hX hAp hBnn (cont_ell T M hZ)
    (fun x hx => hasDerivAt_ell T M hZ hx) (cont_ell' T M hZ) (ell_zero T M hZ)
    (fun x hx => ell'_le T hZ hq hK hm ha1 hdd hX hηp H Hl hx)
  set L := cL μ Q K m / s with hL
  have hLl : ∀ t ∈ Icc 0 X, |ell T M t| ≤ L := by
    intro t ht
    refine (hG t ht).trans ?_
    rw [hL, cL, mul_comm (Real.exp _), mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hB (Real.exp_pos _).le
  have hLn : 0 ≤ L := by have := cL_nonneg hZ hq hK; positivity
  have hL2 : L ≤ 1 / 2 := by
    have := cL_nonneg hZ hq hK
    calc L ≤ cL μ Q K m / a := div_le_div_of_nonneg_left this ha0 hs1
      _ ≤ 1 / 2 := by rw [div_le_iff₀ ha0]; linarith
  -- `h` and `h'`
  have hQ := hZ.hQ
  have hHh : ∀ t ∈ Icc 0 X, |hh T M t| ≤ cH μ Q K m / s := by
    intro t ht
    refine (hh_le T M hZ (hX1 t ht) (Hl t ht)).trans ?_
    have := mul_le_mul_of_nonneg_left (hLl t ht) (by linarith : (0:ℝ) ≤ 2 * (1 + Q))
    refine this.trans (le_of_eq ?_)
    rw [hL, cH]; ring
  have hint : ∀ x ∈ Icc 0 X, (∫ t in (0:ℝ)..x, |ell T M t|) ≤ L := by
    intro x hx
    have hC : ∀ t ∈ Set.uIoc (0:ℝ) x, ‖|ell T M t|‖ ≤ L := by
      intro t ht; rw [uIoc_of_le hx.1] at ht
      rw [Real.norm_eq_abs, abs_abs]; exact hLl t ⟨ht.1.le, ht.2.trans hx.2⟩
    have := norm_integral_le_of_norm_le_const hC
    rw [sub_zero, abs_of_nonneg hx.1] at this
    refine (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ this).trans ?_)
    exact mul_le_of_le_one_right hLn ((hX1 x hx).2)
  have hHd : ∀ t ∈ Icc 0 X, |dh T M t| ≤ cH' μ Q K m / s := by
    intro t ht
    have h1 := hh'_le T M hZ (hX1 t ht) (Hl t ht)
    have h2 := ell'_le T hZ hq hK hm ha1 hdd hX hηp H Hl ht
    have h3 : |ell' T M t| ≤ cA μ Q K m * L + (cTr μ Q K m + 1) / s :=
      h2.trans (add_le_add (mul_le_mul_of_nonneg_left (hint t ht) hAp.le) hB)
    have hQμ : 0 ≤ Q / μ := div_nonneg hQ hZ.hμ.le
    calc |dh T M t| ≤ 3 * (1 + Q) * |ell' T M t| + Q / μ * |hh T M t| := h1
      _ ≤ 3 * (1 + Q) * (cA μ Q K m * L + (cTr μ Q K m + 1) / s) + Q / μ * (cH μ Q K m / s) := by
          exact add_le_add (mul_le_mul_of_nonneg_left h3 (by linarith))
            (mul_le_mul_of_nonneg_left (hHh t ht) hQμ)
      _ = cH' μ Q K m / s := by rw [hL, cH']; field_simp; ring
  -- `e₊`, `e₋`
  have hq2 : E2 * (a * η ^ 2) ≤ 1 / s := by
    have e : E2 * (a * η ^ 2) = (E2 * D ^ 2) * a / s / s := by rw [hη]; field_simp
    rw [e]
    calc (E2 * D ^ 2) * a / s / s ≤ (a * a) / s / s := by gcongr
      _ ≤ s / s / s := by gcongr; nlinarith
      _ = 1 / s := by rw [div_self hspos.ne']
  have hCe : Ce μ Q (cH μ Q K m / s) (cH' μ Q K m / s) + E2 * (a * η ^ 2) ≤ D / 2 / s := by
    rw [Ce_div hZ.hμ hspos]
    have : Ce μ Q (cH μ Q K m) (cH' μ Q K m) ≤ |Ce μ Q (cH μ Q K m) (cH' μ Q K m)| := le_abs_self _
    have e : D / 2 / s = (|Ce μ Q (cH μ Q K m) (cH' μ Q K m)| + 1) / s := by rw [hD, cD]; ring
    rw [e, add_div]
    have := div_le_div_of_nonneg_right this hspos.le
    linarith
  intro t ht
  refine ⟨(hLl t ht).trans hL2, hHh t ht, hHd t ht, fun k hk => ⟨?_, ?_⟩⟩
  · have hk' : |k| ≤ a := abs_le.2 hk
    exact (ep_le T hZ hX hHh hHd hk' (hd k hk') (fun t' ht' => (H t' ht' k hk).1) ht).trans hCe
  · have hk' : |k| ≤ a := abs_le.2 hk
    exact (em_le T hZ hX hHh hHd hk' (fun t' ht' => (H t' ht' k hk).2) ht).trans hCe

end Obs

end PaperVerify.Chen
