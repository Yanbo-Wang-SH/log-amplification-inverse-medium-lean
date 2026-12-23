import PaperVerify.ChenObs11
import PaperVerify.BaoAsym

/-!
# Chen's results discharge the hypotheses of the stability theorems

For a medium `M ∈ Z(μ,Q)` with `q ∈ C^{m+1}`, `|q^{(i)}| ≤ K`, and a truncated solution `T`
whose Dirichlet data are the exact ones, `d(k) = p₊(0,k)`, we prove `ChenBd`, `Symm`,
`Close` and `ExpHyp` for `T` (Propositions 2.1 and 2.4 of the paper).
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory
open PaperVerify.RLM PaperVerify.Bao
open scoped ComplexConjugate Real

namespace PaperVerify.Chen

namespace Obs

/-- the constants -/
noncomputable def a1 (μ Q K : ℝ) (m : ℕ) : ℝ :=
  max (a0 μ Q K m) (max (cD μ Q K m) (cD μ Q K m * Med.Ebar μ Q / μ))
noncomputable def bC (μ Q : ℝ) : ℝ := μ / (2 * Med.Ebar μ Q)
noncomputable def BC (μ Q : ℝ) : ℝ := Med.Ebar μ Q + 1
noncomputable def c1C (μ Q K : ℝ) (m : ℕ) : ℝ := Med.Ebar μ Q ^ 2 / μ * Real.exp (cD μ Q K m)
noncomputable def c2C (μ Q K : ℝ) (m : ℕ) : ℝ :=
  Med.Hbar μ Q * (Med.Nbar Q + Med.Ebar μ Q) + cH μ Q K m + cD μ Q K m / 2 * (2 * Med.Ebar μ Q + 1)
noncomputable def c5C (μ Q K : ℝ) (m : ℕ) : ℝ := max (Decay.Cdec μ Q K m) (cD μ Q K m)
noncomputable def c3C (μ Q K : ℝ) (m : ℕ) : ℝ := c3r μ Q + cD μ Q K m / 2

lemma osc_aux {f g e : ℝ → ℂ} (hg : Continuous g) (he : Continuous e) {t x k a c ε : ℝ}
    (hfge : ∀ τ ∈ uIcc t x, f τ = g τ + e τ) (hgb : ‖cexp (2 * I * k * ∫ τ in t..x, g τ)‖ ≤ c)
    (heb : ∀ τ ∈ uIcc t x, ‖e τ‖ ≤ ε) (hxt : |x - t| ≤ 1) (hk : |k| ≤ a) (hε : 0 ≤ ε) :
    ‖cexp (2 * I * k * ∫ τ in t..x, f τ)‖ ≤ c * Real.exp (2 * a * ε) := by
  have e1 : ∫ τ in t..x, f τ = (∫ τ in t..x, g τ) + ∫ τ in t..x, e τ := by
    rw [← intervalIntegral.integral_add (hg.intervalIntegrable _ _) (he.intervalIntegrable _ _)]
    exact integral_congr hfge
  rw [e1, mul_add, Complex.exp_add, norm_mul]
  have hJ : ‖∫ τ in t..x, e τ‖ ≤ ε := by
    have := norm_integral_le_of_norm_le_const (a := t) (b := x)
      (fun τ hτ => heb τ (uIoc_subset_uIcc hτ))
    exact this.trans (mul_le_of_le_one_right hε hxt)
  have h2 : ‖cexp (2 * I * k * ∫ τ in t..x, e τ)‖ ≤ Real.exp (2 * a * ε) := by
    refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_I, Complex.norm_ofNat, norm_real, Real.norm_eq_abs,
      mul_one]
    have : 0 ≤ a := (abs_nonneg k).trans hk
    gcongr
  exact mul_le_mul hgb h2 (norm_nonneg _) ((norm_nonneg _).trans hgb)

variable {a : ℝ} (T : TS a) {M : Med} {μ Q : ℝ} (hZ : M.InZ μ Q)
  {K : ℝ} {m : ℕ} (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
include hZ hq hK

theorem chen_pkg (hm : 4 ≤ m) (ha : a1 μ Q K m ≤ a) (hd : ∀ k, T.d k = pz M.q k 0) :
    ChenBd T (bC μ Q) (BC μ Q) (c1C μ Q K m) (c2C μ Q K m) ∧ Symm T ∧ Close T m (c5C μ Q K m) ∧
      ExpHyp T M.q M.q1 (c3C μ Q K m) Q μ := by
  have ha0 : a0 μ Q K m ≤ a := (le_max_left _ _).trans ha
  have haD : cD μ Q K m ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans ha
  have haE : cD μ Q K m * Med.Ebar μ Q / μ ≤ a := ((le_max_right _ _).trans (le_max_right _ _)).trans ha
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha0
  have hapos : 0 < a := by linarith
  have hdd : ∀ k, |k| ≤ a → T.d k = pz M.q k 0 := fun k _ => hd k
  have hE := Ebar_pos (M := M) hZ
  have hμ := hZ.hμ
  set s := a ^ (m - 1) with hs_def
  have hs1 : a ≤ s := by
    calc a = a ^ 1 := (pow_one a).symm
      _ ≤ s := pow_le_pow_right₀ ha1 (by omega)
  have hspos : 0 < s := by linarith
  set D := cD μ Q K m with hD
  have hDp : 0 < D := by rw [hD]; unfold cD; positivity
  set ε := D / 2 / s with hε
  have hεp : 0 ≤ ε := by positivity
  have haε : a * ε ≤ D / 2 := by
    rw [hε, mul_div_assoc']
    rw [div_le_iff₀ hspos]; nlinarith
  have hε1 : ε ≤ 1 := by
    have : ε ≤ D / 2 / a := div_le_div_of_nonneg_left (by positivity) hapos hs1
    refine this.trans ?_
    rw [div_le_iff₀ hapos]; linarith
  have hεμ : ε ≤ μ / (2 * Med.Ebar μ Q) := by
    have : ε ≤ D / 2 / a := div_le_div_of_nonneg_left (by positivity) hapos hs1
    refine this.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : D * Med.Ebar μ Q ≤ a * μ := by rwa [div_le_iff₀ hμ] at haE
    nlinarith
  have P := fun x (hx : x ∈ Icc (0:ℝ) 1) => prop24 T hZ hq hK hm ha0 hdd hx
  have hcH : 0 ≤ cH μ Q K m := by
    have := cL_nonneg hZ hq hK; have := hZ.hQ; unfold cH; positivity
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  -- re_p
  · intro x hx k hk
    have h1 := (P x hx).2 k (abs_le.2 hk) |>.1
    have h2 := (pz_bound_real hZ k hx).2
    have h3 : |(T.p x k - pz M.q k x).re| ≤ ε := (abs_re_le_norm _).trans h1
    have : (T.p x k).re = (pz M.q k x).re + (T.p x k - pz M.q k x).re := by simp
    have h4 : μ / Med.Ebar μ Q - μ / (2 * Med.Ebar μ Q) = bC μ Q := by unfold bC; field_simp; ring
    rw [this]; linarith [(abs_le.1 h3).1]
  -- re_pm
  · intro x hx k hk
    have h1 := (P x hx).2 k (abs_le.2 hk) |>.2
    have h2 := (pm_bound_real hZ k hx).2
    have h3 : |(T.pm x k - pm M k x).re| ≤ ε := (abs_re_le_norm _).trans h1
    have : (T.pm x k).re = (pm M k x).re + (T.pm x k - pm M k x).re := by simp
    have h4 : μ / Med.Ebar μ Q - μ / (2 * Med.Ebar μ Q) = bC μ Q := by unfold bC; field_simp; ring
    rw [this]; linarith [(abs_le.1 h3).1]
  -- nm_p
  · intro x hx k hk
    have h1 := (P x hx).2 k (abs_le.2 hk) |>.1
    have h2 := (pz_bound_real hZ k hx).1
    calc ‖T.p x k‖ = ‖pz M.q k x + (T.p x k - pz M.q k x)‖ := by ring_nf
      _ ≤ ‖pz M.q k x‖ + ‖T.p x k - pz M.q k x‖ := norm_add_le _ _
      _ ≤ BC μ Q := by unfold BC; linarith
  -- nm_pm
  · intro x hx k hk
    have h1 := (P x hx).2 k (abs_le.2 hk) |>.2
    have h2 := (pm_bound_real hZ k hx).1
    calc ‖T.pm x k‖ = ‖pm M k x + (T.pm x k - pm M k x)‖ := by ring_nf
      _ ≤ ‖pm M k x‖ + ‖T.pm x k - pm M k x‖ := norm_add_le _ _
      _ ≤ BC μ Q := by unfold BC; linarith
  -- osc_p
  · intro t ht x hx k hk
    have huI : ∀ τ ∈ uIcc t x, τ ∈ Icc (0:ℝ) 1 := fun τ hτ =>
      ⟨le_trans (le_min ht.1 hx.1) hτ.1, le_trans hτ.2 (max_le ht.2 hx.2)⟩
    have hec : Continuous fun τ => epE T (M := M) k τ := by
      have h3 := (cont_epE T hZ).comp (continuous_const.prodMk continuous_id :
        Continuous fun t : ℝ => ((k, t) : ℝ × ℝ))
      simp only [Function.comp_def] at h3
      exact h3
    have hg := osc_bound_real hZ k ht hx
    rw [show (∫ τ in t..x, pz M.q k τ) = ∫ τ in t..x, pzE M.q k τ from
      integral_congr fun τ hτ => (pzE_eq k (huI τ hτ)).symm] at hg
    have := osc_aux (f := fun τ => T.p τ k) (pzE_cont_τ hZ k) hec
      (fun τ _ => by simp only [epE]; ring) hg
      (fun τ hτ => by
        rw [epE_eq T hZ (huI τ hτ)]; exact ((P τ (huI τ hτ)).2 k (abs_le.2 hk)).1)
      (abs_sub_le_iff.2 ⟨by linarith [hx.2, ht.1], by linarith [hx.1, ht.2]⟩) (abs_le.2 hk) hεp
    refine this.trans ?_
    unfold c1C
    have : 0 ≤ Med.Ebar μ Q ^ 2 / μ := div_nonneg (sq_nonneg _) hμ.le
    gcongr
    linarith
  -- osc_pm
  · intro t ht x hx k hk
    have huI : ∀ τ ∈ uIcc t x, τ ∈ Icc (0:ℝ) 1 := fun τ hτ =>
      ⟨le_trans (le_min ht.1 hx.1) hτ.1, le_trans hτ.2 (max_le ht.2 hx.2)⟩
    have hec : Continuous fun τ => emE T (M := M) k τ := by
      have h3 := (cont_emE T hZ).comp (continuous_const.prodMk continuous_id :
        Continuous fun t : ℝ => ((k, t) : ℝ × ℝ))
      simp only [Function.comp_def] at h3
      exact h3
    have hg := pm_osc_bound_real hZ k ht hx
    rw [show (∫ τ in t..x, pm M k τ) = ∫ τ in t..x, pzE (Med.refl M).q k (1 - τ) from
      integral_congr fun τ hτ => by simp only [pm, pzE_eq k (mem_refl (huI τ hτ))]] at hg
    have := osc_aux (f := fun τ => T.pm τ k) (pzE_refl_cont_τ hZ k) hec
      (fun τ _ => by simp only [emE]; ring) hg
      (fun τ hτ => by
        rw [emE_eq T hZ (huI τ hτ)]; exact ((P τ (huI τ hτ)).2 k (abs_le.2 hk)).2)
      (abs_sub_le_iff.2 ⟨by linarith [hx.2, ht.1], by linarith [hx.1, ht.2]⟩) (abs_le.2 hk) hεp
    refine this.trans ?_
    unfold c1C
    have : 0 ≤ Med.Ebar μ Q ^ 2 / μ := div_nonneg (sq_nonneg _) hμ.le
    gcongr
    linarith
  -- der_p
  · intro x hx k hk
    have hk' : |k| ≤ a := abs_le.2 hk
    have h1 := deriv_bound_real hZ k hx
    have h2 := (P x hx).1
    have h3 := ((P x hx).2 k hk').1
    have h4 := (pz_bound_real hZ k hx).1
    have hsum : ‖T.p x k + pz M.q k x‖ ≤ 2 * Med.Ebar μ Q + 1 := by
      calc ‖T.p x k + pz M.q k x‖ = ‖(T.p x k - pz M.q k x) + 2 * pz M.q k x‖ := by ring_nf
        _ ≤ ‖T.p x k - pz M.q k x‖ + ‖(2:ℂ) * pz M.q k x‖ := norm_add_le _ _
        _ ≤ ε + 2 * Med.Ebar μ Q := by
            rw [norm_mul, Complex.norm_ofNat]; linarith
        _ ≤ _ := by linarith
    have hka : |k| * (cH μ Q K m / s) ≤ cH μ Q K m := by
      calc |k| * (cH μ Q K m / s) ≤ a * (cH μ Q K m / s) := by gcongr
        _ = cH μ Q K m * (a / s) := by ring
        _ ≤ cH μ Q K m * 1 := by gcongr; rw [div_le_one hspos]; exact hs1
        _ = _ := mul_one _
    have hke : |k| * ε ≤ D / 2 := (mul_le_mul_of_nonneg_right hk' hεp).trans haε
    calc ‖I * k * (1 + T.q x) - I * k * T.p x k ^ 2‖
        = ‖(I * k * ((1 + M.q x : ℝ) : ℂ) - I * k * pz M.q k x ^ 2) +
            I * k * ((T.q x - M.q x : ℝ) : ℂ) -
            I * k * ((T.p x k - pz M.q k x) * (T.p x k + pz M.q k x))‖ := by
          congr 1; push_cast; ring
      _ ≤ ‖I * k * ((1 + M.q x : ℝ) : ℂ) - I * k * pz M.q k x ^ 2‖ +
            ‖I * k * ((T.q x - M.q x : ℝ) : ℂ)‖ +
            ‖I * k * ((T.p x k - pz M.q k x) * (T.p x k + pz M.q k x))‖ := by
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact norm_add_le _ _
      _ ≤ Med.Hbar μ Q * (Med.Nbar Q + Med.Ebar μ Q) + cH μ Q K m +
            D / 2 * (2 * Med.Ebar μ Q + 1) := by
          rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, norm_real,
            Real.norm_eq_abs, norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs,
            norm_mul]
          have hA : |k| * |T.q x - M.q x| ≤ cH μ Q K m :=
            (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans hka
          have hB : |k| * (‖T.p x k - pz M.q k x‖ * ‖T.p x k + pz M.q k x‖) ≤
              D / 2 * (2 * Med.Ebar μ Q + 1) := by
            calc |k| * (‖T.p x k - pz M.q k x‖ * ‖T.p x k + pz M.q k x‖)
                ≤ |k| * (ε * (2 * Med.Ebar μ Q + 1)) := by gcongr
              _ = (|k| * ε) * (2 * Med.Ebar μ Q + 1) := by ring
              _ ≤ D / 2 * (2 * Med.Ebar μ Q + 1) := by gcongr
          linarith
      _ = c2C μ Q K m := by unfold c2C; rw [hD]
  -- Symm
  · refine symm_of_data T fun k => ?_
    rw [hd, hd]; push_cast; exact pz_neg M.qc (UHP.hN hZ) (UHP.hqN hZ) k ⟨le_rfl, zero_le_one⟩
  -- Close
  · intro x hx k hk1 hka
    have hk' : |k| ≤ a := abs_le.2 ⟨by linarith, hka⟩
    have h1 := (P x hx).2 k hk'
    have hkabs : 1 ≤ |k| := by rw [abs_of_pos (by linarith)]; exact hk1
    have h2 := Decay.chen_d hZ hq hK (by omega : 1 ≤ m) hkabs hx
    rw [abs_of_pos (by linarith : (0:ℝ) < k)] at h2
    have e : T.pm x k - conj (T.p x k) =
        (T.pm x k - pm M k x) - (conj (pz M.q k x) - pm M k x) + conj (pz M.q k x - T.p x k) := by
      rw [map_sub]; ring
    have hc5a : Decay.Cdec μ Q K m ≤ c5C μ Q K m := le_max_left _ _
    have hc5b : D ≤ c5C μ Q K m := le_max_right _ _
    have hkm : 0 ≤ 1 / k ^ m := by have : 0 < k := by linarith
                                   positivity
    calc ‖T.pm x k - conj (T.p x k)‖
        ≤ ‖T.pm x k - pm M k x‖ + ‖conj (pz M.q k x) - pm M k x‖ + ‖conj (pz M.q k x - T.p x k)‖ := by
          rw [e]
          refine (norm_add_le _ _).trans ?_
          gcongr
          exact norm_sub_le _ _
      _ ≤ ε + Decay.Cdec μ Q K m / k ^ m + ε := by
          rw [Complex.norm_conj, norm_sub_rev (pz M.q k x) (T.p x k)]; linarith [h1.1, h1.2]
      _ = Decay.Cdec μ Q K m * (1 / k ^ m) + D * (1 / s) := by rw [hε]; ring
      _ ≤ c5C μ Q K m * (1 / k ^ m) + c5C μ Q K m * (1 / s) := by
          gcongr
      _ = c5C μ Q K m * (1 / k ^ m + 1 / a ^ (m - 1)) := by rw [hs_def]; ring
  -- ExpHyp
  · have hexp : ∀ x ∈ Icc (0:ℝ) 1, ∀ k : ℝ, 1 ≤ |k| →
        ‖pz M.q k x - ((Real.sqrt (1 + M.q x) : ℂ) + I * M.q1 x / (4 * (1 + M.q x) * k))‖ ≤
          c3r μ Q / k ^ 2 := by
      intro x hx k hk
      have h := expansion_real hZ hk hx
      simp only [nu] at h
      exact h
    have hobs : ∀ x ∈ Icc (0:ℝ) 1, ∀ k : ℝ, |k| ≤ a → ‖T.p x k - pz M.q k x‖ ≤ D / 2 / a ^ (m - 1) :=
      fun x hx k hk => ((P x hx).2 k hk).1
    have hq0 : M.q 0 = 0 := M.h0 0 (by simp)
    have hlow : ∀ x ∈ Icc (0:ℝ) 1, μ ≤ 1 + M.q x := fun x _ => hZ.lb x
    have hD2 : 0 ≤ D / 2 := by positivity
    have := ExpHyp.of_exact (M := T) (pe := fun x k => pz M.q k x) (m := m)
      (by omega) ha1 hD2 M.hd M.hc1 hq0 hlow hZ.b1 hexp hobs
    unfold c3C; rw [← hD]; exact this

end Obs

end PaperVerify.Chen
