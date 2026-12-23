import PaperVerify.BaoHY2

/-!
# Bao paper: the Hausdorff–Young hypothesis is a theorem

`HY.hy_interval` (complex interpolation via the three-lines theorem plus duality) applied to
`G = 1_S · ε g`, `S = (-k₀,-1] ∪ (1,k₀]`, gives the hypothesis `hHY` of `decomp_Lp`, `thm_Lp'` and
`thm_Lp_chen` for every `p ≥ 2`. The unconditional versions are `decomp_Lp_uc`, `thm_Lp_uc`, `thm_Lp_chen_uc`.
-/

open MeasureTheory Set Filter Topology Complex intervalIntegral
open scoped Real

namespace PaperVerify.Bao

variable {k0 : ℝ}

/-- **Hausdorff–Young for `ĝ`**: `∫_α^β |ĝ|^p ≤ 2π (∫_{1≤|k|≤k₀} |εg|^{p'})^{p-1}`, all `p ≥ 2`. -/
lemma hy_gen {e : ℝ → ℂ} (he : Continuous e) (hk0 : 1 ≤ k0) {p : ℝ} (hp : 2 ≤ p) (α β : ℝ) :
    ∫ y in α..β, ‖ghat (k0 := k0) e y‖ ^ p ≤
      2 * π * (HiR (k0 := k0) fun k => ‖e k * gk k‖ ^ (p / (p - 1))) ^ (p - 1) := by
  have hp1 : 0 < p - 1 := by linarith
  have hq0 : 0 < p / (p - 1) := div_pos (by linarith) hp1
  set f : ℝ → ℂ := fun k => e k * gk k
  have hfc : Continuous f := he.mul cont_gk
  set G := (Shi k0).indicator f
  have hmS : MeasurableSet (Shi k0) := measurableSet_Ioc.union measurableSet_Ioc
  have hS : Shi k0 ⊆ Icc (-k0) k0 := union_subset
    (fun k hk => ⟨hk.1.le, by linarith [hk.2]⟩) (fun k hk => ⟨by linarith [hk.1], hk.2⟩)
  have hdisj : Disjoint (Ioc (-k0) (-1)) (Ioc (1:ℝ) k0) :=
    Set.disjoint_left.2 fun k h1 h2 => by linarith [h1.2, h2.1]
  obtain ⟨Gb, hGb'⟩ := (isCompact_Icc (a := -k0) (b := k0)).exists_bound_of_continuousOn hfc.continuousOn
  have hGb : ∀ k, ‖G k‖ ≤ Gb := fun k => by
    by_cases h : k ∈ Shi k0
    · simp only [G, indicator_of_mem h]; exact hGb' k (hS h)
    · simp only [G, indicator_of_notMem h, norm_zero]
      exact (norm_nonneg _).trans (hGb' 0 ⟨by linarith, by linarith⟩)
  have hGs : ∀ k, k ∉ Icc (-k0) k0 → G k = 0 := fun k hk =>
    indicator_of_notMem (fun h => hk (hS h)) _
  have hGm : Measurable G := hfc.measurable.indicator hmS
  have hint : ∀ y, ghat (k0 := k0) e y = ∫ k, G k * cexp (-(I * k * y)) := fun y => by
    have h1 : ∀ k : ℝ, G k * cexp (-(I * k * y)) =
        (Shi k0).indicator (fun k => e k * gk k * cexp (-(I * k * y))) k := fun k => by
      by_cases h : k ∈ Shi k0
      · simp [G, h, f]
      · simp [G, h]
    rw [integral_congr_ae (ae_of_all _ h1), MeasureTheory.integral_indicator hmS, Shi,
      setIntegral_union hdisj measurableSet_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_of_le hk0]
    · rfl
    all_goals exact ((((he.mul cont_gk).mul (Complex.continuous_exp.comp ((continuous_const.mul
          continuous_ofReal).mul continuous_const).neg)).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self)
  have hA : ∫ k, ‖G k‖ ^ (p / (p - 1)) = HiR (k0 := k0) fun k => ‖e k * gk k‖ ^ (p / (p - 1)) := by
    have h1 : (fun k => ‖G k‖ ^ (p / (p - 1))) = (Shi k0).indicator fun k => ‖f k‖ ^ (p / (p - 1)) := by
      funext k; by_cases h : k ∈ Shi k0
      · simp [G, h]
      · simp [G, h, Real.zero_rpow hq0.ne']
    have hc : Continuous fun k => ‖f k‖ ^ (p / (p - 1)) := hfc.norm.rpow_const fun _ => Or.inr hq0.le
    rw [h1, MeasureTheory.integral_indicator hmS, Shi, setIntegral_union hdisj measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le hk0]
    · rfl
    all_goals exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have key : ∀ a b : ℝ, a ≤ b → ∫ y in a..b, ‖ghat (k0 := k0) e y‖ ^ p ≤
      2 * π * (HiR (k0 := k0) fun k => ‖e k * gk k‖ ^ (p / (p - 1))) ^ (p - 1) := fun a b hab => by
    simp_rw [hint, ← hA]
    exact HY.hy_interval hGm hGb hGs (by linarith) hp hab
  rcases le_total α β with h | h
  · exact key α β h
  · rw [intervalIntegral.integral_symm]
    have h1 : 0 ≤ ∫ y in β..α, ‖ghat (k0 := k0) e y‖ ^ p :=
      intervalIntegral.integral_nonneg h fun _ _ => by positivity
    have h2 : 0 ≤ 2 * π * (HiR (k0 := k0) fun k => ‖e k * gk k‖ ^ (p / (p - 1))) ^ (p - 1) := by
      have : 0 ≤ HiR (k0 := k0) fun k => ‖e k * gk k‖ ^ (p / (p - 1)) := by
        rw [← hA]; exact integral_nonneg fun _ => by positivity
      positivity
    linarith

section decLpU
variable {M Mt : TS k0} {b B c1 c2 c3 Cr : ℝ} (hM : ChenBd M b B c1 c2) (hMt : ChenBd Mt b B c1 c2)
  (H : DecHyp M Mt c3 Cr) (hb : 0 < b) {e : ℝ → ℂ} (he : Continuous e)
include hM hMt H hb he

/-- **Proposition 3.7** (`L^p` form) with no Hausdorff–Young hypothesis. -/
theorem decomp_Lp_uc (hk0 : 1 ≤ k0) (hc2 : 0 ≤ c2) {p δ σ0 : ℝ} (hp : 2 ≤ p)
    (hδ : ∀ k ∈ Icc (-k0) k0, ‖e k‖ ≤ δ) (ha : ∀ x ∈ Icc (0:ℝ) 1, |H.a x| ≤ 1 / 2)
    {σd : ℝ → ℝ} (hσ : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt H.σ (σd x) x) (hσd : ContinuousOn σd (uIcc 0 1))
    (hσ0 : 0 < σ0) (hlow : ∀ x ∈ Icc (0:ℝ) 1, σ0 ≤ σd x) :
    (∫ x in (0:ℝ)..1, ‖EdE M Mt e x - ell M Mt e‖ ^ p) ^ (1 / p) ≤ Cdec b c1 c2 c3 Cr σ0 * p * δ :=
  decomp_Lp hM hMt H hb he hk0 hc2 hp hδ ha hσ hσd hσ0 hlow (hy_gen he hk0 hp _ _)

end decLpU

/-- **Theorem 3.12** (first inequality), unconditional: `‖q - q̃‖_{L^p} ≤ C (p δ + k₀^{-m})`. -/
theorem thm_Lp_uc {k0 : ℝ} {M Mt : TS k0} {b B c1 c2 c3 c5 n2 Cr σ0 cd δ p : ℝ} {m : ℕ}
    (hM : ChenBd M b B c1 c2) (hMt : ChenBd Mt b B c1 c2) (hS : Symm M) (hSt : Symm Mt)
    (hC : Close M m c5) (hCt : Close Mt m c5) (hm : 4 ≤ m) (hk0 : 1 ≤ k0) (hc5 : 0 ≤ c5) (hb : 0 < b)
    (hc2 : 0 ≤ c2) (hn : ∀ x ∈ Icc (0:ℝ) 1, 1 + M.q x ≤ n2) (hnt : ∀ x ∈ Icc (0:ℝ) 1, 1 + Mt.q x ≤ n2)
    (H : DecHyp M Mt c3 Cr) (ha : ∀ x ∈ Icc (0:ℝ) 1, |H.a x| ≤ 1 / 2)
    {σd : ℝ → ℝ} (hσ : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt H.σ (σd x) x) (hσd : ContinuousOn σd (uIcc 0 1))
    (hσ0 : 0 < σ0) (hlow : ∀ x ∈ Icc (0:ℝ) 1, σ0 ≤ σd x) (hp : 2 ≤ p)
    (hδ : ∀ k ∈ Icc (-k0) k0, ‖eps M Mt k‖ ≤ δ)
    {d dt : ℂ → ℂ} {Bq bq : ℝ} (hbq : 0 < bq) (hlink : ∀ k : ℝ, M.d k = d k) (hlinkt : ∀ k : ℝ, Mt.d k = dt k)
    (hdd : DifferentiableOn ℂ d {z | 0 < z.im}) (hddt : DifferentiableOn ℂ dt {z | 0 < z.im})
    (hcd : ContinuousOn d {z | 0 ≤ z.im}) (hcdt : ContinuousOn dt {z | 0 ≤ z.im})
    (hBd : ∀ z : ℂ, 0 ≤ z.im → ‖d z‖ ≤ Bq) (hBdt : ∀ z : ℂ, 0 ≤ z.im → ‖dt z‖ ≤ Bq)
    (hbd : ∀ z : ℂ, 0 ≤ z.im → bq ≤ (d z).re) (hbdt : ∀ z : ℂ, 0 ≤ z.im → bq ≤ (dt z).re)
    (hre : ∀ k : ℝ, b ≤ (d k).re) (hret : ∀ k : ℝ, b ≤ (dt k).re) (hcd0 : 0 ≤ cd)
    (hdec : ∀ k : ℝ, k0 < |k| → ‖d k - 1‖ ≤ cd / |k| ^ m)
    (hdect : ∀ k : ℝ, k0 < |k| → ‖dt k - 1‖ ≤ cd / |k| ^ m) :
    (∫ x in (0:ℝ)..1, |M.q x - Mt.q x| ^ p) ^ (1 / p) ≤
      CLp b c1 c2 c3 c5 n2 Cr σ0 cd * (p * δ + 1 / k0 ^ m) :=
  thm_Lp' hM hMt hS hSt hC hCt hm hk0 hc5 hb hc2 hn hnt H ha hσ hσd hσ0 hlow hp
    (hy_gen (cont_eps M Mt) hk0 hp _ _) hδ hbq hlink hlinkt hdd hddt hcd hcdt hBd hBdt hbd hbdt hre hret
    hcd0 hdec hdect

/-- **Theorem 3.12 from Chen's results only**, with Hausdorff–Young proved (`hy_gen`). -/
theorem thm_Lp_chen_uc {M Mt : TS k0} {q q1 qt qt1 : ℝ → ℝ} {b B c1 c2 c3 c5 n2 cd δ p Kq n1 dq0 dq1 D0 D1 : ℝ}
    {m : ℕ} (hM : ChenBd M b B c1 c2) (hMt : ChenBd Mt b B c1 c2) (hS : Symm M) (hSt : Symm Mt)
    (hC : Close M m c5) (hCt : Close Mt m c5) (hm : 4 ≤ m) (hk0 : 1 ≤ k0) (hc5 : 0 ≤ c5) (hb : 0 < b)
    (hc2 : 0 ≤ c2) (hn : ∀ x ∈ Icc (0:ℝ) 1, 1 + M.q x ≤ n2) (hnt : ∀ x ∈ Icc (0:ℝ) 1, 1 + Mt.q x ≤ n2)
    (E : ExpHyp M q q1 c3 Kq n1) (Et : ExpHyp Mt qt qt1 c3 Kq n1) (hn1 : 0 < n1) (hc3 : 0 ≤ c3)
    (hKq : 0 ≤ Kq) (hn2 : ∀ x ∈ Icc (0:ℝ) 1, 1 + q x ≤ n2) (hnt2 : ∀ x ∈ Icc (0:ℝ) 1, 1 + qt x ≤ n2)
    (hΔ : ∀ x ∈ Icc (0:ℝ) 1, |M.q x - q x| ≤ dq0) (hΔt : ∀ x ∈ Icc (0:ℝ) 1, |Mt.q x - qt x| ≤ dq0)
    (hΔ1 : ∀ x ∈ Icc (0:ℝ) 1, |qdF M x - q1 x| ≤ dq1) (hΔt1 : ∀ x ∈ Icc (0:ℝ) 1, |qdF Mt x - qt1 x| ≤ dq1)
    (hD0 : k0 ^ 2 * dq0 ≤ D0) (hD1 : k0 * dq1 ≤ D1) (hp : 2 ≤ p)
    (hδ : ∀ k ∈ Icc (-k0) k0, ‖eps M Mt k‖ ≤ δ)
    {d dt : ℂ → ℂ} {Bq bq : ℝ} (hbq : 0 < bq) (hlink : ∀ k : ℝ, M.d k = d k) (hlinkt : ∀ k : ℝ, Mt.d k = dt k)
    (hdd : DifferentiableOn ℂ d {z | 0 < z.im}) (hddt : DifferentiableOn ℂ dt {z | 0 < z.im})
    (hcd : ContinuousOn d {z | 0 ≤ z.im}) (hcdt : ContinuousOn dt {z | 0 ≤ z.im})
    (hBd : ∀ z : ℂ, 0 ≤ z.im → ‖d z‖ ≤ Bq) (hBdt : ∀ z : ℂ, 0 ≤ z.im → ‖dt z‖ ≤ Bq)
    (hbd : ∀ z : ℂ, 0 ≤ z.im → bq ≤ (d z).re) (hbdt : ∀ z : ℂ, 0 ≤ z.im → bq ≤ (dt z).re)
    (hre : ∀ k : ℝ, b ≤ (d k).re) (hret : ∀ k : ℝ, b ≤ (dt k).re) (hcd0 : 0 ≤ cd)
    (hdec : ∀ k : ℝ, k0 < |k| → ‖d k - 1‖ ≤ cd / |k| ^ m)
    (hdect : ∀ k : ℝ, k0 < |k| → ‖dt k - 1‖ ≤ cd / |k| ^ m) :
    (∫ x in (0:ℝ)..1, |M.q x - Mt.q x| ^ p) ^ (1 / p) ≤
      CLp b c1 c2 (C3c B c3 Kq n1 n2 D0 D1) c5 n2 (Crc b c3 Kq n1 n2) (2 * Real.sqrt n1) cd *
        (p * δ + 1 / k0 ^ m) :=
  thm_Lp_chen hM hMt hS hSt hC hCt hm hk0 hc5 hb hc2 hn hnt E Et hn1 hc3 hKq hn2 hnt2 hΔ hΔt hΔ1 hΔt1
    hD0 hD1 hp (hy_gen (cont_eps M Mt) hk0 hp _ _) hδ hbq hlink hlinkt hdd hddt hcd hcdt hBd hBdt
    hbd hbdt hre hret hcd0 hdec hdect

end PaperVerify.Bao
