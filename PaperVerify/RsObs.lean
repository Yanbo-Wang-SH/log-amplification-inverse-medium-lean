import PaperVerify.TsExist3

/-!
# The error equations and the kernel identity for a Riccati pair without the trace formula

A copy of the parts of `ChenObs2.lean` and `ChenObs4.lean` that use only the Riccati
equations (not the trace formula), stated for the structure `RS` (a truncated system
without the trace condition).
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory
open PaperVerify.RLM PaperVerify.Bao
open scoped ComplexConjugate Real

namespace PaperVerify.Chen

/-- a Riccati pair `(p₊, p₋)` driven by `q`, with data `d` (no trace condition) -/
structure RS (k0 : ℝ) where
  p : ℝ → ℝ → ℂ
  pm : ℝ → ℝ → ℂ
  q : ℝ → ℝ
  d : ℝ → ℂ
  cp : Continuous (Function.uncurry p)
  cpm : Continuous (Function.uncurry pm)
  cq : Continuous q
  ric : ∀ k x, x ∈ Ioo (0:ℝ) 1 →
    HasDerivAt (fun x => p x k) (I * k * (1 + q x) - I * k * p x k ^ 2) x
  ricm : ∀ k x, x ∈ Ioo (0:ℝ) 1 →
    HasDerivAt (fun x => pm x k) (-(I * k * (1 + q x)) + I * k * pm x k ^ 2) x
  init : ∀ k, p 0 k = d k
  initm : ∀ k, pm 0 k = 1

namespace RObs

section s2

variable {a : ℝ} (T : RS a) (M : Med)

/-- `e₊ = T.p - p₊` -/
noncomputable def ep (x k : ℝ) : ℂ := T.p x k - pz M.q k x
/-- `e₋ = T.pm - p₋` -/
noncomputable def em (x k : ℝ) : ℂ := T.pm x k - pm M k x
/-- `h = q_a - q` -/
noncomputable def hh (x : ℝ) : ℝ := T.q x - M.q x
variable {μ Q : ℝ} (hZ : M.InZ μ Q)

include hZ

/-- the error equation for `e₊` (Duhamel form `e' = A e + g`) -/
lemma hasDerivAt_ep (k : ℝ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => ep T M x k) (-(2 * I * k * pz M.q k x) * ep T M x k +
      (I * k * hh T M x - I * k * ep T M x k ^ 2)) x := by
  have hψ := psi_ne_zero M.qc (UHP.hN hZ) (UHP.hqN hZ) (UHP.hpos hZ) (k := (k : ℂ)) (by simp)
    (Ioo_subset_Icc_self hx)
  have h := (T.ric k x hx).sub (hasDerivAt_pz M.qc (UHP.hN hZ) (UHP.hqN hZ) (k : ℂ) hx.2 hψ)
  refine h.congr_deriv ?_
  simp only [ep, hh]; push_cast; ring

/-- the error equation for `e₋` -/
lemma hasDerivAt_em (k : ℝ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => em T M x k) (2 * I * k * pm M k x * em T M x k +
      (-(I * k * hh T M x) + I * k * em T M x k ^ 2)) x := by
  have h := (T.ricm k x hx).sub (hasDerivAt_pm hZ (k := (k : ℂ)) (by simp) hx)
  refine h.congr_deriv ?_
  simp only [em, hh]; push_cast; ring

omit hZ in
lemma em_zero (k : ℝ) : em T M 0 k = 0 := by simp [em, T.initm]

omit hZ in
lemma ep_zero {k : ℝ} (hd : T.d k = pz M.q k 0) : ep T M 0 k = 0 := by simp [ep, T.init, hd]

lemma cont_ep (k : ℝ) : ContinuousOn (fun x => ep T M x k) (Icc 0 1) :=
  ((T.cp.comp (continuous_id.prodMk continuous_const)).continuousOn).sub
    ((pzE_cont_τ hZ k).continuousOn.congr fun x hx => (pzE_eq k hx).symm)

lemma cont_em (k : ℝ) : ContinuousOn (fun x => em T M x k) (Icc 0 1) :=
  ((T.cpm.comp (continuous_id.prodMk continuous_const)).continuousOn).sub
    (((pzE_refl_cont_τ hZ k).continuousOn).congr fun x hx => by
      simp only [pm]; exact (pzE_eq k (mem_refl hx)).symm)


end s2

section s4

variable {a : ℝ} (T : RS a) {M : Med} {μ Q : ℝ} (hZ : M.InZ μ Q)
include hZ

/-- the phase of `e₊` -/
noncomputable def Φp (M : Med) (k t x : ℝ) : ℂ := cexp (-(2 * I * k) * ∫ τ in t..x, pz M.q k τ)
/-- the phase of `e₋` -/
noncomputable def Φm (M : Med) (k t x : ℝ) : ℂ := cexp (2 * I * k * ∫ τ in t..x, pm M k τ)

lemma cont_pzk (k : ℝ) : ContinuousOn (fun x => pz M.q k x) (Icc 0 1) :=
  (pzE_cont_τ hZ k).continuousOn.congr fun x hx => (pzE_eq k hx).symm

lemma cont_pmk (k : ℝ) : ContinuousOn (fun x => pm M k x) (Icc 0 1) :=
  (pzE_refl_cont_τ hZ k).continuousOn.congr fun x hx => by simp only [pm]; exact (pzE_eq k (mem_refl hx)).symm

lemma cont_hh : Continuous (hh T M) := T.cq.sub M.qc

/-- **Duhamel for `e₊`** -/
theorem ep_rep {k : ℝ} (hd : T.d k = pz M.q k 0) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ep T M x k = ∫ t in (0:ℝ)..x, Φp M k t x * (I * k * hh T M t - I * k * ep T M t k ^ 2) := by
  have hA : ContinuousOn (fun x => -(2 * I * k * pz M.q k x)) (Icc 0 1) :=
    (continuousOn_const.mul (cont_pzk hZ k)).neg
  have hg : ContinuousOn (fun t => I * k * hh T M t - I * k * ep T M t k ^ 2) (Icc 0 1) :=
    (continuousOn_const.mul (continuous_ofReal.comp (cont_hh T hZ)).continuousOn).sub
      (continuousOn_const.mul ((cont_ep T M hZ k).pow 2))
  have h := duhamel (cont_ep T M hZ k) hA hg (fun x hx => hasDerivAt_ep T M hZ k hx) (ep_zero T M hd) x hx
  rw [h]
  refine integral_congr fun t ht => ?_
  rw [uIcc_of_le hx.1] at ht
  have htI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1, ht.2.trans hx.2⟩
  simp only [Φp]
  rw [Phi_ratio htI hx hA, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  ring_nf

/-- **Duhamel for `e₋`** -/
theorem em_rep (k : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    em T M x k = ∫ t in (0:ℝ)..x, Φm M k t x * (-(I * k * hh T M t) + I * k * em T M t k ^ 2) := by
  have hA : ContinuousOn (fun x => 2 * I * k * pm M k x) (Icc 0 1) :=
    continuousOn_const.mul (cont_pmk hZ k)
  have hg : ContinuousOn (fun t => -(I * k * hh T M t) + I * k * em T M t k ^ 2) (Icc 0 1) :=
    (continuousOn_const.mul (continuous_ofReal.comp (cont_hh T hZ)).continuousOn).neg.add
      (continuousOn_const.mul ((cont_em T M hZ k).pow 2))
  have h := duhamel (cont_em T M hZ k) hA hg (fun x hx => hasDerivAt_em T M hZ k hx) (em_zero T M k) x hx
  rw [h]
  refine integral_congr fun t ht => ?_
  rw [uIcc_of_le hx.1] at ht
  have htI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1, ht.2.trans hx.2⟩
  simp only [Φm]
  rw [Phi_ratio htI hx hA, intervalIntegral.integral_const_mul]

omit hZ in
/-- continuous versions on `ℝ²` (arguments `(k, t)`) -/
noncomputable def epE (k t : ℝ) : ℂ := T.p t k - pzE M.q k t
omit hZ in
noncomputable def emE (k t : ℝ) : ℂ := T.pm t k - pzE (Med.refl M).q k (1 - t)
omit hZ in
noncomputable def ΦpE (M : Med) (x k t : ℝ) : ℂ := cexp (-(2 * I * k) * ∫ τ in t..x, pzE M.q k τ)
omit hZ in
noncomputable def ΦmE (M : Med) (x k t : ℝ) : ℂ := cexp (2 * I * k * ∫ τ in t..x, pzE (Med.refl M).q k (1 - τ))

lemma epE_eq {k t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : epE T (M := M) k t = ep T M t k := by
  simp only [epE, ep, pzE_eq k ht]

lemma emE_eq {k t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : emE T (M := M) k t = em T M t k := by
  simp only [emE, em, pm, pzE_eq k (mem_refl ht)]

lemma ΦpE_eq {x k t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) : ΦpE M x k t = Φp M k t x := by
  simp only [ΦpE, Φp, int_pz_eq hZ ht hx]

lemma ΦmE_eq {x k t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) : ΦmE M x k t = Φm M k t x := by
  simp only [ΦmE, Φm, int_pm_eq hZ ht hx]

lemma cont_epE : Continuous fun p : ℝ × ℝ => epE T (M := M) p.1 p.2 :=
  (T.cp.comp (continuous_snd.prodMk continuous_fst)).sub (continuous_pzE hZ)

lemma cont_emE : Continuous fun p : ℝ × ℝ => emE T (M := M) p.1 p.2 :=
  (T.cpm.comp (continuous_snd.prodMk continuous_fst)).sub
    ((continuous_pzE hZ.refl).comp (continuous_fst.prodMk (continuous_const.sub continuous_snd)))

omit hZ in
lemma cont_int2 {f : ℝ → ℝ → ℂ} (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2) (x : ℝ) :
    Continuous fun p : ℝ × ℝ => ∫ τ in p.2..x, f p.1 τ := by
  have h1 : Continuous fun p : ℝ × ℝ => ∫ τ in (0:ℝ)..x, f p.1 τ :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 x).comp continuous_fst
  have h2 : Continuous fun p : ℝ × ℝ => ∫ τ in (0:ℝ)..p.2, f p.1 τ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℝ × ℝ) τ => f p.1 τ)
      (hf.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) continuous_snd
  refine (h1.sub h2).congr fun p => ?_
  simp only [Pi.sub_apply]
  rw [intervalIntegral.integral_interval_sub_left]
  · exact (hf.comp (Continuous.prodMk_right p.1)).intervalIntegrable _ _
  · exact (hf.comp (Continuous.prodMk_right p.1)).intervalIntegrable _ _

lemma cont_ΦpE (x : ℝ) : Continuous fun p : ℝ × ℝ => ΦpE M x p.1 p.2 := by
  have h := cont_int2 (f := fun k τ => pzE M.q k τ) (continuous_pzE hZ) x
  exact ((continuous_const.mul (continuous_ofReal.comp continuous_fst)).neg.mul h).cexp

lemma cont_ΦmE (x : ℝ) : Continuous fun p : ℝ × ℝ => ΦmE M x p.1 p.2 := by
  have h := cont_int2 (f := fun k τ => pzE (Med.refl M).q k (1 - τ))
    ((continuous_pzE hZ.refl).comp (continuous_fst.prodMk (continuous_const.sub continuous_snd))) x
  exact ((continuous_const.mul (continuous_ofReal.comp continuous_fst)).mul h).cexp

/-- the osc bounds for the phases -/
lemma norm_ΦpE {x k t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    ‖ΦpE M x k t‖ ≤ Med.Ebar μ Q ^ 2 / μ := by
  rw [ΦpE_eq hZ ht hx, Φp]
  have := osc_bound_real hZ k hx ht
  rwa [intervalIntegral.integral_symm, show 2 * I * (k : ℂ) * -(∫ τ in t..x, pz M.q k τ) =
    -(2 * I * k) * ∫ τ in t..x, pz M.q k τ by ring] at this

lemma norm_ΦmE {x k t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    ‖ΦmE M x k t‖ ≤ Med.Ebar μ Q ^ 2 / μ := by
  rw [ΦmE_eq hZ ht hx, Φm]; exact pm_osc_bound_real hZ k ht hx

/-- Duhamel in the continuous versions -/
lemma epE_rep {k : ℝ} (hd : T.d k = pz M.q k 0) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    epE T (M := M) k x = ∫ t in (0:ℝ)..x, ΦpE M x k t * (I * k * hh T M t - I * k * epE T (M := M) k t ^ 2) := by
  rw [epE_eq T hZ hx, ep_rep T hZ hd hx]
  refine integral_congr fun t ht => ?_
  rw [uIcc_of_le hx.1] at ht
  have htI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1, ht.2.trans hx.2⟩
  rw [ΦpE_eq hZ htI hx, epE_eq T hZ htI]

lemma emE_rep (k : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    emE T (M := M) k x = ∫ t in (0:ℝ)..x, ΦmE M x k t * (-(I * k * hh T M t) + I * k * emE T (M := M) k t ^ 2) := by
  rw [emE_eq T hZ hx, em_rep T hZ k hx]
  refine integral_congr fun t ht => ?_
  rw [uIcc_of_le hx.1] at ht
  have htI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1, ht.2.trans hx.2⟩
  rw [ΦmE_eq hZ htI hx, emE_eq T hZ htI]

omit hZ in
lemma integrableOn_box {F : ℝ → ℝ → ℂ} (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2) (a b c d : ℝ) :
    IntegrableOn (Function.uncurry F) (Set.uIoc a b ×ˢ Set.uIoc c d) := by
  have h : IntegrableOn (Function.uncurry F) (uIcc a b ×ˢ uIcc c d) :=
    hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
  exact h.mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

variable {K : ℝ} {m : ℕ} (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
include hq hK

/-- **the kernel identity and bound** for `∫(e₊ - e₋)dk` -/
theorem sum_bound (hm : 4 ≤ m) (ha : 1 ≤ a) (hd : ∀ k, |k| ≤ a → T.d k = pz M.q k 0) {X η : ℝ}
    (hX : X ≤ 1) (hη : 0 ≤ η)
    (H : ∀ t ∈ Icc 0 X, ∀ k ∈ Icc (-a) a, ‖epE T (M := M) k t‖ ≤ η ∧ ‖emE T (M := M) k t‖ ≤ η)
    {x : ℝ} (hx : x ∈ Icc 0 X) :
    ‖∫ k in (-a)..a, (epE T (M := M) k x - emE T (M := M) k x)‖ ≤
      c7 μ Q K m * (∫ t in (0:ℝ)..x, |hh T M t|) + 4 * a ^ 2 * (Med.Ebar μ Q ^ 2 / μ) * η ^ 2 := by
  have hx1 : x ∈ Icc (0:ℝ) 1 := ⟨hx.1, hx.2.trans hX⟩
  set c1 := Med.Ebar μ Q ^ 2 / μ
  have hc1 : 0 ≤ c1 := by have := hZ.hμ; unfold c1; positivity
  have hhc := cont_hh T hZ
  have hΦp := cont_ΦpE hZ (M := M) x
  have hΦm := cont_ΦmE hZ (M := M) x
  have hep := cont_epE T hZ
  have hem := cont_emE T hZ
  set F : ℝ → ℝ → ℂ := fun k t => I * k * hh T M t * (ΦpE M x k t + ΦmE M x k t)
  set N : ℝ → ℝ → ℂ := fun k t => I * k * (ΦpE M x k t * epE T (M := M) k t ^ 2 +
    ΦmE M x k t * emE T (M := M) k t ^ 2)
  have hFc : Continuous fun p : ℝ × ℝ => F p.1 p.2 :=
    ((continuous_const.mul (continuous_ofReal.comp continuous_fst)).mul
      (continuous_ofReal.comp (hhc.comp continuous_snd))).mul (hΦp.add hΦm)
  have hNc : Continuous fun p : ℝ × ℝ => N p.1 p.2 :=
    (continuous_const.mul (continuous_ofReal.comp continuous_fst)).mul
      ((hΦp.mul (hep.pow 2)).add (hΦm.mul (hem.pow 2)))
  -- pointwise identity in `k`
  have hpt : ∀ k ∈ uIcc (-a) a, epE T (M := M) k x - emE T (M := M) k x =
      (∫ t in (0:ℝ)..x, F k t) - ∫ t in (0:ℝ)..x, N k t := by
    intro k hk
    have hk' : |k| ≤ a := by rw [uIcc_of_le (by linarith)] at hk; exact abs_le.2 hk
    rw [epE_rep T hZ (hd k hk') hx1, emE_rep T hZ k hx1, ← intervalIntegral.integral_sub,
      ← intervalIntegral.integral_sub]
    · congr 1; funext t; simp only [F, N]; ring
    · exact (hFc.comp (Continuous.prodMk_right k)).intervalIntegrable _ _
    · exact (hNc.comp (Continuous.prodMk_right k)).intervalIntegrable _ _
    · exact ((hΦp.comp (Continuous.prodMk_right k)).mul ((continuous_const.mul
        (continuous_ofReal.comp hhc)).sub (continuous_const.mul
          ((hep.comp (Continuous.prodMk_right k)).pow 2)))).intervalIntegrable _ _
    · exact ((hΦm.comp (Continuous.prodMk_right k)).mul ((continuous_const.mul
        (continuous_ofReal.comp hhc)).neg.add (continuous_const.mul
          ((hem.comp (Continuous.prodMk_right k)).pow 2)))).intervalIntegrable _ _
  have hLc : Continuous fun k => ∫ t in (0:ℝ)..x, F k t :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFc 0 x
  have hNk : Continuous fun k => ∫ t in (0:ℝ)..x, N k t :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hNc 0 x
  rw [integral_congr hpt, intervalIntegral.integral_sub (hLc.intervalIntegrable _ _) (hNk.intervalIntegrable _ _)]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · -- Fubini and the kernel bound
    rw [intervalIntegral_intervalIntegral_swap (integrableOn_box hFc _ _ _ _)]
    have hG : ∀ t ∈ Ioc 0 x, ‖∫ k in (-a)..a, F k t‖ ≤ |hh T M t| * c7 μ Q K m := by
      intro t ht
      have htI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.trans hx1.2⟩
      have e : ∫ k in (-a)..a, F k t = (hh T M t : ℂ) * ∫ k in (-a)..a, I * k *
          (cexp (-(2 * I * k * ∫ τ in t..x, pz M.q k τ)) + cexp (2 * I * k * ∫ τ in t..x, pm M k τ)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine integral_congr fun k _ => ?_
        simp only [F, ΦpE, ΦmE, ← int_pz_eq hZ htI hx1, ← int_pm_eq hZ htI hx1]; ring_nf
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (kernel_bound hZ hq hK hm ha htI hx1) (abs_nonneg _)
    refine (intervalIntegral.norm_integral_le_of_norm_le hx.1 (Filter.Eventually.of_forall hG)
      (((continuous_abs.comp hhc).mul continuous_const).intervalIntegrable 0 x)).trans (le_of_eq ?_)
    rw [intervalIntegral.integral_mul_const]; ring
  · -- the quadratic terms
    have hNb : ∀ k ∈ Set.uIoc (-a) a, ‖∫ t in (0:ℝ)..x, N k t‖ ≤ a * (2 * c1 * η ^ 2) := by
      intro k hk
      have hk' : |k| ≤ a := by
        rw [uIoc_of_le (by linarith)] at hk; exact abs_le.2 ⟨hk.1.le, hk.2⟩
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := a * (2 * c1 * η ^ 2)) fun t ht => ?_).trans ?_
      · rw [uIoc_of_le hx.1] at ht
        have htX : t ∈ Icc 0 X := ⟨ht.1.le, ht.2.trans hx.2⟩
        have htI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.trans hx1.2⟩
        have hkI : k ∈ Icc (-a) a := abs_le.1 hk'
        obtain ⟨h1, h2⟩ := H t htX k hkI
        simp only [N]
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        have hp := norm_ΦpE hZ (k := k) htI hx1
        have hm' := norm_ΦmE hZ (k := k) htI hx1
        have : ‖ΦpE M x k t * epE T (M := M) k t ^ 2 + ΦmE M x k t * emE T (M := M) k t ^ 2‖ ≤ 2 * c1 * η ^ 2 := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_pow, norm_pow]
          have := pow_le_pow_left₀ (norm_nonneg _) h1 2
          have := pow_le_pow_left₀ (norm_nonneg _) h2 2
          nlinarith [norm_nonneg (ΦpE M x k t), norm_nonneg (ΦmE M x k t), sq_nonneg η]
        exact mul_le_mul hk' this (norm_nonneg _) (by linarith)
      · rw [sub_zero, abs_of_nonneg hx.1]
        have ha0 : 0 ≤ a := by linarith
        have : 0 ≤ a * (2 * c1 * η ^ 2) := by positivity
        nlinarith [hx1.2]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hNb).trans (le_of_eq ?_)
    rw [show a - -a = 2 * a by ring, abs_of_pos (by linarith : (0:ℝ) < 2 * a)]; ring


end s4

end RObs

end PaperVerify.Chen
