import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Bao paper 1 (observable part, Wang–Liao), §3.1: the representation formula

Abstract setting: for a fixed truncation frequency `k₀`, a *truncated system* (Definition 2.3)
consists of the truncated impedances `p = p_{k₀,+}`, `pm = p_{k₀,-}`, the observable part
`q = q_{k₀}` and the data `d`, satisfying the Riccati equations in `x ∈ (0,1)`, the initial
conditions at `x = 0`, and the (integrated) truncated trace formula.

* `u_plus`, `u_minus`: solution formulas for the differences `u_± = p_± - p̃_±`;
* `rep`: Lemma 3.4 (representation formula)
  `log((1+q)/(1+q̃))(x) = (2/π) E(x) + (2i/π) ∫₀ˣ ∫₀ˢ q̂(t) K(s,t) dt ds`. -/

open Complex Real MeasureTheory Set Filter Topology intervalIntegral

namespace PaperVerify.Bao

/-- a truncated system (Definition 2.3) for one medium, frequency band `(-k₀,k₀)` -/
structure TS (k0 : ℝ) where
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
  pos : ∀ x ∈ Icc (0:ℝ) 1, 0 < 1 + q x
  trace : ∀ x ∈ Icc (0:ℝ) 1, ((Real.log (1 + q x) : ℝ) : ℂ) =
    2 / π * ∫ s in (0:ℝ)..x, ∫ k in -k0..k0, (p s k - pm s k)

variable {k0 : ℝ} (M Mt : TS k0)

/-- `A₊(t,s;k) = ik ∫_t^s (p₊ + p̃₊)` -/
noncomputable def Ap (t s k : ℝ) : ℂ := I * k * ∫ τ in t..s, (M.p τ k + Mt.p τ k)
/-- `A₋(t,s;k) = ik ∫_t^s (p₋ + p̃₋)` -/
noncomputable def Am (t s k : ℝ) : ℂ := I * k * ∫ τ in t..s, (M.pm τ k + Mt.pm τ k)
/-- `q̂ = q_{k₀} - q̃_{k₀}` -/
def qh (x : ℝ) : ℝ := M.q x - Mt.q x
/-- `ε = d - d̃` -/
def eps (k : ℝ) : ℂ := M.d k - Mt.d k

lemma cont_P : Continuous (Function.uncurry fun τ k => M.p τ k + Mt.p τ k) :=
  M.cp.add Mt.cp

lemma cont_Pm : Continuous (Function.uncurry fun τ k => M.pm τ k + Mt.pm τ k) :=
  M.cpm.add Mt.cpm

/-- `A₊` is jointly continuous in `(t,s,k)` -/
lemma cont_Ap : Continuous fun z : ℝ × ℝ × ℝ => Ap M Mt z.1 z.2.1 z.2.2 := by
  unfold Ap
  have h1 : Continuous fun z : ℝ × ℝ × ℝ => ∫ τ in z.1..z.2.1, (M.p τ z.2.2 + Mt.p τ z.2.2) := by
    have hf : Continuous (Function.uncurry fun (z : ℝ × ℝ × ℝ) (τ : ℝ) => M.p τ z.2.2 + Mt.p τ z.2.2) :=
      (cont_P M Mt).comp (continuous_snd.prodMk (continuous_snd.comp (continuous_snd.comp continuous_fst)))
    have ha := continuous_parametric_intervalIntegral_of_continuous (μ := volume) (a₀ := 0) hf continuous_fst
    have hb := continuous_parametric_intervalIntegral_of_continuous (μ := volume) (a₀ := 0) hf
      (continuous_fst.comp continuous_snd)
    refine (hb.sub ha).congr fun z => ?_
    exact intervalIntegral.integral_interval_sub_left
      (((cont_P M Mt).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
      (((cont_P M Mt).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
  exact (continuous_const.mul (continuous_ofReal.comp (continuous_snd.comp continuous_snd))).mul h1

lemma cont_Am : Continuous fun z : ℝ × ℝ × ℝ => Am M Mt z.1 z.2.1 z.2.2 := by
  unfold Am
  have h1 : Continuous fun z : ℝ × ℝ × ℝ => ∫ τ in z.1..z.2.1, (M.pm τ z.2.2 + Mt.pm τ z.2.2) := by
    have hf : Continuous (Function.uncurry fun (z : ℝ × ℝ × ℝ) (τ : ℝ) => M.pm τ z.2.2 + Mt.pm τ z.2.2) :=
      (cont_Pm M Mt).comp (continuous_snd.prodMk (continuous_snd.comp (continuous_snd.comp continuous_fst)))
    have ha := continuous_parametric_intervalIntegral_of_continuous (μ := volume) (a₀ := 0) hf continuous_fst
    have hb := continuous_parametric_intervalIntegral_of_continuous (μ := volume) (a₀ := 0) hf
      (continuous_fst.comp continuous_snd)
    refine (hb.sub ha).congr fun z => ?_
    exact intervalIntegral.integral_interval_sub_left
      (((cont_Pm M Mt).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
      (((cont_Pm M Mt).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
  exact (continuous_const.mul (continuous_ofReal.comp (continuous_snd.comp continuous_snd))).mul h1

lemma cont_Ap_comp {X : Type*} [TopologicalSpace X] {f g h : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) : Continuous fun x => Ap M Mt (f x) (g x) (h x) :=
  ((cont_Ap M Mt).comp ((hf.prodMk (hg.prodMk hh)) : Continuous fun x => (f x, g x, h x))).congr
    fun _ => rfl

lemma cont_Am_comp {X : Type*} [TopologicalSpace X] {f g h : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) : Continuous fun x => Am M Mt (f x) (g x) (h x) :=
  ((cont_Am M Mt).comp ((hf.prodMk (hg.prodMk hh)) : Continuous fun x => (f x, g x, h x))).congr
    fun _ => rfl

lemma contP_k (k : ℝ) : Continuous fun τ => M.p τ k + Mt.p τ k :=
  (cont_P M Mt).comp (continuous_id.prodMk continuous_const)

lemma contPm_k (k : ℝ) : Continuous fun τ => M.pm τ k + Mt.pm τ k :=
  (cont_Pm M Mt).comp (continuous_id.prodMk continuous_const)

lemma hasDerivAt_Ap0 (k s : ℝ) :
    HasDerivAt (fun s => Ap M Mt 0 s k) (I * k * (M.p s k + Mt.p s k)) s := by
  unfold Ap
  exact HasDerivAt.const_mul _ ((contP_k M Mt k).integral_hasStrictDerivAt 0 s).hasDerivAt

lemma hasDerivAt_Am0 (k s : ℝ) :
    HasDerivAt (fun s => Am M Mt 0 s k) (I * k * (M.pm s k + Mt.pm s k)) s := by
  unfold Am
  exact HasDerivAt.const_mul _ ((contPm_k M Mt k).integral_hasStrictDerivAt 0 s).hasDerivAt

lemma Ap_split (k t s : ℝ) : Ap M Mt 0 s k = Ap M Mt 0 t k + Ap M Mt t s k := by
  unfold Ap
  rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals
    ((contP_k M Mt k).intervalIntegrable _ _) ((contP_k M Mt k).intervalIntegrable _ _)]

lemma Am_split (k t s : ℝ) : Am M Mt 0 s k = Am M Mt 0 t k + Am M Mt t s k := by
  unfold Am
  rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals
    ((contPm_k M Mt k).intervalIntegrable _ _) ((contPm_k M Mt k).intervalIntegrable _ _)]

lemma Ap_zero (k : ℝ) : Ap M Mt 0 0 k = 0 := by simp [Ap]
lemma Am_zero (k : ℝ) : Am M Mt 0 0 k = 0 := by simp [Am]

lemma cont_qh : Continuous (qh M Mt) := M.cq.sub Mt.cq

/-- **solution formula for `u₊ = p₊ - p̃₊`** -/
theorem u_plus (k : ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    M.p s k - Mt.p s k = eps M Mt k * cexp (-Ap M Mt 0 s k) +
      I * k * ∫ t in (0:ℝ)..s, (qh M Mt t : ℂ) * cexp (-Ap M Mt t s k) := by
  set A : ℝ → ℂ := fun s => Ap M Mt 0 s k with hA
  have hAc : Continuous A := continuous_iff_continuousAt.2 fun s => (hasDerivAt_Ap0 M Mt k s).continuousAt
  have hgc : Continuous fun t => (qh M Mt t : ℂ) * cexp (A t) :=
    (continuous_ofReal.comp (cont_qh M Mt)).mul (Complex.continuous_exp.comp hAc)
  set F : ℝ → ℂ := fun s => (M.p s k - Mt.p s k) * cexp (A s) -
    I * k * ∫ t in (0:ℝ)..s, (qh M Mt t : ℂ) * cexp (A t)
  have hpk : ∀ (N : TS k0), Continuous fun s => N.p s k := fun N =>
    N.cp.comp (continuous_id.prodMk continuous_const)
  have hFc : Continuous F :=
    (((hpk M).sub (hpk Mt)).mul (Complex.continuous_exp.comp hAc)).sub
      (continuous_const.mul (continuous_primitive (fun a b => hgc.intervalIntegrable a b) 0))
  have hF' : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt F 0 x := by
    intro x hx
    have h1 := HasDerivAt.mul (HasDerivAt.sub (M.ric k x hx) (Mt.ric k x hx))
      (HasDerivAt.cexp (hasDerivAt_Ap0 M Mt k x))
    have h2 := HasDerivAt.const_mul (I * (k : ℂ)) (hgc.integral_hasStrictDerivAt 0 x).hasDerivAt
    refine (HasDerivAt.sub h1 h2).congr_deriv ?_
    simp only [qh, A, Pi.sub_apply, Pi.neg_apply]; push_cast; ring
  have hF0 : F s = F 0 := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hFc.continuousOn
      (fun x hx => hF' x ⟨hx.1, lt_of_lt_of_le hx.2 hs.2⟩) intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at this
    exact (sub_eq_zero.1 this.symm)
  have hFv : F 0 = eps M Mt k := by
    simp only [F, A, Ap_zero, Complex.exp_zero, mul_one, intervalIntegral.integral_same, mul_zero,
      sub_zero, eps, M.init, Mt.init]
  rw [hFv] at hF0
  simp only [F] at hF0
  -- multiply by `e^{-A(s)}`
  have hE : ∀ t, cexp (A t) * cexp (-A s) = cexp (-Ap M Mt t s k) := fun t => by
    rw [← Complex.exp_add]; congr 1; simp only [A]; rw [Ap_split M Mt k t s]; ring
  have h1 : (M.p s k - Mt.p s k) * cexp (A s) =
      eps M Mt k + I * k * ∫ t in (0:ℝ)..s, (qh M Mt t : ℂ) * cexp (A t) := by
    linear_combination hF0
  have key : M.p s k - Mt.p s k = (eps M Mt k + I * k * ∫ t in (0:ℝ)..s, (qh M Mt t : ℂ) * cexp (A t)) *
      cexp (-A s) := by
    rw [← h1, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hint : (∫ t in (0:ℝ)..s, (qh M Mt t : ℂ) * cexp (A t)) * cexp (-A s) =
      ∫ t in (0:ℝ)..s, (qh M Mt t : ℂ) * cexp (-Ap M Mt t s k) := by
    rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr fun t _ => by
      show (qh M Mt t : ℂ) * cexp (A t) * cexp (-A s) = _
      rw [mul_assoc, hE]
  rw [key]
  calc (eps M Mt k + I * k * ∫ t in (0:ℝ)..s, (qh M Mt t : ℂ) * cexp (A t)) * cexp (-A s)
      = eps M Mt k * cexp (-A s) +
        I * k * ((∫ t in (0:ℝ)..s, (qh M Mt t : ℂ) * cexp (A t)) * cexp (-A s)) := by ring
    _ = _ := by rw [hint]

/-- **solution formula for `u₋ = p₋ - p̃₋`** -/
theorem u_minus (k : ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    M.pm s k - Mt.pm s k = -(I * k * ∫ t in (0:ℝ)..s, (qh M Mt t : ℂ) * cexp (Am M Mt t s k)) := by
  set A : ℝ → ℂ := fun s => Am M Mt 0 s k with hA
  have hAc : Continuous A := continuous_iff_continuousAt.2 fun s => (hasDerivAt_Am0 M Mt k s).continuousAt
  have hgc : Continuous fun t => (qh M Mt t : ℂ) * cexp (-A t) :=
    (continuous_ofReal.comp (cont_qh M Mt)).mul (Complex.continuous_exp.comp hAc.neg)
  set F : ℝ → ℂ := fun s => (M.pm s k - Mt.pm s k) * cexp (-A s) +
    I * k * ∫ t in (0:ℝ)..s, (qh M Mt t : ℂ) * cexp (-A t)
  have hpk : ∀ (N : TS k0), Continuous fun s => N.pm s k := fun N =>
    N.cpm.comp (continuous_id.prodMk continuous_const)
  have hFc : Continuous F :=
    (((hpk M).sub (hpk Mt)).mul (Complex.continuous_exp.comp hAc.neg)).add
      (continuous_const.mul (continuous_primitive (fun a b => hgc.intervalIntegrable a b) 0))
  have hF' : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt F 0 x := by
    intro x hx
    have h1 := HasDerivAt.mul (HasDerivAt.sub (M.ricm k x hx) (Mt.ricm k x hx))
      (HasDerivAt.cexp (HasDerivAt.neg (hasDerivAt_Am0 M Mt k x)))
    have h2 := HasDerivAt.const_mul (I * (k : ℂ)) (hgc.integral_hasStrictDerivAt 0 x).hasDerivAt
    refine (HasDerivAt.add h1 h2).congr_deriv ?_
    simp only [qh, A, Pi.sub_apply, Pi.neg_apply]; push_cast; ring
  have hF0 : F s = F 0 := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hFc.continuousOn
      (fun x hx => hF' x ⟨hx.1, lt_of_lt_of_le hx.2 hs.2⟩) intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at this
    exact (sub_eq_zero.1 this.symm)
  have hFv : F 0 = 0 := by
    simp only [F, A, Am_zero, neg_zero, Complex.exp_zero, mul_one, intervalIntegral.integral_same,
      mul_zero, add_zero, M.initm, Mt.initm, sub_self]
  rw [hFv] at hF0
  simp only [F] at hF0
  have hE : ∀ t, cexp (-A t) * cexp (A s) = cexp (Am M Mt t s k) := fun t => by
    rw [← Complex.exp_add]; congr 1; simp only [A]; rw [Am_split M Mt k t s]; ring
  have h1 : (M.pm s k - Mt.pm s k) * cexp (-A s) =
      -(I * k * ∫ t in (0:ℝ)..s, (qh M Mt t : ℂ) * cexp (-A t)) := by
    linear_combination hF0
  have key : M.pm s k - Mt.pm s k = -(I * k * ∫ t in (0:ℝ)..s, (qh M Mt t : ℂ) * cexp (-A t)) *
      cexp (A s) := by
    rw [← h1, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hint : (∫ t in (0:ℝ)..s, (qh M Mt t : ℂ) * cexp (-A t)) * cexp (A s) =
      ∫ t in (0:ℝ)..s, (qh M Mt t : ℂ) * cexp (Am M Mt t s k) := by
    rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr fun t _ => by
      show (qh M Mt t : ℂ) * cexp (-A t) * cexp (A s) = _
      rw [mul_assoc, hE]
  rw [key]
  calc -(I * k * ∫ t in (0:ℝ)..s, (qh M Mt t : ℂ) * cexp (-A t)) * cexp (A s)
      = -(I * k * ((∫ t in (0:ℝ)..s, (qh M Mt t : ℂ) * cexp (-A t)) * cexp (A s))) := by ring
    _ = _ := by rw [hint]

lemma TS.cpk (N : TS k0) (s : ℝ) : Continuous fun k => N.p s k :=
  N.cp.comp (continuous_const.prodMk continuous_id)
lemma TS.cpmk (N : TS k0) (s : ℝ) : Continuous fun k => N.pm s k :=
  N.cpm.comp (continuous_const.prodMk continuous_id)
lemma TS.cdiff (N : TS k0) : Continuous (Function.uncurry fun (s k : ℝ) => N.p s k - N.pm s k) :=
  (N.cp.sub N.cpm).congr fun _ => rfl

/-! ### Lemma 3.4: the representation formula -/

/-- the data term `E(x) = ∫_{-k₀}^{k₀} ε(k) ∫₀ˣ e^{-A₊(0,s;k)} ds dk` (without the factor `2/π`) -/
noncomputable def Edata (x : ℝ) : ℂ :=
  ∫ k in -k0..k0, eps M Mt k * ∫ s in (0:ℝ)..x, cexp (-Ap M Mt 0 s k)

/-- the kernel `K(s,t) = ∫_{-k₀}^{k₀} k (e^{-A₊(t,s;k)} + e^{A₋(t,s;k)}) dk` -/
noncomputable def Kker (s t : ℝ) : ℂ :=
  ∫ k in -k0..k0, (k : ℂ) * (cexp (-Ap M Mt t s k) + cexp (Am M Mt t s k))

lemma cont_eps : Continuous (eps M Mt) := by
  have h : eps M Mt = fun k => M.p 0 k - Mt.p 0 k := funext fun k => by simp [eps, M.init, Mt.init]
  rw [h]
  exact (M.cp.comp (continuous_const.prodMk continuous_id)).sub
    (Mt.cp.comp (continuous_const.prodMk continuous_id))

lemma integrableOn_of_cont {F : ℝ → ℝ → ℂ} (hF : Continuous (Function.uncurry F)) (a b c d : ℝ) :
    IntegrableOn (Function.uncurry F) (uIoc a b ×ˢ uIoc c d) :=
  (hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

lemma cont_Ap_t (s : ℝ) : Continuous (Function.uncurry fun (t k : ℝ) => Ap M Mt t s k) :=
  ((cont_Ap M Mt).comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd) :
    Continuous fun w : ℝ × ℝ => (w.1, s, w.2))).congr fun _ => rfl

lemma cont_Am_t (s : ℝ) : Continuous (Function.uncurry fun (t k : ℝ) => Am M Mt t s k) :=
  ((cont_Am M Mt).comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd) :
    Continuous fun w : ℝ × ℝ => (w.1, s, w.2))).congr fun _ => rfl

lemma cont_Ap_0 : Continuous (Function.uncurry fun (s k : ℝ) => Ap M Mt 0 s k) :=
  ((cont_Ap M Mt).comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd) :
    Continuous fun w : ℝ × ℝ => ((0:ℝ), w.1, w.2))).congr fun _ => rfl

/-- the `k`-integral of `u₊ - u₋` -/
lemma int_diff {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ∫ k in -k0..k0, ((M.p s k - M.pm s k) - (Mt.p s k - Mt.pm s k)) =
      (∫ k in -k0..k0, eps M Mt k * cexp (-Ap M Mt 0 s k)) +
        I * ∫ t in (0:ℝ)..s, (qh M Mt t : ℂ) * Kker M Mt s t := by
  have hG : Continuous (Function.uncurry fun (t k : ℝ) =>
      I * (k : ℂ) * ((qh M Mt t : ℂ) * (cexp (-Ap M Mt t s k) + cexp (Am M Mt t s k)))) := by
    have h1 := cont_Ap_t M Mt s
    have h2 := cont_Am_t M Mt s
    exact (continuous_const.mul (continuous_ofReal.comp continuous_snd)).mul
      ((continuous_ofReal.comp ((cont_qh M Mt).comp continuous_fst)).mul
        ((Complex.continuous_exp.comp h1.neg).add (Complex.continuous_exp.comp h2)))
  have hpt : ∀ k, (M.p s k - M.pm s k) - (Mt.p s k - Mt.pm s k) =
      eps M Mt k * cexp (-Ap M Mt 0 s k) +
        ∫ t in (0:ℝ)..s, I * (k : ℂ) * ((qh M Mt t : ℂ) * (cexp (-Ap M Mt t s k) + cexp (Am M Mt t s k))) := by
    intro k
    have hu := u_plus M Mt k hs
    have hv := u_minus M Mt k hs
    have hi1 : IntervalIntegrable (fun t => (qh M Mt t : ℂ) * cexp (-Ap M Mt t s k)) volume 0 s :=
      ((continuous_ofReal.comp (cont_qh M Mt)).mul (Complex.continuous_exp.comp
        ((cont_Ap_t M Mt s).comp (continuous_id.prodMk continuous_const)).neg)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t => (qh M Mt t : ℂ) * cexp (Am M Mt t s k)) volume 0 s :=
      ((continuous_ofReal.comp (cont_qh M Mt)).mul (Complex.continuous_exp.comp
        ((cont_Am_t M Mt s).comp (continuous_id.prodMk continuous_const)))).intervalIntegrable _ _
    have : ∫ t in (0:ℝ)..s, I * (k : ℂ) * ((qh M Mt t : ℂ) * (cexp (-Ap M Mt t s k) + cexp (Am M Mt t s k))) =
        I * k * (∫ t in (0:ℝ)..s, (qh M Mt t : ℂ) * cexp (-Ap M Mt t s k)) +
          I * k * ∫ t in (0:ℝ)..s, (qh M Mt t : ℂ) * cexp (Am M Mt t s k) := by
      rw [← mul_add, ← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_const_mul]
      congr 1; funext t; ring
    rw [this]
    linear_combination hu - hv
  rw [intervalIntegral.integral_congr (g := fun k => eps M Mt k * cexp (-Ap M Mt 0 s k) +
      ∫ t in (0:ℝ)..s, I * (k : ℂ) * ((qh M Mt t : ℂ) * (cexp (-Ap M Mt t s k) + cexp (Am M Mt t s k))))
      (fun k _ => hpt k)]
  have hA : Continuous fun (k : ℝ) => eps M Mt k * cexp (-Ap M Mt 0 s k) :=
    (cont_eps M Mt).mul (Complex.continuous_exp.comp
      (cont_Ap_comp M Mt continuous_const continuous_const continuous_id).neg)
  have hB : Continuous fun (k : ℝ) => ∫ t in (0:ℝ)..s,
      I * (k : ℂ) * ((qh M Mt t : ℂ) * (cexp (-Ap M Mt t s k) + cexp (Am M Mt t s k))) := by
    have h1 : Continuous fun w : ℝ × ℝ => Ap M Mt w.2 s w.1 :=
      cont_Ap_comp M Mt continuous_snd continuous_const continuous_fst
    have h2 : Continuous fun w : ℝ × ℝ => Am M Mt w.2 s w.1 :=
      cont_Am_comp M Mt continuous_snd continuous_const continuous_fst
    have hG' : Continuous fun w : ℝ × ℝ =>
        I * (w.1 : ℂ) * ((qh M Mt w.2 : ℂ) * (cexp (-Ap M Mt w.2 s w.1) + cexp (Am M Mt w.2 s w.1))) :=
      (continuous_const.mul (continuous_ofReal.comp continuous_fst)).mul
        ((continuous_ofReal.comp ((cont_qh M Mt).comp continuous_snd)).mul
          ((Complex.continuous_exp.comp h1.neg).add (Complex.continuous_exp.comp h2)))
    exact continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hG' 0 s
  rw [intervalIntegral.integral_add (hA.intervalIntegrable _ _) (hB.intervalIntegrable _ _)]
  congr 1
  rw [← intervalIntegral_intervalIntegral_swap (integrableOn_of_cont hG _ _ _ _),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [Kker]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  congr 1; funext k; ring

/-- **Lemma 3.4** (representation formula) -/
theorem rep {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ((Real.log (1 + M.q x) - Real.log (1 + Mt.q x) : ℝ) : ℂ) =
      2 / π * Edata M Mt x + 2 * I / π * ∫ s in (0:ℝ)..x, ∫ t in (0:ℝ)..s, (qh M Mt t : ℂ) * Kker M Mt s t := by
  have hsub : ∀ s ∈ uIcc (0:ℝ) x, s ∈ Icc (0:ℝ) 1 := fun s hs => by
    rw [uIcc_of_le hx.1] at hs; exact ⟨hs.1, hs.2.trans hx.2⟩
  have hc : ∀ (N : TS k0), Continuous fun s => ∫ k in -k0..k0, (N.p s k - N.pm s k) := fun N =>
    continuous_parametric_intervalIntegral_of_continuous' (μ := volume) N.cdiff _ _
  push_cast
  rw [M.trace x hx, Mt.trace x hx, ← mul_sub, ← intervalIntegral.integral_sub
    ((hc M).intervalIntegrable _ _) ((hc Mt).intervalIntegrable _ _)]
  have hk : ∀ s, (∫ k in -k0..k0, (M.p s k - M.pm s k)) - ∫ k in -k0..k0, (Mt.p s k - Mt.pm s k) =
      ∫ k in -k0..k0, ((M.p s k - M.pm s k) - (Mt.p s k - Mt.pm s k)) := fun s => by
    exact (intervalIntegral.integral_sub (f := fun k => M.p s k - M.pm s k)
      (g := fun k => Mt.p s k - Mt.pm s k) (((M.cpk s).sub (M.cpmk s)).intervalIntegrable _ _)
      (((Mt.cpk s).sub (Mt.cpmk s)).intervalIntegrable _ _)).symm
  simp_rw [hk]
  rw [intervalIntegral.integral_congr (fun s hs => int_diff M Mt (hsub s hs))]
  have hA : Continuous fun s => ∫ k in -k0..k0, eps M Mt k * cexp (-Ap M Mt 0 s k) :=
    continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      ((((cont_eps M Mt).comp continuous_snd).mul (Complex.continuous_exp.comp (cont_Ap_0 M Mt).neg)).congr
        fun _ => rfl) _ _
  have hB : Continuous fun s => ∫ t in (0:ℝ)..s, (qh M Mt t : ℂ) * Kker M Mt s t := by
    have hK : Continuous (Function.uncurry fun s t => (qh M Mt t : ℂ) * Kker M Mt s t) := by
      have : Continuous (Function.uncurry fun (z : ℝ × ℝ) (k : ℝ) =>
          (k : ℂ) * (cexp (-Ap M Mt z.2 z.1 k) + cexp (Am M Mt z.2 z.1 k))) := by
        have h1 : Continuous fun w : (ℝ × ℝ) × ℝ => Ap M Mt w.1.2 w.1.1 w.2 :=
          cont_Ap_comp M Mt (continuous_snd.comp continuous_fst) (continuous_fst.comp continuous_fst)
            continuous_snd
        have h2 : Continuous fun w : (ℝ × ℝ) × ℝ => Am M Mt w.1.2 w.1.1 w.2 :=
          cont_Am_comp M Mt (continuous_snd.comp continuous_fst) (continuous_fst.comp continuous_fst)
            continuous_snd
        exact (continuous_ofReal.comp continuous_snd).mul
          ((Complex.continuous_exp.comp h1.neg).add (Complex.continuous_exp.comp h2))
      have hKc : Continuous fun z : ℝ × ℝ => Kker M Mt z.1 z.2 :=
        continuous_parametric_intervalIntegral_of_continuous' (μ := volume) this _ _
      exact (continuous_ofReal.comp ((cont_qh M Mt).comp continuous_snd)).mul hKc
    exact continuous_parametric_intervalIntegral_of_continuous (μ := volume) (a₀ := 0) hK continuous_id
  rw [intervalIntegral.integral_add (f := fun s => ∫ k in -k0..k0, eps M Mt k * cexp (-Ap M Mt 0 s k))
    (g := fun s => I * ∫ t in (0:ℝ)..s, (qh M Mt t : ℂ) * Kker M Mt s t) (hA.intervalIntegrable _ _)
    ((continuous_const.mul hB).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  have hswap : ∫ s in (0:ℝ)..x, ∫ k in -k0..k0, eps M Mt k * cexp (-Ap M Mt 0 s k) = Edata M Mt x := by
    unfold Edata
    rw [intervalIntegral_intervalIntegral_swap (integrableOn_of_cont
      (F := fun s k => eps M Mt k * cexp (-Ap M Mt 0 s k))
      (((cont_eps M Mt).comp continuous_snd).mul (Complex.continuous_exp.comp (cont_Ap_0 M Mt).neg)) _ _ _ _)]
    refine intervalIntegral.integral_congr fun k _ => ?_
    exact intervalIntegral.integral_const_mul _ _
  rw [hswap]
  ring

end PaperVerify.Bao
