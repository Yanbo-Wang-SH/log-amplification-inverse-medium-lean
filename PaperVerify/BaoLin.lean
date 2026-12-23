import PaperVerify.BaoStab

/-!
# Bao paper, §3.2: the linearized reconstruction

The linearized truncated system (eq:lin) around a medium `M`, its representation formula
(eq:replin), which is Lemma 3.4 with `P = 2p₊` (i.e. the pair `(M, M)`), and its consequences.
-/

open MeasureTheory Set Filter Topology Complex intervalIntegral
open scoped Real

namespace PaperVerify.Bao

variable {k0 : ℝ}

/-- a solution `(v₊, v₋, q̇)` of the linearized truncated system (eq:lin) with data `e` -/
structure LinSol (M : TS k0) (e : ℝ → ℂ) where
  v : ℝ → ℝ → ℂ
  vm : ℝ → ℝ → ℂ
  qd : ℝ → ℝ
  cv : Continuous (Function.uncurry v)
  cvm : Continuous (Function.uncurry vm)
  cqd : Continuous qd
  ode : ∀ k x, x ∈ Ioo (0:ℝ) 1 →
    HasDerivAt (fun x => v x k) (I * k * qd x - I * k * (M.p x k + M.p x k) * v x k) x
  odem : ∀ k x, x ∈ Ioo (0:ℝ) 1 →
    HasDerivAt (fun x => vm x k) (-(I * k * qd x) + I * k * (M.pm x k + M.pm x k) * vm x k) x
  init : ∀ k, v 0 k = e k
  initm : ∀ k, vm 0 k = 0
  trace : ∀ x ∈ Icc (0:ℝ) 1, ((qd x / (1 + M.q x) : ℝ) : ℂ) =
    2 / π * ∫ s in (0:ℝ)..x, ∫ k in -k0..k0, (v s k - vm s k)

/-- the data term with an arbitrary perturbation `e` -/
noncomputable def EdE (M Mt : TS k0) (e : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ k in -k0..k0, e k * ∫ s in (0:ℝ)..x, cexp (-Ap M Mt 0 s k)

lemma Edata_eq (M Mt : TS k0) (x : ℝ) : Edata M Mt x = EdE M Mt (eps M Mt) x := rfl

variable {M : TS k0} {e : ℝ → ℂ} (L : LinSol M e)

theorem v_plus (k : ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    L.v s k = e k * cexp (-Ap M M 0 s k) +
      I * k * ∫ t in (0:ℝ)..s, (L.qd t : ℂ) * cexp (-Ap M M t s k) := by
  set A : ℝ → ℂ := fun s => Ap M M 0 s k with hA
  have hAc : Continuous A := continuous_iff_continuousAt.2 fun s => (hasDerivAt_Ap0 M M k s).continuousAt
  have hgc : Continuous fun t => (L.qd t : ℂ) * cexp (A t) :=
    (continuous_ofReal.comp L.cqd).mul (Complex.continuous_exp.comp hAc)
  set F : ℝ → ℂ := fun s => L.v s k * cexp (A s) - I * k * ∫ t in (0:ℝ)..s, (L.qd t : ℂ) * cexp (A t)
  have hvk : Continuous fun s => L.v s k := L.cv.comp (continuous_id.prodMk continuous_const)
  have hFc : Continuous F :=
    (hvk.mul (Complex.continuous_exp.comp hAc)).sub
      (continuous_const.mul (continuous_primitive (fun a b => hgc.intervalIntegrable a b) 0))
  have hF' : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt F 0 x := by
    intro x hx
    have h1 := HasDerivAt.mul (L.ode k x hx) (HasDerivAt.cexp (hasDerivAt_Ap0 M M k x))
    have h2 := HasDerivAt.const_mul (I * (k : ℂ)) (hgc.integral_hasStrictDerivAt 0 x).hasDerivAt
    refine (HasDerivAt.sub h1 h2).congr_deriv ?_
    simp only [A]; ring
  have hF0 : F s = F 0 := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hFc.continuousOn
      (fun x hx => hF' x ⟨hx.1, lt_of_lt_of_le hx.2 hs.2⟩) intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at this
    exact (sub_eq_zero.1 this.symm)
  have hFv : F 0 = e k := by
    simp only [F, A, Ap_zero, Complex.exp_zero, mul_one, intervalIntegral.integral_same, mul_zero,
      sub_zero, L.init]
  rw [hFv] at hF0
  simp only [F] at hF0
  have hE : ∀ t, cexp (A t) * cexp (-A s) = cexp (-Ap M M t s k) := fun t => by
    rw [← Complex.exp_add]; congr 1; simp only [A]; rw [Ap_split M M k t s]; ring
  have h1 : L.v s k * cexp (A s) = e k + I * k * ∫ t in (0:ℝ)..s, (L.qd t : ℂ) * cexp (A t) := by
    linear_combination hF0
  have key : L.v s k = (e k + I * k * ∫ t in (0:ℝ)..s, (L.qd t : ℂ) * cexp (A t)) * cexp (-A s) := by
    rw [← h1, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hint : (∫ t in (0:ℝ)..s, (L.qd t : ℂ) * cexp (A t)) * cexp (-A s) =
      ∫ t in (0:ℝ)..s, (L.qd t : ℂ) * cexp (-Ap M M t s k) := by
    rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr fun t _ => by
      show (L.qd t : ℂ) * cexp (A t) * cexp (-A s) = _
      rw [mul_assoc, hE]
  rw [key]
  calc (e k + I * k * ∫ t in (0:ℝ)..s, (L.qd t : ℂ) * cexp (A t)) * cexp (-A s)
      = e k * cexp (-A s) + I * k * ((∫ t in (0:ℝ)..s, (L.qd t : ℂ) * cexp (A t)) * cexp (-A s)) := by ring
    _ = _ := by rw [hint]

theorem v_minus (k : ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    L.vm s k = -(I * k * ∫ t in (0:ℝ)..s, (L.qd t : ℂ) * cexp (Am M M t s k)) := by
  set A : ℝ → ℂ := fun s => Am M M 0 s k with hA
  have hAc : Continuous A := continuous_iff_continuousAt.2 fun s => (hasDerivAt_Am0 M M k s).continuousAt
  have hgc : Continuous fun t => (L.qd t : ℂ) * cexp (-A t) :=
    (continuous_ofReal.comp L.cqd).mul (Complex.continuous_exp.comp hAc.neg)
  set F : ℝ → ℂ := fun s => L.vm s k * cexp (-A s) + I * k * ∫ t in (0:ℝ)..s, (L.qd t : ℂ) * cexp (-A t)
  have hvk : Continuous fun s => L.vm s k := L.cvm.comp (continuous_id.prodMk continuous_const)
  have hFc : Continuous F :=
    (hvk.mul (Complex.continuous_exp.comp hAc.neg)).add
      (continuous_const.mul (continuous_primitive (fun a b => hgc.intervalIntegrable a b) 0))
  have hF' : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt F 0 x := by
    intro x hx
    have h1 := HasDerivAt.mul (L.odem k x hx) (HasDerivAt.cexp (HasDerivAt.neg (hasDerivAt_Am0 M M k x)))
    have h2 := HasDerivAt.const_mul (I * (k : ℂ)) (hgc.integral_hasStrictDerivAt 0 x).hasDerivAt
    refine (HasDerivAt.add h1 h2).congr_deriv ?_
    simp only [A, Pi.neg_apply]; ring
  have hF0 : F s = F 0 := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hFc.continuousOn
      (fun x hx => hF' x ⟨hx.1, lt_of_lt_of_le hx.2 hs.2⟩) intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at this
    exact (sub_eq_zero.1 this.symm)
  have hFv : F 0 = 0 := by
    simp only [F, A, Am_zero, neg_zero, Complex.exp_zero, mul_one, intervalIntegral.integral_same,
      mul_zero, add_zero, L.initm]
  rw [hFv] at hF0
  simp only [F] at hF0
  have hE : ∀ t, cexp (-A t) * cexp (A s) = cexp (Am M M t s k) := fun t => by
    rw [← Complex.exp_add]; congr 1; simp only [A]; rw [Am_split M M k t s]; ring
  have h1 : L.vm s k * cexp (-A s) = -(I * k * ∫ t in (0:ℝ)..s, (L.qd t : ℂ) * cexp (-A t)) := by
    linear_combination hF0
  have key : L.vm s k = -(I * k * ∫ t in (0:ℝ)..s, (L.qd t : ℂ) * cexp (-A t)) * cexp (A s) := by
    rw [← h1, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hint : (∫ t in (0:ℝ)..s, (L.qd t : ℂ) * cexp (-A t)) * cexp (A s) =
      ∫ t in (0:ℝ)..s, (L.qd t : ℂ) * cexp (Am M M t s k) := by
    rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr fun t _ => by
      show (L.qd t : ℂ) * cexp (-A t) * cexp (A s) = _
      rw [mul_assoc, hE]
  rw [key]
  calc -(I * k * ∫ t in (0:ℝ)..s, (L.qd t : ℂ) * cexp (-A t)) * cexp (A s)
      = -(I * k * ((∫ t in (0:ℝ)..s, (L.qd t : ℂ) * cexp (-A t)) * cexp (A s))) := by ring
    _ = _ := by rw [hint]

lemma int_diff_lin (he : Continuous e) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ∫ k in -k0..k0, (L.v s k - L.vm s k) =
      (∫ k in -k0..k0, e k * cexp (-Ap M M 0 s k)) +
        I * ∫ t in (0:ℝ)..s, (L.qd t : ℂ) * Kker M M s t := by
  have hG : Continuous (Function.uncurry fun (t k : ℝ) =>
      I * (k : ℂ) * ((L.qd t : ℂ) * (cexp (-Ap M M t s k) + cexp (Am M M t s k)))) := by
    have h1 := cont_Ap_t M M s
    have h2 := cont_Am_t M M s
    exact (continuous_const.mul (continuous_ofReal.comp continuous_snd)).mul
      ((continuous_ofReal.comp (L.cqd.comp continuous_fst)).mul
        ((Complex.continuous_exp.comp h1.neg).add (Complex.continuous_exp.comp h2)))
  have hpt : ∀ k, L.v s k - L.vm s k =
      e k * cexp (-Ap M M 0 s k) +
        ∫ t in (0:ℝ)..s, I * (k : ℂ) * ((L.qd t : ℂ) * (cexp (-Ap M M t s k) + cexp (Am M M t s k))) := by
    intro k
    have hu := v_plus L k hs
    have hv := v_minus L k hs
    have hi1 : IntervalIntegrable (fun t => (L.qd t : ℂ) * cexp (-Ap M M t s k)) volume 0 s :=
      ((continuous_ofReal.comp L.cqd).mul (Complex.continuous_exp.comp
        ((cont_Ap_t M M s).comp (continuous_id.prodMk continuous_const)).neg)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t => (L.qd t : ℂ) * cexp (Am M M t s k)) volume 0 s :=
      ((continuous_ofReal.comp L.cqd).mul (Complex.continuous_exp.comp
        ((cont_Am_t M M s).comp (continuous_id.prodMk continuous_const)))).intervalIntegrable _ _
    have : ∫ t in (0:ℝ)..s, I * (k : ℂ) * ((L.qd t : ℂ) * (cexp (-Ap M M t s k) + cexp (Am M M t s k))) =
        I * k * (∫ t in (0:ℝ)..s, (L.qd t : ℂ) * cexp (-Ap M M t s k)) +
          I * k * ∫ t in (0:ℝ)..s, (L.qd t : ℂ) * cexp (Am M M t s k) := by
      rw [← mul_add, ← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_const_mul]
      congr 1; funext t; ring
    rw [this]
    linear_combination hu - hv
  rw [intervalIntegral.integral_congr (g := fun k => e k * cexp (-Ap M M 0 s k) +
      ∫ t in (0:ℝ)..s, I * (k : ℂ) * ((L.qd t : ℂ) * (cexp (-Ap M M t s k) + cexp (Am M M t s k))))
      (fun k _ => hpt k)]
  have hA : Continuous fun (k : ℝ) => e k * cexp (-Ap M M 0 s k) :=
    he.mul (Complex.continuous_exp.comp (cont_Ap_comp M M continuous_const continuous_const continuous_id).neg)
  have hB : Continuous fun (k : ℝ) => ∫ t in (0:ℝ)..s,
      I * (k : ℂ) * ((L.qd t : ℂ) * (cexp (-Ap M M t s k) + cexp (Am M M t s k))) := by
    have h1 : Continuous fun w : ℝ × ℝ => Ap M M w.2 s w.1 :=
      cont_Ap_comp M M continuous_snd continuous_const continuous_fst
    have h2 : Continuous fun w : ℝ × ℝ => Am M M w.2 s w.1 :=
      cont_Am_comp M M continuous_snd continuous_const continuous_fst
    have hG' : Continuous fun w : ℝ × ℝ =>
        I * (w.1 : ℂ) * ((L.qd w.2 : ℂ) * (cexp (-Ap M M w.2 s w.1) + cexp (Am M M w.2 s w.1))) :=
      (continuous_const.mul (continuous_ofReal.comp continuous_fst)).mul
        ((continuous_ofReal.comp (L.cqd.comp continuous_snd)).mul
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

/-- **(eq:replin)**: the representation formula for the linearized reconstruction -/
theorem rep_lin (he : Continuous e) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ((L.qd x / (1 + M.q x) : ℝ) : ℂ) =
      2 / π * EdE M M e x + 2 * I / π * ∫ s in (0:ℝ)..x, ∫ t in (0:ℝ)..s, (L.qd t : ℂ) * Kker M M s t := by
  have hsub : ∀ s ∈ uIcc (0:ℝ) x, s ∈ Icc (0:ℝ) 1 := fun s hs => by
    rw [uIcc_of_le hx.1] at hs; exact ⟨hs.1, hs.2.trans hx.2⟩
  rw [L.trace x hx, intervalIntegral.integral_congr (fun s hs => int_diff_lin L he (hsub s hs))]
  have hA : Continuous fun s => ∫ k in -k0..k0, e k * cexp (-Ap M M 0 s k) :=
    continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (((he.comp continuous_snd).mul (Complex.continuous_exp.comp (cont_Ap_0 M M).neg)).congr
        fun _ => rfl) _ _
  have hB : Continuous fun s => ∫ t in (0:ℝ)..s, (L.qd t : ℂ) * Kker M M s t := by
    have hK : Continuous (Function.uncurry fun s t => (L.qd t : ℂ) * Kker M M s t) := by
      have : Continuous (Function.uncurry fun (z : ℝ × ℝ) (k : ℝ) =>
          (k : ℂ) * (cexp (-Ap M M z.2 z.1 k) + cexp (Am M M z.2 z.1 k))) := by
        have h1 : Continuous fun w : (ℝ × ℝ) × ℝ => Ap M M w.1.2 w.1.1 w.2 :=
          cont_Ap_comp M M (continuous_snd.comp continuous_fst) (continuous_fst.comp continuous_fst)
            continuous_snd
        have h2 : Continuous fun w : (ℝ × ℝ) × ℝ => Am M M w.1.2 w.1.1 w.2 :=
          cont_Am_comp M M (continuous_snd.comp continuous_fst) (continuous_fst.comp continuous_fst)
            continuous_snd
        exact (continuous_ofReal.comp continuous_snd).mul
          ((Complex.continuous_exp.comp h1.neg).add (Complex.continuous_exp.comp h2))
      have hKc : Continuous fun z : ℝ × ℝ => Kker M M z.1 z.2 :=
        continuous_parametric_intervalIntegral_of_continuous' (μ := volume) this _ _
      exact (continuous_ofReal.comp (L.cqd.comp continuous_snd)).mul hKc
    exact continuous_parametric_intervalIntegral_of_continuous (μ := volume) (a₀ := 0) hK continuous_id
  rw [intervalIntegral.integral_add (f := fun s => ∫ k in -k0..k0, e k * cexp (-Ap M M 0 s k))
    (g := fun s => I * ∫ t in (0:ℝ)..s, (L.qd t : ℂ) * Kker M M s t) (hA.intervalIntegrable _ _)
    ((continuous_const.mul hB).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  have hswap : ∫ s in (0:ℝ)..x, ∫ k in -k0..k0, e k * cexp (-Ap M M 0 s k) = EdE M M e x := by
    unfold EdE
    rw [intervalIntegral_intervalIntegral_swap (integrableOn_of_cont
      (F := fun s k => e k * cexp (-Ap M M 0 s k))
      ((he.comp continuous_snd).mul (Complex.continuous_exp.comp (cont_Ap_0 M M).neg)) _ _ _ _)]
    refine intervalIntegral.integral_congr fun k _ => ?_
    exact intervalIntegral.integral_const_mul _ _
  rw [hswap]
  ring

/-- the data term for a general symmetric perturbation -/
theorem data_boundE {M Mt : TS k0} {b B c1 c2 : ℝ} (hM : ChenBd M b B c1 c2) (hMt : ChenBd Mt b B c1 c2)
    (hb : 0 < b) (hc2 : 0 ≤ c2) (hk0 : 0 ≤ k0) {e : ℝ → ℂ} (he : Continuous e)
    (hes : ∀ k, e (-k) = (starRingEnd ℂ) (e k)) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖EdE M Mt e x‖ ≤ 2 * (Cosc b c1 c2 * Nk e k0) := by
  set g : ℝ → ℝ := fun k => Cosc b c1 c2 * (‖e k‖ * (1 / max 1 |k|))
  have hgc : Continuous g := continuous_const.mul (he.norm.mul cont_w)
  have hge : ∀ k, g (-k) = g k := fun k => by simp only [g, hes, Complex.norm_conj, abs_neg]
  have h1 : ‖EdE M Mt e x‖ ≤ ∫ k in -k0..k0, g k := by
    unfold EdE
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Eventually.of_forall fun k hk => ?_) (hgc.intervalIntegrable _ _)
    have hkI : k ∈ Icc (-k0) k0 := ⟨hk.1.le, hk.2⟩
    rw [norm_mul]
    have := osc_bound M Mt hM hMt hb hc2 hx hkI
    simp only [g]
    nlinarith [norm_nonneg (e k)]
  rw [int_even hgc hge, intervalIntegral.integral_const_mul] at h1
  exact h1

/-- the kernel term for a general continuous `f` -/
theorem kterm_boundF {M Mt : TS k0} {b B c1 c2 c5 : ℝ} {m : ℕ} (hM : ChenBd M b B c1 c2)
    (hMt : ChenBd Mt b B c1 c2) (hS : Symm M) (hSt : Symm Mt) (hC : Close M m c5) (hCt : Close Mt m c5)
    (hm : 4 ≤ m) (hk0 : 1 ≤ k0) (hc5 : 0 ≤ c5) {f : ℝ → ℝ} (hf : Continuous f)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖∫ s in (0:ℝ)..x, ∫ t in (0:ℝ)..s, (f t : ℂ) * Kker M Mt s t‖ ≤ CK c1 c5 * ∫ t in (0:ℝ)..x, |f t| := by
  have hqc : Continuous fun t => |f t| := hf.abs
  have hCK : 0 ≤ CK c1 c5 := le_trans (norm_nonneg _)
    (kernel_bound M Mt hM hMt hS hSt hC hCt hm hk0 hc5 (s := 0) (t := 0) ⟨le_rfl, zero_le_one⟩
      ⟨le_rfl, zero_le_one⟩)
  have hI0 : 0 ≤ ∫ t in (0:ℝ)..x, |f t| := intervalIntegral.integral_nonneg hx.1 fun t _ => abs_nonneg _
  have hin : ∀ s ∈ uIoc (0:ℝ) x, ‖∫ t in (0:ℝ)..s, (f t : ℂ) * Kker M Mt s t‖ ≤
      CK c1 c5 * ∫ t in (0:ℝ)..x, |f t| := by
    intro s hs
    rw [uIoc_of_le hx.1] at hs
    have hs1 : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le, hs.2.trans hx.2⟩
    have hgi : IntervalIntegrable (fun t => |f t| * CK c1 c5) volume 0 s :=
      (hqc.mul continuous_const).intervalIntegrable _ _
    have hpt : ∀ᵐ t ∂volume, t ∈ Ioc (0:ℝ) s → ‖(f t : ℂ) * Kker M Mt s t‖ ≤ |f t| * CK c1 c5 := by
      refine ae_of_all _ fun t ht => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (kernel_bound M Mt hM hMt hS hSt hC hCt hm hk0 hc5 hs1
        ⟨ht.1.le, ht.2.trans hs1.2⟩) (abs_nonneg _)
    refine (intervalIntegral.norm_integral_le_of_norm_le hs.1.le hpt hgi).trans ?_
    rw [intervalIntegral.integral_mul_const, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hCK
    exact intervalIntegral.integral_mono_interval (f := fun t => |f t|) le_rfl hs.1.le hs.2
      (ae_of_all _ fun t => abs_nonneg (f t)) (hqc.intervalIntegrable _ _)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hin).trans ?_
  have : |x - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg hx.1]; exact hx.2
  have h0 : 0 ≤ CK c1 c5 * ∫ t in (0:ℝ)..x, |f t| := mul_nonneg hCK hI0
  nlinarith

/-- `‖𝓛_{k₀} ε‖_∞ ≤ Λ N_{k₀}(ε)` -/
theorem stab_lin {b B c1 c2 c5 n2 : ℝ} {m : ℕ} (hM : ChenBd M b B c1 c2) (hS : Symm M)
    (hC : Close M m c5) (hm : 4 ≤ m) (hk0 : 1 ≤ k0) (hc5 : 0 ≤ c5) (hb : 0 < b) (hc2 : 0 ≤ c2)
    (hn : ∀ x ∈ Icc (0:ℝ) 1, 1 + M.q x ≤ n2) (he : Continuous e)
    (hes : ∀ k, e (-k) = (starRingEnd ℂ) (e k)) :
    ∀ x ∈ Icc (0:ℝ) 1, |L.qd x| ≤ Lam b c1 c2 c5 n2 * Nk e k0 := by
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hn2 : 0 ≤ n2 := ((M.pos 0 h01).le).trans (hn 0 h01)
  have hc1 : 0 ≤ c1 := le_trans (norm_nonneg _)
    (norm_exp_negAp M M hM hM h01 h01 (k := 0) ⟨by linarith, by linarith⟩)
  have hCo : 0 ≤ Cosc b c1 c2 := by unfold Cosc; positivity
  have hCK : 0 ≤ CK c1 c5 := by unfold CK; positivity
  have hN : 0 ≤ Nk e k0 := intervalIntegral.integral_nonneg (by linarith) fun k _ => by positivity
  have hpi : (0:ℝ) < 2 / π := by positivity
  set α := n2 * (2 / π) * (2 * (Cosc b c1 c2 * Nk e k0))
  set β := n2 * (2 / π) * CK c1 c5
  have key : ∀ x ∈ Icc (0:ℝ) 1, |L.qd x| ≤ α + β * ∫ t in (0:ℝ)..x, |L.qd t| := by
    intro x hx
    have hr := congrArg norm (rep_lin L he hx)
    rw [Complex.norm_real, Real.norm_eq_abs] at hr
    have e1 : ‖(2:ℂ) / (π:ℂ)‖ = 2 / π := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]; simp
    have e2 : ‖(2:ℂ) * I / (π:ℂ)‖ = 2 / π := by
      rw [norm_div, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]; simp
    have hlog : |L.qd x / (1 + M.q x)| ≤ 2 / π * (2 * (Cosc b c1 c2 * Nk e k0)) +
          2 / π * (CK c1 c5 * ∫ t in (0:ℝ)..x, |L.qd t|) := by
      rw [hr]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, e1, e2]
      exact add_le_add (mul_le_mul_of_nonneg_left (data_boundE hM hM hb hc2 (by linarith) he hes hx) hpi.le)
        (mul_le_mul_of_nonneg_left (kterm_boundF hM hM hS hS hC hC hm hk0 hc5 L.cqd hx) hpi.le)
    have hp := M.pos x hx
    have hq : |L.qd x| ≤ n2 * |L.qd x / (1 + M.q x)| := by
      rw [abs_div, abs_of_pos hp, mul_div_assoc', le_div_iff₀ hp]
      have := mul_le_mul_of_nonneg_left (hn x hx) (abs_nonneg (L.qd x))
      linarith
    calc |L.qd x| ≤ n2 * |L.qd x / (1 + M.q x)| := hq
      _ ≤ n2 * (2 / π * (2 * (Cosc b c1 c2 * Nk e k0)) +
          2 / π * (CK c1 c5 * ∫ t in (0:ℝ)..x, |L.qd t|)) := mul_le_mul_of_nonneg_left hlog hn2
      _ = α + β * ∫ t in (0:ℝ)..x, |L.qd t| := by simp only [α, β]; ring
  have hα : 0 ≤ α := by positivity
  have hβ : 0 ≤ β := by positivity
  intro x hx
  have := gronwall01 L.cqd.abs hα hβ key x hx
  have hexp : Real.exp (β * x) ≤ Real.exp β := Real.exp_le_exp.2 (by nlinarith [hx.2, hx.1])
  calc |L.qd x| ≤ α * Real.exp (β * x) := this
    _ ≤ α * Real.exp β := mul_le_mul_of_nonneg_left hexp hα
    _ = Lam b c1 c2 c5 n2 * Nk e k0 := by simp only [α, β, Lam]; ring

end PaperVerify.Bao
