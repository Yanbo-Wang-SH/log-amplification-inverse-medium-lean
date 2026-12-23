import PaperVerify.VolterraExist
import PaperVerify.RLMBasic

/-! # paper2: the forward problem — the Jost solution `φ₊`

For a continuous real `q` vanishing outside `(0,1)` and real `k`, the Jost solution is the
solution of `φ(x) = e^{ikx} - k ∫_x^1 sin(k(t-x)) q(t) φ(t) dt` (variation of constants from
`x = 1`), built by `VolterraExist`. It satisfies `φ'' + k²(1+q)φ = 0` on `ℝ` and
`φ(x) = e^{ikx}` for `x ≥ 1`. -/

open MeasureTheory Set Filter Topology intervalIntegral Complex

namespace PaperVerify.RLM

/-- the kernel `-k sin(k(t-x)) q(t)` -/
noncomputable def jK (q : ℝ → ℝ) (k : ℝ) (x t : ℝ) : ℂ := ((-k * Real.sin (k * (t - x)) * q t : ℝ) : ℂ)

/-- the Jost solution `φ₊(·,k)` -/
noncomputable def jost (q : ℝ → ℝ) (k : ℝ) : ℝ → ℂ :=
  PaperVerify.Volterra.sol (jK q k) 1 (fun x => cexp (I * k * x))

section jost

variable {q : ℝ → ℝ} {k : ℝ} (hq : Continuous q) (hq0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → q t = 0)
include hq hq0

lemma exists_bound_q : ∃ Q, 0 ≤ Q ∧ ∀ t, |q t| ≤ Q := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hq.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · exact (Real.norm_eq_abs _ ▸ hC t ht).trans (le_max_left _ _)
  · rw [hq0 t (fun h => ht (Ioo_subset_Icc_self h)), abs_zero]; exact le_max_right _ _

lemma jK_props : ∃ κ, 0 ≤ κ ∧ (∀ x t, ‖jK q k x t‖ ≤ κ) ∧ (∀ x t, 1 < t → jK q k x t = 0) ∧
    Continuous (Function.uncurry (jK q k)) := by
  obtain ⟨Q, hQ0, hQ⟩ := exists_bound_q hq hq0
  refine ⟨|k| * Q, by positivity, fun x t => ?_, fun x t ht => ?_, ?_⟩
  · rw [jK, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg]
    have := Real.abs_sin_le_one (k * (t - x))
    have := hQ t
    calc |k| * |Real.sin (k * (t - x))| * |q t| ≤ |k| * 1 * Q := by gcongr
      _ = |k| * Q := by ring
  · rw [jK, hq0 t (fun h => by linarith [h.2])]; simp
  · unfold jK
    exact Complex.continuous_ofReal.comp
      ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul
        (continuous_snd.sub continuous_fst)))).mul (hq.comp continuous_snd))

lemma continuous_jost : Continuous (jost q k) := by
  obtain ⟨κ, hκ, hKb, hK0, hK⟩ := jK_props (k := k) hq hq0
  exact PaperVerify.Volterra.continuous_sol hκ hKb hK0 hK (by fun_prop) (M := 1)
    (fun x => by rw [show I * (k:ℂ) * (x:ℂ) = ((k * x : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I])

lemma jost_eq (x : ℝ) : jost q k x = cexp (I * k * x) +
    ∫ t in x..1, jK q k x t * jost q k t := by
  obtain ⟨κ, hκ, hKb, hK0, hK⟩ := jK_props (k := k) hq hq0
  exact PaperVerify.Volterra.sol_eq hκ hKb hK0 hK (by fun_prop) (M := 1)
    (fun x => by rw [show I * (k:ℂ) * (x:ℂ) = ((k * x : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]) x

lemma jost_of_ge {x : ℝ} (hx : 1 ≤ x) : jost q k x = cexp (I * k * x) := by
  obtain ⟨κ, hκ, hKb, hK0, hK⟩ := jK_props (k := k) hq hq0
  rw [jost_eq hq hq0 x]
  have := PaperVerify.Volterra.Vop_of_ge hK0 (jost q k) hx
  simp only [PaperVerify.Volterra.Vop] at this
  rw [this, add_zero]

end jost

/-- `S(x) = ∫_x^1 sin(kt) g`, `C(x) = ∫_x^1 cos(kt) g` with `g = qφ₊` -/
noncomputable def jS (q : ℝ → ℝ) (k : ℝ) (x : ℝ) : ℂ :=
  ∫ t in x..1, (Real.sin (k * t) : ℂ) * ((q t : ℂ) * jost q k t)
noncomputable def jC (q : ℝ → ℝ) (k : ℝ) (x : ℝ) : ℂ :=
  ∫ t in x..1, (Real.cos (k * t) : ℂ) * ((q t : ℂ) * jost q k t)

/-- the derivative `φ₊'` -/
noncomputable def jost' (q : ℝ → ℝ) (k : ℝ) (x : ℝ) : ℂ :=
  I * k * cexp (I * k * x) + (k : ℂ) ^ 2 * ((Real.sin (k * x) : ℂ) * jS q k x + (Real.cos (k * x) : ℂ) * jC q k x)

lemma hasDerivAt_back {h : ℝ → ℂ} (hh : Continuous h) (x : ℝ) :
    HasDerivAt (fun x => ∫ t in x..1, h t) (-h x) x := by
  have := (hh.integral_hasStrictDerivAt 1 x).hasDerivAt
  have e : (fun x => ∫ t in x..1, h t) = fun x => -∫ t in (1:ℝ)..x, h t := by
    funext x; rw [integral_symm]
  rw [e]; exact this.neg

lemma hasDerivAt_cs {k : ℝ} (x : ℝ) :
    HasDerivAt (fun x : ℝ => (Real.cos (k * x) : ℂ)) (-(k : ℂ) * (Real.sin (k * x) : ℂ)) x := by
  have := (((Real.hasDerivAt_cos (k * x)).comp x ((hasDerivAt_id x).const_mul k))).ofReal_comp
  refine this.congr_deriv ?_
  push_cast; ring

lemma hasDerivAt_sn {k : ℝ} (x : ℝ) :
    HasDerivAt (fun x : ℝ => (Real.sin (k * x) : ℂ)) ((k : ℂ) * (Real.cos (k * x) : ℂ)) x := by
  have := (((Real.hasDerivAt_sin (k * x)).comp x ((hasDerivAt_id x).const_mul k))).ofReal_comp
  refine this.congr_deriv ?_
  push_cast; ring

lemma hasDerivAt_ex {k : ℝ} (x : ℝ) :
    HasDerivAt (fun x : ℝ => cexp (I * k * x)) (I * k * cexp (I * k * x)) x := by
  have h1 : HasDerivAt (fun y : ℂ => I * k * y) (I * k) (x : ℂ) := by
    simpa using (hasDerivAt_id (x : ℂ)).const_mul (I * (k : ℂ))
  have := (h1.cexp).comp_ofReal
  refine this.congr_deriv ?_
  ring

section jost2

variable {q : ℝ → ℝ} {k : ℝ} (hq : Continuous q) (hq0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → q t = 0)
include hq hq0

lemma continuous_g : Continuous fun t => (q t : ℂ) * jost q k t :=
  (Complex.continuous_ofReal.comp hq).mul (continuous_jost hq hq0)

lemma jost_repr (x : ℝ) : jost q k x = cexp (I * k * x)
    - (k : ℂ) * (Real.cos (k * x) : ℂ) * jS q k x + (k : ℂ) * (Real.sin (k * x) : ℂ) * jC q k x := by
  have hg := continuous_g (k := k) hq hq0
  rw [jost_eq hq hq0 x]
  have hpt : ∀ t, jK q k x t * jost q k t =
      (-(k : ℂ) * (Real.cos (k * x) : ℂ)) * ((Real.sin (k * t) : ℂ) * ((q t : ℂ) * jost q k t)) +
      ((k : ℂ) * (Real.sin (k * x) : ℂ)) * ((Real.cos (k * t) : ℂ) * ((q t : ℂ) * jost q k t)) := by
    intro t
    simp only [jK]
    rw [mul_sub, Real.sin_sub]
    push_cast; ring
  rw [intervalIntegral.integral_congr (fun t _ => hpt t)]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  · simp only [jS, jC]; ring
  · exact ((continuous_const.mul ((Complex.continuous_ofReal.comp
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul hg))).intervalIntegrable _ _
  · exact ((continuous_const.mul ((Complex.continuous_ofReal.comp
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul hg))).intervalIntegrable _ _

/-- **`φ₊' = jost'`** -/
theorem hasDerivAt_jost (x : ℝ) : HasDerivAt (jost q k) (jost' q k x) x := by
  have hg := continuous_g (k := k) hq hq0
  have hsc : Continuous fun t : ℝ => (Real.sin (k * t) : ℂ) * ((q t : ℂ) * jost q k t) :=
    (Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul hg
  have hcc : Continuous fun t : ℝ => (Real.cos (k * t) : ℂ) * ((q t : ℂ) * jost q k t) :=
    (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul hg
  have hS : HasDerivAt (jS q k) (-((Real.sin (k * x) : ℂ) * ((q x : ℂ) * jost q k x))) x :=
    hasDerivAt_back hsc x
  have hC : HasDerivAt (jC q k) (-((Real.cos (k * x) : ℂ) * ((q x : ℂ) * jost q k x))) x :=
    hasDerivAt_back hcc x
  have e : jost q k = fun x : ℝ => cexp (I * k * x)
      - (k : ℂ) * (Real.cos (k * x) : ℂ) * jS q k x + (k : ℂ) * (Real.sin (k * x) : ℂ) * jC q k x :=
    funext (jost_repr hq hq0)
  rw [e]
  have h := ((hasDerivAt_ex (k := k) x).sub (((hasDerivAt_cs (k := k) x).const_mul (k : ℂ)).mul hS)).add
    (((hasDerivAt_sn (k := k) x).const_mul (k : ℂ)).mul hC)
  refine h.congr_deriv ?_
  simp only [jost']
  ring

/-- **Helmholtz**: `φ₊'' = -k²(1+q) φ₊` -/
theorem hasDerivAt_jost' (x : ℝ) :
    HasDerivAt (jost' q k) (-(((k ^ 2 * (1 + q x) : ℝ)) : ℂ) * jost q k x) x := by
  have hg := continuous_g (k := k) hq hq0
  have hsc : Continuous fun t : ℝ => (Real.sin (k * t) : ℂ) * ((q t : ℂ) * jost q k t) :=
    (Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul hg
  have hcc : Continuous fun t : ℝ => (Real.cos (k * t) : ℂ) * ((q t : ℂ) * jost q k t) :=
    (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul hg
  have hS : HasDerivAt (jS q k) (-((Real.sin (k * x) : ℂ) * ((q x : ℂ) * jost q k x))) x :=
    hasDerivAt_back hsc x
  have hC : HasDerivAt (jC q k) (-((Real.cos (k * x) : ℂ) * ((q x : ℂ) * jost q k x))) x :=
    hasDerivAt_back hcc x
  have h := ((hasDerivAt_ex (k := k) x).const_mul (I * k)).add
    ((((hasDerivAt_sn (k := k) x).mul hS).add ((hasDerivAt_cs (k := k) x).mul hC)).const_mul ((k : ℂ) ^ 2))
  refine h.congr_deriv ?_
  have hrep := jost_repr (k := k) hq hq0 x
  have hsc : (Real.sin (k * x) : ℂ) ^ 2 + (Real.cos (k * x) : ℂ) ^ 2 = 1 := by
    rw [← ofReal_pow, ← ofReal_pow, ← ofReal_add, Real.sin_sq_add_cos_sq, ofReal_one]
  push_cast at hrep hsc ⊢
  linear_combination (k:ℂ)^2 * cexp (I * k * x) * Complex.I_sq
    + (-(k:ℂ)^2 * (q x : ℂ) * jost q k x) * hsc + (k:ℂ)^2 * hrep

end jost2

lemma jS_one (q : ℝ → ℝ) (k : ℝ) : jS q k 1 = 0 := by simp [jS]
lemma jC_one (q : ℝ → ℝ) (k : ℝ) : jC q k 1 = 0 := by simp [jC]
lemma jost'_one (q : ℝ → ℝ) (k : ℝ) : jost' q k 1 = I * k * cexp (I * k) := by
  simp [jost', jS_one, jC_one]

/-- `ν = √(1+q)` -/
noncomputable def nu (q : ℝ → ℝ) (x : ℝ) : ℝ := Real.sqrt (1 + q x)
/-- `ν' = q'/(2ν)` -/
noncomputable def nu' (q q' : ℝ → ℝ) (x : ℝ) : ℝ := q' x / (2 * nu q x)

section basic

variable {q q' : ℝ → ℝ} {μ0 : ℝ} (hμ0 : 0 < μ0) (hqd : ∀ x, HasDerivAt q (q' x) x)
  (hq'c : Continuous q') (hq0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → q t = 0) (hμ : ∀ x, μ0 ≤ 1 + q x)
include hμ0 hqd hq'c hq0 hμ

lemma hq_cont : Continuous q := continuous_iff_continuousAt.2 fun x => (hqd x).continuousAt

lemma nu_pos (x : ℝ) : 0 < nu q x := Real.sqrt_pos.2 (by linarith [hμ x])

lemma nu_sq (x : ℝ) : nu q x ^ 2 = 1 + q x := Real.sq_sqrt (by linarith [hμ x])

lemma hasDerivAt_nu (x : ℝ) : HasDerivAt (nu q) (nu' q q' x) x := by
  have h := ((hqd x).const_add 1).sqrt (by linarith [hμ x])
  unfold nu nu'; exact h

lemma continuous_nu' : Continuous (nu' q q') := by
  have hνc : Continuous (nu q) := Real.continuous_sqrt.comp (continuous_const.add (hq_cont hμ0 hqd hq'c hq0 hμ))
  exact hq'c.div (continuous_const.mul hνc) fun x => by
    have := nu_pos hμ0 hqd hq'c hq0 hμ x; positivity

lemma jost_helm (k : ℝ) (x : ℝ) :
    HasDerivAt (jost' q k) (-(((k ^ 2 * nu q x ^ 2 : ℝ)) : ℂ) * jost q k x) x := by
  rw [nu_sq hμ0 hqd hq'c hq0 hμ]
  exact hasDerivAt_jost' (hq_cont hμ0 hqd hq'c hq0 hμ) hq0 x

/-- the flux `Im(φ̄₊ φ₊') = k` -/
theorem jost_flux (k x : ℝ) : ((starRingEnd ℂ) (jost q k x) * jost' q k x).im = k := by
  have hc := hq_cont hμ0 hqd hq'c hq0 hμ
  rw [flux_const (fun x => hasDerivAt_jost hc hq0 x) (jost_helm hμ0 hqd hq'c hq0 hμ k) x 1,
    jost_of_ge hc hq0 le_rfl, jost'_one, ← Complex.exp_conj]
  rw [show (starRingEnd ℂ) (I * k * ((1:ℝ):ℂ)) = -(I * k) by simp [Complex.conj_ofReal]]
  push_cast
  rw [show cexp (-(I * k)) * (I * k * cexp (I * k)) = I * k * (cexp (-(I * k)) * cexp (I * k)) by ring,
    ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  simp

/-- **lem:basic**: with `B ≥ ∫₀¹ 2|ν'|/ν` and `E = 2e^B`, on `[0,1]`:
`|φ₊'| ≤ √E |k|`, `|φ₊| ≤ √(E/μ₀)`, `|φ₊| ≥ 1/√E`. -/
theorem lem_basic {B : ℝ} (hB : ∫ s in (0:ℝ)..1, 2 * |nu' q q' s| / nu q s ≤ B) {k : ℝ} (hk : k ≠ 0)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖jost' q k x‖ ≤ Real.sqrt (2 * Real.exp B) * |k| ∧
    ‖jost q k x‖ ≤ Real.sqrt (2 * Real.exp B / μ0) ∧
    1 / Real.sqrt (2 * Real.exp B) ≤ ‖jost q k x‖ := by
  have hc := hq_cont hμ0 hqd hq'c hq0 hμ
  have hW := energy_le (nu_pos hμ0 hqd hq'c hq0 hμ) (hasDerivAt_nu hμ0 hqd hq'c hq0 hμ)
    (continuous_nu' hμ0 hqd hq'c hq0 hμ) (fun x => hasDerivAt_jost hc hq0 x)
    (jost_helm hμ0 hqd hq'c hq0 hμ k) hx
  have hW1 : energy k (nu q) (jost q k) (jost' q k) 1 = 2 * k ^ 2 := by
    simp only [energy]
    rw [jost_of_ge hc hq0 le_rfl, jost'_one, nu_sq hμ0 hqd hq'c hq0 hμ, hq0 1 (by simp)]
    have h1 : ‖cexp (I * k * ((1:ℝ):ℂ))‖ = 1 := by
      rw [show I * (k:ℂ) * ((1:ℝ):ℂ) = ((k : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have h2 : ‖I * (k:ℂ) * cexp (I * k)‖ = |k| := by
      rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        show I * (k:ℂ) = ((k : ℝ) : ℂ) * I by ring, Complex.norm_exp_ofReal_mul_I]; ring
    rw [h1, h2, sq_abs]; ring
  rw [hW1] at hW
  have hE : 2 * k ^ 2 * Real.exp (∫ s in (0:ℝ)..1, 2 * |nu' q q' s| / nu q s) ≤ 2 * k ^ 2 * Real.exp B := by
    gcongr
  have hW' := hW.trans hE
  simp only [energy] at hW'
  have hν2 := nu_sq hμ0 hqd hq'c hq0 hμ x
  have hk2 : 0 < k ^ 2 := by positivity
  have hEp : 0 < 2 * Real.exp B := by positivity
  -- `|φ'|² ≤ 2k² e^B`
  have h1 : ‖jost' q k x‖ ^ 2 ≤ 2 * Real.exp B * k ^ 2 := by
    have : 0 ≤ k ^ 2 * nu q x ^ 2 * ‖jost q k x‖ ^ 2 := by positivity
    nlinarith
  have hφ'le : ‖jost' q k x‖ ≤ Real.sqrt (2 * Real.exp B) * |k| := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (abs_nonneg k), ← Real.sqrt_mul hEp.le]
    exact Real.sqrt_le_sqrt (by rw [sq_abs]; linarith)
  refine ⟨hφ'le, ?_, ?_⟩
  · -- `μ₀ |φ|² ≤ ν²|φ|² ≤ 2e^B`
    have h2 : k ^ 2 * (μ0 * ‖jost q k x‖ ^ 2) ≤ k ^ 2 * (2 * Real.exp B) := by
      have : μ0 * ‖jost q k x‖ ^ 2 ≤ nu q x ^ 2 * ‖jost q k x‖ ^ 2 := by
        rw [hν2]; gcongr; exact hμ x
      have h0 : 0 ≤ ‖jost' q k x‖ ^ 2 := by positivity
      nlinarith
    have h3 : ‖jost q k x‖ ^ 2 ≤ 2 * Real.exp B / μ0 := by
      rw [le_div_iff₀ hμ0]; nlinarith
    rw [← Real.sqrt_sq (norm_nonneg (jost q k x))]
    exact Real.sqrt_le_sqrt h3
  · -- flux: `|k| ≤ |φ||φ'|`
    have hf := jost_flux hμ0 hqd hq'c hq0 hμ k x
    have hle : |k| ≤ ‖jost q k x‖ * ‖jost' q k x‖ := by
      calc |k| = |((starRingEnd ℂ) (jost q k x) * jost' q k x).im| := by rw [hf]
        _ ≤ ‖(starRingEnd ℂ) (jost q k x) * jost' q k x‖ := Complex.abs_im_le_norm _
        _ = _ := by rw [norm_mul, Complex.norm_conj]
    have hs : 0 < Real.sqrt (2 * Real.exp B) := Real.sqrt_pos.2 hEp
    have hka : 0 < |k| := abs_pos.2 hk
    rw [div_le_iff₀ hs]
    have := hle.trans (mul_le_mul_of_nonneg_left hφ'le (norm_nonneg _))
    nlinarith

end basic

end PaperVerify.RLM
