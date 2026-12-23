import PaperVerify.ChenDecay
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Chen–Rokhlin's trace formula (truncated form)

`|q'/(1+q) - (2/π) ∫_{-a}^{a} (p₊ - p₋) dk| ≤ C a^{1-m}`.

`f = p₊ - p₋` is holomorphic in `Im k > 0`, continuous on `Im k ≥ 0`, and
`f = iq'/(2(1+q)k) + O(k⁻²)` there, so `∫_{-R}^{R} f → π q'/(2(1+q))` (rectangle contours);
on the real axis `f(k) + f(-k) = 2 Re(p̄₊ - p₋)`, whose decay (Proposition 2.1 (d)) bounds the tail.
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory
open PaperVerify.RLM
open scoped ComplexConjugate Real

namespace PaperVerify.Chen

section symm

variable {q : ℝ → ℝ}

/-- parity of the coefficients: `āⱼ = (-1)ʲ aⱼ`, `b̄ⱼ = (-1)^{j+1} bⱼ` -/
lemma conj_int {g : ℝ → ℂ} (hg : Continuous g) (a b : ℝ) :
    conj (∫ t in a..b, g t) = ∫ t in a..b, conj (g t) := by
  have := (Complex.conjCLE.toContinuousLinearMap).intervalIntegral_comp_comm (μ := volume)
    (hg.intervalIntegrable a b)
  simpa using this.symm

lemma coef_conj (hq : Continuous q) (x : ℝ) : ∀ j, conj (ca q j x) = (-1) ^ j * ca q j x ∧
    conj (cb q j x) = (-1) ^ (j + 1) * cb q j x := by
  intro j
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have hb := (continuous_coef hq j).2
    have ha := (continuous_coef hq j).1
    constructor
    · rw [ca_succ, conj_int hb]
      simp_rw [fun t => (ih t).2]
      rw [intervalIntegral.integral_const_mul]
    · rw [cb_succ, map_neg, conj_int (g := fun t => ((1 + q t : ℝ) : ℂ) * ca q j t)
        ((continuous_ofReal.comp (continuous_const.add hq)).mul ha)]
      simp only [map_mul, Complex.conj_ofReal]
      simp_rw [fun t => (ih t).1]
      rw [show (fun t : ℝ => ((1 + q t : ℝ) : ℂ) * ((-1) ^ j * ca q j t)) =
        fun t => (-1) ^ j * (((1 + q t : ℝ) : ℂ) * ca q j t) by funext t; ring]
      rw [intervalIntegral.integral_const_mul]; ring

lemma psi_neg (hq : Continuous q) {N : ℝ} (hN : 1 ≤ N) (hqN : ∀ t, |1 + q t| ≤ N) (k : ℝ) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) : psi q (-(k : ℂ)) x = conj (psi q k x) ∧
      chi q (-(k : ℂ)) x = -conj (chi q k x) := by
  have hs : ∀ (c : ℕ → ℂ), (∀ j, ‖c j‖ ≤ N ^ j / j.factorial) → Summable fun j => c j * (k : ℂ) ^ j :=
    fun c hc => Summable.of_norm_bounded (summable_exp_bound (N * ‖(k : ℂ)‖)) fun j => norm_term_le (hc j)
  constructor
  · rw [psi, psi, Complex.conj_tsum]
    congr 1; funext j
    rw [map_mul, map_pow, Complex.conj_ofReal, (coef_conj hq x j).1, neg_pow]; ring
  · rw [chi, chi, Complex.conj_tsum, ← tsum_neg]
    congr 1; funext j
    rw [map_mul, map_pow, Complex.conj_ofReal, (coef_conj hq x j).2, neg_pow, pow_succ]; ring

/-- `p₊(x,-k) = conj p₊(x,k)` for real `k` -/
lemma pz_neg (hq : Continuous q) {N : ℝ} (hN : 1 ≤ N) (hqN : ∀ t, |1 + q t| ≤ N) (k : ℝ) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) : pz q (-(k : ℂ)) x = conj (pz q k x) := by
  obtain ⟨h1, h2⟩ := psi_neg hq hN hqN k hx
  rw [pz, pz, h1, h2, map_div₀, map_mul, Complex.conj_I]
  ring

end symm

/-- Cauchy on rectangles: a function holomorphic in the upper half plane with `|g| ≤ C/|z|²`
has `|∫_{-R}^{R} g| ≤ 4C/R` -/
theorem int_real_le_of_decay {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g {z | 0 < z.im})
    (hc : ContinuousOn g {z | 0 ≤ z.im}) {C K : ℝ} (hK : 1 ≤ K)
    (hb : ∀ z : ℂ, 0 ≤ z.im → K ≤ ‖z‖ → ‖g z‖ ≤ C / ‖z‖ ^ 2) {R : ℝ} (hR : K ≤ R) :
    ‖∫ t in (-R)..R, g t‖ ≤ 4 * C / R := by
  have hR0 : 0 < R := by linarith
  have hrect := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn g
    (-R : ℂ) ((R : ℂ) + R * I)
    (hc.mono fun z hz => by
      rw [mem_reProdIm] at hz
      have him := hz.2
      rw [show ((-R : ℂ)).im = 0 by simp, show ((R : ℂ) + R * I).im = R by simp, uIcc_of_le hR0.le] at him
      exact him.1)
    (hd.mono fun z hz => by
      rw [mem_reProdIm] at hz
      have him := hz.2
      rw [show ((-R : ℂ)).im = 0 by simp, show ((R : ℂ) + R * I).im = R by simp, min_eq_left hR0.le] at him
      exact him.1)
  simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero,
    Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add,
    Complex.add_re, Complex.mul_re, sub_zero, Complex.ofReal_zero, zero_mul, add_zero, smul_eq_mul] at hrect
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hb (K : ℂ) (by simp)
      (by rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _))
    have hK2 : 0 < ‖(K : ℂ)‖ ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; positivity
    exact (div_nonneg_iff.1 this).elim (·.1) fun h => absurd h.2 (not_le.2 hK2)
  have hbound : ∀ z : ℂ, 0 ≤ z.im → R ≤ ‖z‖ → ‖g z‖ ≤ C / R ^ 2 := fun z hz hzR =>
    (hb z hz (hR.trans hzR)).trans
      (div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_left₀ hR0.le hzR 2))
  have e : ∫ t in (-R)..R, g t = (∫ x in (-R)..R, g (x + R * I)) - I * (∫ y in (0:ℝ)..R, g (R + y * I)) +
      I * ∫ y in (0:ℝ)..R, g (-R + y * I) := by
    simp only [Complex.ofReal_neg] at hrect
    linear_combination hrect
  rw [e]
  have h1 : ‖∫ x in (-R)..R, g (x + R * I)‖ ≤ C / R ^ 2 * |R - -R| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => hbound _ (by simp; linarith) (by
      have := Complex.abs_im_le_norm ((x : ℂ) + R * I)
      simp at this; rwa [abs_of_pos hR0] at this)
  have h2 : ‖∫ y in (0:ℝ)..R, g (R + y * I)‖ ≤ C / R ^ 2 * |R - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => by
      rw [uIoc_of_le hR0.le] at hy
      refine hbound _ (by simp; linarith [hy.1]) ?_
      have := Complex.abs_re_le_norm ((R : ℂ) + y * I)
      simp at this; rwa [abs_of_pos hR0] at this
  have h3 : ‖∫ y in (0:ℝ)..R, g (-R + y * I)‖ ≤ C / R ^ 2 * |R - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => by
      rw [uIoc_of_le hR0.le] at hy
      refine hbound _ (by simp; linarith [hy.1]) ?_
      have := Complex.abs_re_le_norm (-(R : ℂ) + y * I)
      simp at this; rwa [abs_of_pos hR0] at this
  rw [show R - -R = 2 * R by ring, sub_zero, abs_of_pos (by linarith : (0:ℝ) < 2 * R),
    abs_of_pos hR0] at *
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul]
  calc ‖∫ x in (-R)..R, g (x + R * I)‖ + ‖∫ y in (0:ℝ)..R, g (R + y * I)‖ +
        ‖∫ y in (0:ℝ)..R, g (-R + y * I)‖ ≤ C / R ^ 2 * (2 * R) + C / R ^ 2 * R + C / R ^ 2 * R := by
        linarith
    _ = 4 * C / R := by field_simp; ring

/-- `∫_{-R}^{R} dt/(t+i) = -2i arctan R` -/
lemma int_inv_add_I (R : ℝ) : ∫ t in (-R)..R, 1 / ((t : ℂ) + I) = -2 * I * Real.arctan R := by
  have e : ∀ t : ℝ, 1 / ((t : ℂ) + I) = ((t / (1 + t ^ 2) : ℝ) : ℂ) - I * ((1 / (1 + t ^ 2) : ℝ) : ℂ) := by
    intro t
    have h1 : ((t : ℂ) + I) ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this
    have h2 : (1 + (t : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (by positivity : (1 + t ^ 2 : ℝ) ≠ 0)
    push_cast
    field_simp
    ring_nf; rw [Complex.I_sq]; ring
  simp_rw [e]
  have hden : ∀ t : ℝ, (1 + t ^ 2) ≠ 0 := fun t => by positivity
  have hc1 : Continuous fun t : ℝ => t / (1 + t ^ 2) :=
    continuous_id.div (continuous_const.add (continuous_id.pow 2)) hden
  have hc2 : Continuous fun t : ℝ => 1 / (1 + t ^ 2) :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2)) hden
  rw [intervalIntegral.integral_sub (f := fun t : ℝ => ((t / (1 + t ^ 2) : ℝ) : ℂ))
    (g := fun t : ℝ => I * ((1 / (1 + t ^ 2) : ℝ) : ℂ)) ((continuous_ofReal.comp hc1).intervalIntegrable _ _)
    ((continuous_const.mul (continuous_ofReal.comp hc2)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    integral_one_div_one_add_sq]
  have hodd : ∫ t in (-R)..R, t / (1 + t ^ 2) = 0 := by
    have h := intervalIntegral.integral_comp_neg (a := -R) (b := R) (fun t : ℝ => t / (1 + t ^ 2))
    simp only [neg_neg, neg_sq] at h
    rw [show (fun t : ℝ => -t / (1 + t ^ 2)) = fun t => -(t / (1 + t ^ 2)) by funext t; ring,
      intervalIntegral.integral_neg] at h
    linarith
  rw [hodd, Real.arctan_neg]; push_cast; ring

/-- `f = p₊ - p₋` -/
noncomputable def fTr (M : Med) (x : ℝ) (k : ℂ) : ℂ := pz M.q k x - pm M k x

section trace

variable {M : Med} {μ Q : ℝ} (hZ : M.InZ μ Q)
include hZ

lemma pz_diffOn {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    DifferentiableOn ℂ (fun k => pz M.q k x) {z | 0 < z.im} ∧ ContinuousOn (fun k => pz M.q k x) {z | 0 ≤ z.im} := by
  have hψ := differentiable_psi M.qc (UHP.hN hZ) (UHP.hqN hZ) hx
  have hχ := differentiable_chi M.qc (UHP.hN hZ) (UHP.hqN hZ) hx
  have hne : ∀ z : ℂ, 0 ≤ z.im → I * psi M.q z x ≠ 0 := fun z hz =>
    mul_ne_zero I_ne_zero (psi_ne_zero M.qc (UHP.hN hZ) (UHP.hqN hZ) (UHP.hpos hZ) hz hx)
  exact ⟨hχ.differentiableOn.div (hψ.differentiableOn.const_mul I) fun z hz => hne z (le_of_lt hz),
    hχ.continuous.continuousOn.div (hψ.continuous.continuousOn.const_mul I) fun z hz => hne z hz⟩

lemma f_diffOn {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    DifferentiableOn ℂ (fTr M x) {z | 0 < z.im} ∧ ContinuousOn (fTr M x) {z | 0 ≤ z.im} := by
  obtain ⟨h1, h2⟩ := pz_diffOn hZ hx
  obtain ⟨h3, h4⟩ := pz_diffOn hZ.refl (mem_refl hx)
  exact ⟨(h1.sub h3).congr fun z _ => by simp only [fTr, pm, Pi.sub_apply],
    (h2.sub h4).congr fun z _ => by simp only [fTr, pm, Pi.sub_apply]⟩

/-- `f = p₊ - p₋ = c/k + O(k⁻²)`, `c = iq'/(2(1+q))` -/
lemma f_expansion {k : ℂ} (hk : 0 ≤ k.im) (hkK : UHP.K0c μ Q ≤ ‖k‖) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖pz M.q k x - pm M k x - I * M.q1 x / (2 * (1 + M.q x)) / k‖ ≤ 2 * UHP.C3c μ Q / ‖k‖ ^ 2 := by
  have h1 := UHP.pz_expansion hZ hk hkK hx
  have h2 := UHP.pz_expansion hZ.refl hk hkK (mem_refl hx)
  have hq_r : (Med.refl M).q (1 - x) = M.q x := by simp [Med.refl]
  have hq1_r : (Med.refl M).q1 (1 - x) = -M.q1 x := by simp [Med.refl]
  rw [nu_refl, hq_r, hq1_r] at h2
  have hk0 : k ≠ 0 := by
    rintro rfl; simp at hkK; have := le_max_left 1 (2 * RData.C1 (Med.Nbar Q) (UHP.Gc μ Q)); unfold UHP.K0c at hkK
    linarith
  have hq : (1 + (M.q x : ℂ)) ≠ 0 := by
    have : (0:ℝ) < 1 + M.q x := lt_of_lt_of_le hZ.hμ (hZ.lb x)
    exact_mod_cast this.ne'
  have e : pz M.q k x - pm M k x - I * M.q1 x / (2 * (1 + M.q x)) / k =
      (pz M.q k x - ((nu M.q x : ℂ) + I * M.q1 x / (4 * (1 + M.q x) * k))) -
      (pm M k x - ((nu M.q x : ℂ) + I * (-(M.q1 x) : ℝ) / (4 * (1 + M.q x) * k))) := by
    push_cast; field_simp; ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have h2' : ‖pm M k x - ((nu M.q x : ℂ) + I * (-(M.q1 x) : ℝ) / (4 * (1 + M.q x) * k))‖ ≤
      UHP.C3c μ Q / ‖k‖ ^ 2 := h2
  exact (add_le_add h1 h2').trans (le_of_eq (by ring))

lemma f_cont_real {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : Continuous fun t : ℝ => fTr M x t :=
  (f_diffOn hZ hx).2.comp_continuous continuous_ofReal fun t => by simp

/-- `g = f - c/(k+i)` -/
noncomputable def gTr (M : Med) (x : ℝ) (c k : ℂ) : ℂ := fTr M x k - c * (1 / (k + I))

omit hZ in
lemma kI_ne {z : ℂ} (hz : 0 ≤ z.im) : z + I ≠ 0 := fun h => by
  have := congrArg Complex.im h; simp at this; linarith

lemma g_decay {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) {z : ℂ} (hz : 0 ≤ z.im) (hzK : max (UHP.K0c μ Q) 2 ≤ ‖z‖) :
    ‖gTr M x (I * M.q1 x / (2 * (1 + M.q x))) z‖ ≤
      (2 * UHP.C3c μ Q + 2 * ‖I * M.q1 x / (2 * (1 + M.q x))‖) / ‖z‖ ^ 2 := by
  set c : ℂ := I * M.q1 x / (2 * (1 + M.q x)) with hc
  have hz2 : 2 ≤ ‖z‖ := (le_max_right _ _).trans hzK
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz2; linarith
  have hzp : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hf := f_expansion hZ hz ((le_max_left _ _).trans hzK) hx
  have hzI : ‖z‖ / 2 ≤ ‖z + I‖ := by
    have := norm_sub_norm_le z (-I); rw [sub_neg_eq_add, norm_neg, Complex.norm_I] at this; linarith
  have hzI0 := kI_ne hz
  have e : gTr M x c z = (fTr M x z - c / z) + c * I / (z * (z + I)) := by
    simp only [gTr]; field_simp; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h2 : ‖c * I / (z * (z + I))‖ ≤ 2 * ‖c‖ / ‖z‖ ^ 2 := by
    have hpos : 0 < ‖z + I‖ := by linarith
    rw [norm_div, norm_mul, norm_mul, Complex.norm_I, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    have : ‖z‖ ^ 2 ≤ 2 * (‖z‖ * ‖z + I‖) := by nlinarith
    nlinarith [norm_nonneg c]
  have h1 : ‖fTr M x z - c / z‖ ≤ 2 * UHP.C3c μ Q / ‖z‖ ^ 2 := hf
  calc _ ≤ 2 * UHP.C3c μ Q / ‖z‖ ^ 2 + 2 * ‖c‖ / ‖z‖ ^ 2 := add_le_add h1 h2
    _ = _ := by ring

omit hZ in
lemma tendsto_int_g {g : ℂ → ℂ} (hgd : DifferentiableOn ℂ g {z | 0 < z.im})
    (hgc : ContinuousOn g {z | 0 ≤ z.im}) {C K : ℝ} (hK : 1 ≤ K)
    (hb : ∀ z : ℂ, 0 ≤ z.im → K ≤ ‖z‖ → ‖g z‖ ≤ C / ‖z‖ ^ 2) :
    Tendsto (fun R : ℝ => ∫ t in (-R)..R, g t) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := 4 * C)).div_atTop tendsto_id)
  filter_upwards [eventually_ge_atTop K] with R hR
  exact int_real_le_of_decay hgd hgc hK hb hR

omit hZ in
lemma tendsto_arctan_term (c : ℂ) : Tendsto (fun R : ℝ => c * (-2 * I * (Real.arctan R : ℂ))) atTop
    (𝓝 (c * (-2 * I * ((π / 2 : ℝ) : ℂ)))) := by
  have h0 : Tendsto Real.arctan atTop (𝓝 (π / 2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have h1 : Tendsto (fun R : ℝ => ((Real.arctan R : ℝ) : ℂ)) atTop (𝓝 ((π / 2 : ℝ) : ℂ)) :=
    (continuous_ofReal.tendsto (π / 2)).comp h0
  exact (h1.const_mul (-2 * I)).const_mul c

omit hZ in
lemma cont_inv_I (c : ℂ) : Continuous fun t : ℝ => c * (1 / ((t : ℂ) + I)) := by
  have hdI : ∀ t : ℝ, (t : ℂ) + I ≠ 0 := fun t => kI_ne (by simp)
  exact continuous_const.mul (continuous_const.div (continuous_ofReal.add continuous_const) hdI)

/-- the full trace formula: `∫_{-R}^{R} (p₊ - p₋) → π q'/(2(1+q))` -/
theorem trace_limit {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    Tendsto (fun R : ℝ => ∫ t in (-R)..R, fTr M x t) atTop
      (𝓝 ((π * M.q1 x / (2 * (1 + M.q x)) : ℝ) : ℂ)) := by
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = I * M.q1 x / (2 * (1 + M.q x)) := ⟨_, rfl⟩
  obtain ⟨hfd, hfc⟩ := f_diffOn hZ hx
  have h2d : DifferentiableOn ℂ (fun k : ℂ => c * (1 / (k + I))) {z | 0 < z.im} :=
    (differentiableOn_const c).mul ((differentiableOn_const (1:ℂ)).div
      ((differentiableOn_id (s := {z : ℂ | 0 < z.im})).add_const I) fun z hz => kI_ne (le_of_lt hz))
  have h2c : ContinuousOn (fun k : ℂ => c * (1 / (k + I))) {z | 0 ≤ z.im} :=
    continuousOn_const.mul (continuousOn_const.div (continuousOn_id.add continuousOn_const)
      fun z hz => kI_ne hz)
  have hgd : DifferentiableOn ℂ (gTr M x c) {z | 0 < z.im} :=
    (hfd.sub h2d).congr fun z _ => by simp only [gTr, Pi.sub_apply]
  have hgc : ContinuousOn (gTr M x c) {z | 0 ≤ z.im} :=
    (hfc.sub h2c).congr fun z _ => by simp only [gTr, Pi.sub_apply]
  have hK'1 : (1:ℝ) ≤ max (UHP.K0c μ Q) 2 := le_max_of_le_right (by norm_num)
  have hfr := f_cont_real hZ hx
  have hir := cont_inv_I c
  have hgr : Continuous fun t : ℝ => gTr M x c t :=
    (hfr.sub hir).congr fun t => by simp only [gTr, Pi.sub_apply]
  have hsplit : ∀ R : ℝ, ∫ t in (-R)..R, fTr M x t =
      (∫ t in (-R)..R, gTr M x c t) + c * (-2 * I * Real.arctan R) := by
    intro R
    rw [← int_inv_add_I R, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (f := fun t : ℝ => gTr M x c t)
        (g := fun t : ℝ => c * (1 / ((t : ℂ) + I))) (hgr.intervalIntegrable _ _) (hir.intervalIntegrable _ _)]
    congr 1; funext t; simp only [gTr]; ring
  have hgb : ∀ z : ℂ, 0 ≤ z.im → max (UHP.K0c μ Q) 2 ≤ ‖z‖ →
      ‖gTr M x c z‖ ≤ (2 * UHP.C3c μ Q + 2 * ‖c‖) / ‖z‖ ^ 2 := fun z hz hzK => by
    rw [hc]; exact g_decay hZ hx hz hzK
  have hg0 : Tendsto (fun R : ℝ => ∫ t in (-R)..R, gTr M x c t) atTop (𝓝 0) :=
    tendsto_int_g hgd hgc hK'1 hgb
  have hat := tendsto_arctan_term c
  have := hg0.add hat
  rw [zero_add] at this
  refine (this.congr fun R => (hsplit R).symm).trans (le_of_eq ?_)
  congr 1
  rw [hc]
  have hq1 : (1 + (M.q x : ℂ)) ≠ 0 := by
    have : (0:ℝ) < 1 + M.q x := lt_of_lt_of_le hZ.hμ (hZ.lb x)
    exact_mod_cast this.ne'
  push_cast
  field_simp
  ring_nf; rw [Complex.I_sq]; ring

lemma fTr_neg (t : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    fTr M x (-(t : ℂ)) = conj (pz M.q t x) - conj (pm M t x) := by
  simp only [fTr, pm]
  rw [pz_neg M.qc (UHP.hN hZ) (UHP.hqN hZ) t hx,
    pz_neg (Med.refl M).qc (UHP.hN hZ.refl) (UHP.hqN hZ.refl) t (mem_refl hx)]

omit hZ in
/-- `∫ₐᴿ t⁻² ≤ a⁻¹` -/
lemma int_inv_sq_le {a R : ℝ} (ha : 0 < a) (haR : a ≤ R) : ∫ t in a..R, (t ^ 2)⁻¹ ≤ 1 / a := by
  have h := integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => -t⁻¹) (f' := fun t => (t ^ 2)⁻¹)
    (fun t ht => by
      rw [uIcc_of_le haR] at ht
      have ht0 : t ≠ 0 := (lt_of_lt_of_le ha ht.1).ne'
      exact ((hasDerivAt_inv ht0).neg).congr_deriv (neg_neg _))
    (ContinuousOn.intervalIntegrable (fun t ht => by
      rw [uIcc_of_le haR] at ht
      exact ((continuous_pow 2).continuousAt.inv₀ (pow_ne_zero 2 (lt_of_lt_of_le ha ht.1).ne')).continuousWithinAt))
  rw [h]
  have : 0 < R := lt_of_lt_of_le ha haR
  have : 0 < R⁻¹ := inv_pos.2 this
  simp only [one_div]; linarith

variable {K : ℝ} {m : ℕ} (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
include hq hK

/-- **the truncated trace formula**: `|q'/(1+q) - (2/π)∫_{-a}^{a}(p₊ - p₋)| ≤ (4/π) c a^{1-m}` -/
theorem trace_trunc (hm : 2 ≤ m) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) {a : ℝ} (ha : 1 ≤ a) :
    ‖((M.q1 x / (1 + M.q x) : ℝ) : ℂ) - 2 / π * ∫ t in (-a)..a, fTr M x t‖ ≤
      4 / π * Decay.Cdec μ Q K m / a ^ (m - 1) := by
  have ha0 : 0 < a := by linarith
  set F : ℝ → ℂ := fun R => ∫ t in (-R)..R, fTr M x t
  set L : ℂ := ((π * M.q1 x / (2 * (1 + M.q x)) : ℝ) : ℂ)
  have hfr := f_cont_real hZ hx
  set C := Decay.Cdec μ Q K m
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (Decay.chen_d hZ hq hK (by omega) (k := 1) (by simp) hx)
    simpa using this
  -- the tail
  have htail : ∀ R, a ≤ R → ‖F R - F a‖ ≤ 2 * C / a ^ (m - 1) := by
    intro R haR
    have hint : ∀ u v : ℝ, IntervalIntegrable (fun t : ℝ => fTr M x t) volume u v :=
      fun u v => hfr.intervalIntegrable u v
    have e1 : F R - F a = ∫ t in a..R, (fTr M x t + fTr M x (-(t : ℂ))) := by
      simp only [F]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-R) (-a)) (hint (-a) R),
        ← intervalIntegral.integral_add_adjacent_intervals (hint (-a) a) (hint a R)]
      have hneg : ∫ t in (-R)..(-a), fTr M x t = ∫ t in a..R, fTr M x (-(t : ℂ)) := by
        have := intervalIntegral.integral_comp_neg (a := a) (b := R) (fun t : ℝ => fTr M x t)
        simp only [Complex.ofReal_neg] at this; rw [this]
      have hnc : Continuous fun t : ℝ => fTr M x (-(t : ℂ)) :=
        (f_diffOn hZ hx).2.comp_continuous continuous_ofReal.neg fun t => by simp
      rw [hneg, intervalIntegral.integral_add (hint a R) (hnc.intervalIntegrable _ _)]
      ring
    rw [e1]
    have hb : ∀ t ∈ Ioc a R, ‖fTr M x t + fTr M x (-(t : ℂ))‖ ≤ 2 * C * (a ^ (m - 2))⁻¹ * (t ^ 2)⁻¹ := by
      intro t ht
      have ht1 : 1 ≤ |t| := by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1]
      have htp : 0 < t := by linarith [ht.1]
      have hd := Decay.chen_d hZ hq hK (by omega) ht1 hx
      rw [fTr_neg hZ t hx]
      have e : fTr M x t + (conj (pz M.q t x) - conj (pm M t x)) =
          (conj (pz M.q t x) - pm M t x) + conj (conj (pz M.q t x) - pm M t x) := by
        simp only [fTr, map_sub, Complex.conj_conj]; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_conj, abs_of_pos htp] at *
      have hpow : a ^ (m - 2) * t ^ 2 ≤ t ^ m := by
        have h1 : a ^ (m - 2) ≤ t ^ (m - 2) := pow_le_pow_left₀ ha0.le ht.1.le _
        calc a ^ (m - 2) * t ^ 2 ≤ t ^ (m - 2) * t ^ 2 := by gcongr
          _ = t ^ m := by rw [← pow_add]; congr 1; omega
      have : C / t ^ m ≤ C * (a ^ (m - 2))⁻¹ * (t ^ 2)⁻¹ := by
        rw [mul_assoc, ← mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow) hC
      linarith
    have hcont : ContinuousOn (fun t : ℝ => 2 * C * (a ^ (m - 2))⁻¹ * (t ^ 2)⁻¹) (uIcc a R) := by
      rw [uIcc_of_le haR]
      exact continuousOn_const.mul ((continuous_pow 2).continuousOn.inv₀ fun t ht =>
        pow_ne_zero 2 (lt_of_lt_of_le ha0 ht.1).ne')
    refine (intervalIntegral.norm_integral_le_of_norm_le haR
      (Filter.Eventually.of_forall fun t ht => hb t ht) hcont.intervalIntegrable).trans ?_
    rw [intervalIntegral.integral_const_mul]
    have h1 := int_inv_sq_le ha0 haR
    have hcoef : 0 ≤ 2 * C * (a ^ (m - 2))⁻¹ := by positivity
    calc 2 * C * (a ^ (m - 2))⁻¹ * ∫ t in a..R, (t ^ 2)⁻¹ ≤ 2 * C * (a ^ (m - 2))⁻¹ * (1 / a) :=
          mul_le_mul_of_nonneg_left h1 hcoef
      _ = 2 * C / a ^ (m - 1) := by
          rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]; field_simp
  have hlim := ((trace_limit hZ hx).sub_const (F a)).norm
  have hle : ‖L - F a‖ ≤ 2 * C / a ^ (m - 1) :=
    le_of_tendsto hlim (Filter.eventually_atTop.2 ⟨a, fun R hR => htail R hR⟩)
  have e : ((M.q1 x / (1 + M.q x) : ℝ) : ℂ) - 2 / π * F a = 2 / π * (L - F a) := by
    simp only [L]; push_cast
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  rw [e, norm_mul]
  have hπ : ‖(2 / π : ℂ)‖ = 2 / π := by
    rw [norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hπ]
  calc 2 / π * ‖L - F a‖ ≤ 2 / π * (2 * C / a ^ (m - 1)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 4 / π * C / a ^ (m - 1) := by ring

end trace

end PaperVerify.Chen
