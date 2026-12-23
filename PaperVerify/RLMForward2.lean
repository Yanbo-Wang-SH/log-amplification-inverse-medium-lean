import PaperVerify.RLMForward

/-! # paper2: impedance, Riccati equation, lem:Rexact and lem:lin for the Jost solution

`p = φ₊'/(ikφ₊)` satisfies `p' = ik(1+q) - ik p²`, `p = 1` at `x = 1`. For two media `q`, `q̃ = q + h`
with `u = p̃ - p`: `(φ₊φ̃₊ u)' = ik h φ₊φ̃₊`, hence `u(x) = -ik ∫_x^1 h φ₊φ̃₊/(φ₊φ̃₊)(x)`, and with
`𝓔 = (φ₊/φ₊(0))²`, `DF(q)h = -ik ∫₀¹ h 𝓔`:
`F(q+h) - F(q) - DF(q)h = ik ∫₀¹ u² 𝓔` (lem:Rexact (c)), giving the bounds of lem:lin. -/

open MeasureTheory Set Filter Topology intervalIntegral Complex

namespace PaperVerify.RLM

/-- the impedance `p = φ₊'/(ikφ₊)` -/
noncomputable def imp (q : ℝ → ℝ) (k x : ℝ) : ℂ := jost' q k x / (I * k * jost q k x)

/-- the data `F(q)(k) = p(0,k)` -/
noncomputable def Fdat (q : ℝ → ℝ) (k : ℝ) : ℂ := imp q k 0

/-- `𝓔(x) = (φ₊(x)/φ₊(0))²` -/
noncomputable def Ef (q : ℝ → ℝ) (k x : ℝ) : ℂ := (jost q k x / jost q k 0) ^ 2

/-- the linearized data `DF(q)h(k) = -ik ∫₀¹ h 𝓔` -/
noncomputable def DF (q h : ℝ → ℝ) (k : ℝ) : ℂ := -(I * k) * ∫ t in (0:ℝ)..1, (h t : ℂ) * Ef q k t

section single

variable {q q' : ℝ → ℝ} {μ0 : ℝ} (hμ0 : 0 < μ0) (hqd : ∀ x, HasDerivAt q (q' x) x)
  (hq'c : Continuous q') (hq0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → q t = 0) (hμ : ∀ x, μ0 ≤ 1 + q x)
include hμ0 hqd hq'c hq0 hμ

lemma jost_ne_zero {k : ℝ} (hk : k ≠ 0) (x : ℝ) : jost q k x ≠ 0 := by
  intro h0
  have := jost_flux hμ0 hqd hq'c hq0 hμ k x
  rw [h0] at this; simp at this; exact hk this.symm

lemma jost'_eq {k : ℝ} (hk : k ≠ 0) (x : ℝ) : jost' q k x = I * k * imp q k x * jost q k x := by
  have h1 := jost_ne_zero hμ0 hqd hq'c hq0 hμ hk x
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  simp only [imp]; field_simp

/-- **Riccati** `p' = ik(1+q) - ik p²` -/
theorem hasDerivAt_imp {k : ℝ} (hk : k ≠ 0) (x : ℝ) :
    HasDerivAt (imp q k) (I * k * (1 + q x) - I * k * imp q k x ^ 2) x := by
  have hc := hq_cont hμ0 hqd hq'c hq0 hμ
  have h1 := jost_ne_zero hμ0 hqd hq'c hq0 hμ hk x
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hd := (hasDerivAt_jost' (k := k) hc hq0 x).div ((hasDerivAt_jost (k := k) hc hq0 x).const_mul (I * k))
    (mul_ne_zero (mul_ne_zero I_ne_zero hk') h1)
  refine hd.congr_deriv ?_
  simp only [imp]
  field_simp
  push_cast
  ring_nf
  rw [I_sq]; ring

lemma imp_one {k : ℝ} (hk : k ≠ 0) : imp q k 1 = 1 := by
  have hc := hq_cont hμ0 hqd hq'c hq0 hμ
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  simp only [imp]
  rw [jost'_one, jost_of_ge hc hq0 le_rfl]
  push_cast
  field_simp

lemma continuous_imp {k : ℝ} (hk : k ≠ 0) : Continuous (imp q k) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_imp hμ0 hqd hq'c hq0 hμ hk x).continuousAt

lemma hasDerivAt_Ef {k : ℝ} (hk : k ≠ 0) (x : ℝ) :
    HasDerivAt (Ef q k) (2 * (I * k) * imp q k x * Ef q k x) x := by
  have hc := hq_cont hμ0 hqd hq'c hq0 hμ
  have h0 := jost_ne_zero hμ0 hqd hq'c hq0 hμ hk 0
  have h1 := jost_ne_zero hμ0 hqd hq'c hq0 hμ hk x
  have hd := ((hasDerivAt_jost (k := k) hc hq0 x).div_const (jost q k 0)).pow 2
  refine hd.congr_deriv ?_
  simp only [Ef, Nat.cast_ofNat]
  rw [jost'_eq hμ0 hqd hq'c hq0 hμ hk x]
  norm_num
  ring

lemma Ef_zero {k : ℝ} (hk : k ≠ 0) : Ef q k 0 = 1 := by
  have h0 := jost_ne_zero hμ0 hqd hq'c hq0 hμ hk 0
  simp [Ef, div_self h0]

end single

section two

variable {q q' r r' : ℝ → ℝ} {μ0 : ℝ} (hμ0 : 0 < μ0)
  (hqd : ∀ x, HasDerivAt q (q' x) x) (hq'c : Continuous q') (hq0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → q t = 0)
  (hμ : ∀ x, μ0 ≤ 1 + q x)
  (hrd : ∀ x, HasDerivAt r (r' x) x) (hr'c : Continuous r') (hr0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → r t = 0)
  (hμr : ∀ x, μ0 ≤ 1 + r x)
include hμ0 hqd hq'c hq0 hμ hrd hr'c hr0 hμr

/-- `u = p̃ - p` (here `q̃ = r`) -/
noncomputable def udiff (q r : ℝ → ℝ) (k x : ℝ) : ℂ := imp r k x - imp q k x

omit hμ0 hqd hq'c hq0 hμ hrd hr'c hr0 hμr in
lemma udiff_def (k x : ℝ) : udiff q r k x = imp r k x - imp q k x := rfl

lemma hasDerivAt_udiff {k : ℝ} (hk : k ≠ 0) (x : ℝ) :
    HasDerivAt (udiff q r k) (I * k * ((r x - q x : ℝ) : ℂ) -
      I * k * (udiff q r k x + 2 * imp q k x) * udiff q r k x) x := by
  have h := (hasDerivAt_imp hμ0 hrd hr'c hr0 hμr hk x).sub (hasDerivAt_imp hμ0 hqd hq'c hq0 hμ hk x)
  refine h.congr_deriv ?_
  simp only [udiff]; push_cast; ring

/-- **lem:Rexact (c)**: `F(q̃) - F(q) - DF(q)(q̃-q) = ik ∫₀¹ u² 𝓔` -/
theorem rexact {k : ℝ} (hk : k ≠ 0) :
    Fdat r k - Fdat q k - DF q (fun t => r t - q t) k =
      I * k * ∫ t in (0:ℝ)..1, udiff q r k t ^ 2 * Ef q k t := by
  have hEd := hasDerivAt_Ef hμ0 hqd hq'c hq0 hμ hk
  have hud := hasDerivAt_udiff hμ0 hqd hq'c hq0 hμ hrd hr'c hr0 hμr hk
  have hd : ∀ x, HasDerivAt (fun x => Ef q k x * udiff q r k x)
      (I * k * (((r x - q x : ℝ) : ℂ) * Ef q k x) - I * k * (udiff q r k x ^ 2 * Ef q k x)) x := by
    intro x
    exact ((hEd x).mul (hud x)).congr_deriv (by ring)
  have hEc : Continuous (Ef q k) := continuous_iff_continuousAt.2 fun x => (hEd x).continuousAt
  have huc : Continuous (udiff q r k) := continuous_iff_continuousAt.2 fun x => (hud x).continuousAt
  have hrq : Continuous fun x => ((r x - q x : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((hq_cont hμ0 hrd hr'c hr0 hμr).sub (hq_cont hμ0 hqd hq'c hq0 hμ))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun x _ => hd x)
    ((continuous_const.mul (hrq.mul hEc)).sub (continuous_const.mul ((huc.pow 2).mul hEc))
      |>.intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hftc
  · have hu1 : udiff q r k 1 = 0 := by
      simp only [udiff, imp_one hμ0 hrd hr'c hr0 hμr hk, imp_one hμ0 hqd hq'c hq0 hμ hk, sub_self]
    rw [hu1, Ef_zero hμ0 hqd hq'c hq0 hμ hk, mul_zero, one_mul, zero_sub] at hftc
    simp only [Fdat, DF]
    have e : imp r k 0 - imp q k 0 = udiff q r k 0 := rfl
    rw [e]
    push_cast at hftc ⊢
    linear_combination hftc
  · exact (continuous_const.mul (hrq.mul hEc)).intervalIntegrable _ _
  · exact (continuous_const.mul ((huc.pow 2).mul hEc)).intervalIntegrable _ _

/-- the integral representation `φφ̃ u (x) = -ik ∫_x^1 h φφ̃` -/
theorem udiff_repr {k : ℝ} (hk : k ≠ 0) (x : ℝ) :
    jost q k x * jost r k x * udiff q r k x =
      -(I * k) * ∫ t in x..1, ((r t - q t : ℝ) : ℂ) * (jost q k t * jost r k t) := by
  have hcq := hq_cont hμ0 hqd hq'c hq0 hμ
  have hcr := hq_cont hμ0 hrd hr'c hr0 hμr
  have hud := hasDerivAt_udiff hμ0 hqd hq'c hq0 hμ hrd hr'c hr0 hμr hk
  have hd : ∀ y, HasDerivAt (fun y => jost q k y * jost r k y * udiff q r k y)
      (I * k * (((r y - q y : ℝ) : ℂ) * (jost q k y * jost r k y))) y := by
    intro y
    have h := (((hasDerivAt_jost (k := k) hcq hq0 y).mul (hasDerivAt_jost (k := k) hcr hr0 y))).mul (hud y)
    refine h.congr_deriv ?_
    rw [jost'_eq hμ0 hqd hq'c hq0 hμ hk y, jost'_eq hμ0 hrd hr'c hr0 hμr hk y]
    simp only [udiff, Pi.mul_apply]; ring
  have hc : Continuous fun y => I * k * (((r y - q y : ℝ) : ℂ) * (jost q k y * jost r k y)) :=
    continuous_const.mul ((Complex.continuous_ofReal.comp (hcr.sub hcq)).mul
      ((continuous_jost hcq hq0).mul (continuous_jost hcr hr0)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x) (b := 1) (fun y _ => hd y)
    (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hftc
  have hu1 : udiff q r k 1 = 0 := by
    simp only [udiff, imp_one hμ0 hrd hr'c hr0 hμr hk, imp_one hμ0 hqd hq'c hq0 hμ hk, sub_self]
  rw [hu1, mul_zero, zero_sub] at hftc
  linear_combination hftc

end two

section bounds

variable {q q' : ℝ → ℝ} {μ0 B : ℝ} (hμ0 : 0 < μ0) (hqd : ∀ x, HasDerivAt q (q' x) x)
  (hq'c : Continuous q') (hq0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → q t = 0) (hμ : ∀ x, μ0 ≤ 1 + q x)
  (hB : ∫ s in (0:ℝ)..1, 2 * |nu' q q' s| / nu q s ≤ B)
include hμ0 hqd hq'c hq0 hμ hB

/-- `|𝓔| ≤ ρ := (2e^B)²/μ₀` on `[0,1]` -/
lemma norm_Ef_le {k : ℝ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖Ef q k x‖ ≤ (2 * Real.exp B) ^ 2 / μ0 := by
  obtain ⟨-, hA, -⟩ := lem_basic hμ0 hqd hq'c hq0 hμ hB hk hx
  obtain ⟨-, -, ha⟩ := lem_basic hμ0 hqd hq'c hq0 hμ hB hk (x := 0) ⟨le_rfl, zero_le_one⟩
  have hE : 0 < 2 * Real.exp B := by positivity
  have hs := Real.sqrt_pos.2 hE
  have h0 : 0 < ‖jost q k 0‖ := lt_of_lt_of_le (by positivity) ha
  rw [Ef, norm_pow, norm_div, div_pow]
  rw [div_le_iff₀ (by positivity)]
  have h1 : ‖jost q k x‖ ^ 2 ≤ 2 * Real.exp B / μ0 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hA 2
    rwa [Real.sq_sqrt (by positivity)] at this
  have h2 : 1 / (2 * Real.exp B) ≤ ‖jost q k 0‖ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) ha 2
    rwa [div_pow, Real.sq_sqrt hE.le, one_pow] at this
  calc ‖jost q k x‖ ^ 2 ≤ 2 * Real.exp B / μ0 := h1
    _ = (2 * Real.exp B) ^ 2 / μ0 * (1 / (2 * Real.exp B)) := by field_simp
    _ ≤ (2 * Real.exp B) ^ 2 / μ0 * ‖jost q k 0‖ ^ 2 := by gcongr

/-- `|DF(q)h(k)| ≤ |k| ρ ‖h‖_{L¹}` -/
theorem norm_DF_le {h : ℝ → ℝ} (hh : Continuous h) {k : ℝ} (hk : k ≠ 0) :
    ‖DF q h k‖ ≤ |k| * ((2 * Real.exp B) ^ 2 / μ0) * ∫ t in (0:ℝ)..1, |h t| := by
  have hEd := hasDerivAt_Ef hμ0 hqd hq'c hq0 hμ hk
  rw [DF, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_assoc]
  gcongr
  calc ‖∫ t in (0:ℝ)..1, (h t : ℂ) * Ef q k t‖
      ≤ ∫ t in (0:ℝ)..1, |h t| * ((2 * Real.exp B) ^ 2 / μ0) :=
        intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          (Eventually.of_forall fun t ht => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (norm_Ef_le hμ0 hqd hq'c hq0 hμ hB hk ⟨ht.1.le, ht.2⟩)
              (abs_nonneg _))
          ((hh.abs.mul continuous_const).intervalIntegrable _ _)
    _ = (2 * Real.exp B) ^ 2 / μ0 * ∫ t in (0:ℝ)..1, |h t| := by
        rw [intervalIntegral.integral_mul_const]; ring

end bounds

section remainder

variable {q q' r r' : ℝ → ℝ} {μ0 B : ℝ} (hμ0 : 0 < μ0)
  (hqd : ∀ x, HasDerivAt q (q' x) x) (hq'c : Continuous q') (hq0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → q t = 0)
  (hμ : ∀ x, μ0 ≤ 1 + q x) (hB : ∫ s in (0:ℝ)..1, 2 * |nu' q q' s| / nu q s ≤ B)
  (hrd : ∀ x, HasDerivAt r (r' x) x) (hr'c : Continuous r') (hr0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → r t = 0)
  (hμr : ∀ x, μ0 ≤ 1 + r x) (hBr : ∫ s in (0:ℝ)..1, 2 * |nu' r r' s| / nu r s ≤ B)
include hμ0 hqd hq'c hq0 hμ hB hrd hr'c hr0 hμr hBr

/-- `|u(x)| ≤ |k| ρ ‖q̃ - q‖_{L¹}` on `[0,1]` -/
theorem norm_udiff_le {k : ℝ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖udiff q r k x‖ ≤ |k| * ((2 * Real.exp B) ^ 2 / μ0) * ∫ t in (0:ℝ)..1, |r t - q t| := by
  have hcq := hq_cont hμ0 hqd hq'c hq0 hμ
  have hcr := hq_cont hμ0 hrd hr'c hr0 hμr
  set cE := 2 * Real.exp B
  have hE : 0 < cE := by positivity
  set A := Real.sqrt (cE / μ0)
  have hA2 : A ^ 2 = cE / μ0 := Real.sq_sqrt (by positivity)
  have hbq := fun y (hy : y ∈ Icc (0:ℝ) 1) => lem_basic hμ0 hqd hq'c hq0 hμ hB hk hy
  have hbr := fun y (hy : y ∈ Icc (0:ℝ) 1) => lem_basic hμ0 hrd hr'c hr0 hμr hBr hk hy
  have hrep := udiff_repr hμ0 hqd hq'c hq0 hμ hrd hr'c hr0 hμr hk x
  -- lower bound for `|φφ̃(x)|`
  have hlow : 1 / cE ≤ ‖jost q k x * jost r k x‖ := by
    rw [norm_mul]
    have h1 := (hbq x hx).2.2
    have h2 := (hbr x hx).2.2
    have hs := Real.sqrt_pos.2 hE
    calc 1 / cE = (1 / Real.sqrt cE) * (1 / Real.sqrt cE) := by
          rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hE.le]
      _ ≤ _ := mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
  -- upper bound for the integral
  have hint : ‖∫ t in x..1, ((r t - q t : ℝ) : ℂ) * (jost q k t * jost r k t)‖ ≤
      A ^ 2 * ∫ t in (0:ℝ)..1, |r t - q t| := by
    calc _ ≤ ∫ t in x..1, |r t - q t| * A ^ 2 :=
          intervalIntegral.norm_integral_le_of_norm_le hx.2
            (Eventually.of_forall fun t ht => by
              have ht' : t ∈ Icc (0:ℝ) 1 := ⟨hx.1.trans ht.1.le, ht.2⟩
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, sq]
              exact mul_le_mul_of_nonneg_left (mul_le_mul (hbq t ht').2.1 (hbr t ht').2.1
                (norm_nonneg _) (Real.sqrt_nonneg _)) (abs_nonneg _))
            (((hcr.sub hcq).abs.mul continuous_const).intervalIntegrable _ _)
      _ = A ^ 2 * ∫ t in x..1, |r t - q t| := by rw [intervalIntegral.integral_mul_const]; ring
      _ ≤ A ^ 2 * ∫ t in (0:ℝ)..1, |r t - q t| := by
          gcongr
          exact intervalIntegral.integral_mono_interval hx.1 hx.2 le_rfl
            (Eventually.of_forall fun _ => abs_nonneg _) ((hcr.sub hcq).abs.intervalIntegrable _ _)
  have hL : 0 ≤ ∫ t in (0:ℝ)..1, |r t - q t| :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _
  have key : ‖jost q k x * jost r k x‖ * ‖udiff q r k x‖ ≤ |k| * (A ^ 2 * ∫ t in (0:ℝ)..1, |r t - q t|) := by
    rw [← norm_mul, hrep, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    gcongr
  have hu0 : 0 ≤ ‖udiff q r k x‖ := norm_nonneg _
  have : (1 / cE) * ‖udiff q r k x‖ ≤ |k| * (A ^ 2 * ∫ t in (0:ℝ)..1, |r t - q t|) :=
    (mul_le_mul_of_nonneg_right hlow hu0).trans key
  rw [hA2] at this
  have e : |k| * (cE ^ 2 / μ0) * ∫ t in (0:ℝ)..1, |r t - q t| =
      cE * (|k| * (cE / μ0 * ∫ t in (0:ℝ)..1, |r t - q t|)) := by
    field_simp
  rw [e]
  have h' := mul_le_mul_of_nonneg_left this hE.le
  rwa [← mul_assoc, mul_one_div_cancel hE.ne', one_mul] at h'

/-- **lem:lin** (remainder bound): `|F(q̃) - F(q) - DF(q)(q̃-q)| ≤ |k|³ ρ³ ‖q̃-q‖²_{L¹}` -/
theorem norm_rem_le {k : ℝ} (hk : k ≠ 0) :
    ‖Fdat r k - Fdat q k - DF q (fun t => r t - q t) k‖ ≤
      |k| ^ 3 * ((2 * Real.exp B) ^ 2 / μ0) ^ 3 * (∫ t in (0:ℝ)..1, |r t - q t|) ^ 2 := by
  rw [rexact hμ0 hqd hq'c hq0 hμ hrd hr'c hr0 hμr hk]
  set ρ := (2 * Real.exp B) ^ 2 / μ0
  set L := ∫ t in (0:ℝ)..1, |r t - q t|
  have hρ : 0 ≤ ρ := by positivity
  have hEd := hasDerivAt_Ef hμ0 hqd hq'c hq0 hμ hk
  have hud := hasDerivAt_udiff hμ0 hqd hq'c hq0 hμ hrd hr'c hr0 hμr hk
  have hEc : Continuous (Ef q k) := continuous_iff_continuousAt.2 fun x => (hEd x).continuousAt
  have huc : Continuous (udiff q r k) := continuous_iff_continuousAt.2 fun x => (hud x).continuousAt
  have hbound : ∀ t ∈ Ioc (0:ℝ) 1, ‖udiff q r k t ^ 2 * Ef q k t‖ ≤ (|k| * ρ * L) ^ 2 * ρ := by
    intro t ht
    rw [norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _)
      (norm_udiff_le hμ0 hqd hq'c hq0 hμ hB hrd hr'c hr0 hμr hBr hk ⟨ht.1.le, ht.2⟩) 2)
      (norm_Ef_le hμ0 hqd hq'c hq0 hμ hB hk ⟨ht.1.le, ht.2⟩) (norm_nonneg _) (by positivity)
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |k| * ‖∫ t in (0:ℝ)..1, udiff q r k t ^ 2 * Ef q k t‖
      ≤ |k| * ((|k| * ρ * L) ^ 2 * ρ) := by
        gcongr
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (|k| * ρ * L) ^ 2 * ρ)
          fun t ht => ?_).trans (by simp)
        rw [uIoc_of_le zero_le_one] at ht
        exact hbound t ht
    _ = |k| ^ 3 * ρ ^ 3 * L ^ 2 := by ring

end remainder

end PaperVerify.RLM
