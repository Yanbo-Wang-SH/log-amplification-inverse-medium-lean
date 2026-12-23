import PaperVerify.BaoLower
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Integral

/-!
# Bao paper, §3.3: Lipschitz stability in `L^p` between true media

* `pl_uhp`: Phragmén–Lindelöf in the upper half plane (bounded, analytic, `≤ η` on `ℝ` ⇒ `≤ η`).
* Lemma 3.10 (`gbound`): `|γ| ≤ η`, `γ = (d - d̃)/(d + d̃)`.
* Lemma 3.11 (`ell_bound`): `|ℓ(ε)| ≤ 4η` via Cauchy's theorem on the half annulus, written in the
  coordinates `k = e^w` (a rectangle).
* Theorem 3.12 (`thm_Lp`).

Lemma 3.9 (analyticity of the data, Chen) enters as hypotheses.
-/

open MeasureTheory Set Filter Topology Complex intervalIntegral
open scoped Real

namespace PaperVerify.Bao

/-- Phragmén–Lindelöf in the closed upper half plane -/
theorem pl_uhp {γ : ℂ → ℂ} {η : ℝ} (hd : DifferentiableOn ℂ γ {z | 0 < z.im})
    (hc : ContinuousOn γ {z | 0 ≤ z.im}) (hbd : ∃ C, ∀ z : ℂ, 0 ≤ z.im → ‖γ z‖ ≤ C)
    (hreal : ∀ x : ℝ, ‖γ x‖ ≤ η) : ∀ z : ℂ, 0 ≤ z.im → ‖γ z‖ ≤ η := by
  obtain ⟨C, hC⟩ := hbd
  set g : ℂ → ℂ := fun z => γ (I * z)
  have hmul : ∀ z : ℂ, (I * z).im = z.re := fun z => by simp
  have hdc : DiffContOnCl ℂ g {z | 0 < z.re} := by
    refine ⟨?_, ?_⟩
    · exact hd.comp (differentiableOn_id.const_mul I) fun z hz => by
        show 0 < (I * z).im; rw [hmul]; exact hz
    · rw [Complex.closure_setOf_lt_re]
      exact hc.comp (continuous_const.mul continuous_id).continuousOn fun z hz => by
        show 0 ≤ (I * z).im; rw [hmul]; exact hz
  have hexp : ∃ c < (2:ℝ), ∃ B, g =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | 0 < z.re}]
      fun z => Real.exp (B * ‖z‖ ^ c) := by
    refine ⟨1, one_lt_two, 0, Asymptotics.IsBigO.of_bound C ?_⟩
    refine Filter.eventually_inf_principal.2 (Eventually.of_forall fun z hz => ?_)
    simp only [zero_mul, Real.exp_zero, norm_one, mul_one]
    exact hC _ (by rw [hmul]; exact le_of_lt hz)
  have hre : IsBoundedUnder (· ≤ ·) atTop fun x : ℝ => ‖g x‖ :=
    ⟨C, Filter.eventually_map.2 ((eventually_ge_atTop 0).mono fun x hx => hC _ (by rw [hmul]; simpa using hx))⟩
  have him : ∀ x : ℝ, ‖g (x * I)‖ ≤ η := fun x => by
    have : I * ((x : ℂ) * I) = ((-x : ℝ) : ℂ) := by push_cast; ring_nf; rw [I_sq]; ring
    simp only [g, this]; exact hreal _
  intro z hz
  have := PhragmenLindelof.right_half_plane_of_bounded_on_real hdc hexp hre him (z := -I * z)
    (by simp; exact hz)
  simpa [g, ← mul_assoc] using this

/-- **Lemma 3.10**: `sup_{Im k ≥ 0} |γ| ≤ η = (δ + 2c₃k₀^{-m})/(2b)`.
Hypotheses: Lemma 3.9 (`hd*`, `hc*`, `hB*`, `hb*`), Proposition 2.1 (a) on `ℝ` (`hre*`) and
(d) at `x = 0` (`hdec*`), and `|ε| ≤ δ` on `|k| ≤ k₀`. -/
theorem gbound {d dt : ℂ → ℂ} {Bq bq b δ c3 k0 : ℝ} {m : ℕ} (hk0 : 1 ≤ k0) (hb : 0 < b) (hbq : 0 < bq)
    (hdd : DifferentiableOn ℂ d {z | 0 < z.im}) (hddt : DifferentiableOn ℂ dt {z | 0 < z.im})
    (hcd : ContinuousOn d {z | 0 ≤ z.im}) (hcdt : ContinuousOn dt {z | 0 ≤ z.im})
    (hBd : ∀ z : ℂ, 0 ≤ z.im → ‖d z‖ ≤ Bq) (hBdt : ∀ z : ℂ, 0 ≤ z.im → ‖dt z‖ ≤ Bq)
    (hbd : ∀ z : ℂ, 0 ≤ z.im → bq ≤ (d z).re) (hbdt : ∀ z : ℂ, 0 ≤ z.im → bq ≤ (dt z).re)
    (hre : ∀ k : ℝ, b ≤ (d k).re) (hret : ∀ k : ℝ, b ≤ (dt k).re)
    (hdec : ∀ k : ℝ, k0 < |k| → ‖d k - 1‖ ≤ c3 / |k| ^ m)
    (hdect : ∀ k : ℝ, k0 < |k| → ‖dt k - 1‖ ≤ c3 / |k| ^ m)
    (hδ : ∀ k : ℝ, |k| ≤ k0 → ‖d k - dt k‖ ≤ δ) :
    ∀ z : ℂ, 0 ≤ z.im → ‖(d z - dt z) / (d z + dt z)‖ ≤ (δ + 2 * c3 / k0 ^ m) / (2 * b) := by
  have hsum : ∀ z : ℂ, 0 ≤ z.im → 2 * bq ≤ ‖d z + dt z‖ := fun z hz => by
    have := Complex.re_le_norm (d z + dt z); rw [Complex.add_re] at this
    linarith [hbd z hz, hbdt z hz]
  have hne : ∀ z : ℂ, 0 ≤ z.im → d z + dt z ≠ 0 := fun z hz h => by
    have := hsum z hz; rw [h, norm_zero] at this; linarith
  have hδ0 : 0 ≤ δ := le_trans (norm_nonneg _) (hδ 0 (by simp; linarith))
  have hc30 : 0 ≤ c3 := by
    have h1 := hdec (k0 + 1) (by rw [abs_of_pos (by linarith)]; linarith)
    have h2 : 0 < |k0 + 1| ^ m := pow_pos (by rw [abs_of_pos (by linarith)]; linarith) m
    have := (norm_nonneg _).trans h1
    exact (div_nonneg_iff.1 this).elim (fun h => h.1) fun h => absurd h.2 (not_le.2 h2)
  refine pl_uhp ?_ ?_ ?_ ?_
  · exact (hdd.sub hddt).div (hdd.add hddt) fun z hz => hne z (le_of_lt hz)
  · exact (hcd.sub hcdt).div (hcd.add hcdt) hne
  · refine ⟨2 * Bq / (2 * bq), fun z hz => ?_⟩
    rw [norm_div]
    exact div_le_div₀ (by linarith [norm_nonneg (d 0), hBd 0 (by simp)])
      ((norm_sub_le _ _).trans (by linarith [hBd z hz, hBdt z hz]))
      (by positivity) (hsum z hz)
  · intro k
    have hk0 : (0:ℝ) ≤ ((k : ℂ)).im := by simp
    have hden : 2 * b ≤ ‖d k + dt k‖ := by
      have := Complex.re_le_norm (d k + dt k); rw [Complex.add_re] at this
      linarith [hre k, hret k]
    have hnum : ‖d k - dt k‖ ≤ δ + 2 * c3 / k0 ^ m := by
      rcases le_or_gt |k| k0 with h | h
      · have : 0 ≤ 2 * c3 / k0 ^ m := by positivity
        linarith [hδ k h]
      · have hkp : 0 < |k| := by linarith
        have h1 : c3 / |k| ^ m ≤ c3 / k0 ^ m :=
          div_le_div_of_nonneg_left hc30 (by positivity) (pow_le_pow_left₀ (by linarith) h.le m)
        have : d k - dt k = (d k - 1) - (dt k - 1) := by ring
        rw [this]
        refine (norm_sub_le _ _).trans ?_
        have : 2 * c3 / k0 ^ m = 2 * (c3 / k0 ^ m) := by ring
        linarith [hdec k h, hdect k h]
    rw [norm_div]
    exact div_le_div₀ (by positivity) hnum (by linarith) hden

/-- the contour estimate: `|∫_{1≤|k|≤k₀} γ(k)/k dk| ≤ 2π η` (Cauchy on the half annulus) -/
theorem contour_bound {γ : ℂ → ℂ} {η k0 : ℝ} (hk0 : 1 ≤ k0) (hd : DifferentiableOn ℂ γ {z | 0 < z.im})
    (hc : ContinuousOn γ {z | 0 ≤ z.im}) (hη : ∀ z : ℂ, 0 ≤ z.im → ‖γ z‖ ≤ η) :
    ‖(∫ k in -k0..(-1), γ k / k) + ∫ k in (1:ℝ)..k0, γ k / k‖ ≤ 2 * π * η := by
  set L := Real.log k0
  have hL : 0 ≤ L := Real.log_nonneg hk0
  have hexpL : Real.exp L = k0 := Real.exp_log (by linarith)
  set f : ℂ → ℂ := fun w => γ (cexp w)
  have him : ∀ w : ℂ, (cexp w).im = Real.exp w.re * Real.sin w.im := fun w => by
    rw [Complex.exp_im]
  have hrect := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f 0
    ((L : ℂ) + π * I) ?_ ?_
  rotate_left
  · refine hc.comp Complex.continuous_exp.continuousOn fun w hw => ?_
    simp only [mem_setOf_eq, him]
    have hy := hw.2
    simp only [zero_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      zero_add, add_zero, mem_preimage] at hy
    rw [uIcc_of_le Real.pi_pos.le] at hy
    exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2)
  · intro w hw
    have hy := hw.2
    simp only [zero_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      zero_add, add_zero, mem_preimage, min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hy
    have hpos : 0 < (cexp w).im := by
      rw [him]; exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2)
    have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    exact ((hd.differentiableAt (hopen.mem_nhds hpos)).comp w
      Complex.differentiableAt_exp).differentiableWithinAt
  simp only [zero_re, zero_im, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, add_im, mul_im, zero_add, ofReal_zero, zero_mul] at hrect
  have hcr : ∀ k : ℝ, ContinuousAt (fun k : ℝ => γ k) k := fun k =>
    ((hc.continuousWithinAt (by simp : (0:ℝ) ≤ ((k:ℂ)).im)).comp continuous_ofReal.continuousWithinAt
      (fun t _ => by simp : MapsTo (fun t : ℝ => (t : ℂ)) univ {z : ℂ | 0 ≤ z.im})).continuousAt
      (by simp)
  have hpos : ∀ k ∈ Real.exp '' uIcc 0 L, 0 < k := fun k ⟨x, _, hx⟩ => hx ▸ Real.exp_pos x
  -- bottom side
  have hB1 : ∫ x in (0:ℝ)..L, f x = ∫ k in (1:ℝ)..k0, γ k / k := by
    have h := intervalIntegral.integral_deriv_smul_comp' (a := 0) (b := L) (f := Real.exp)
      (f' := Real.exp) (g := fun k : ℝ => γ k / k) (fun x _ => Real.hasDerivAt_exp x)
      Real.continuous_exp.continuousOn (fun k hk =>
        ((hcr k).div continuous_ofReal.continuousAt (ofReal_ne_zero.2 (hpos k hk).ne')).continuousWithinAt)
    rw [Real.exp_zero, hexpL] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [f, Function.comp, real_smul, ← ofReal_exp]
    field_simp
  -- top side
  have hB2 : ∫ x in (0:ℝ)..L, f (x + π * I) = -∫ k in -k0..(-1), γ k / k := by
    have h := intervalIntegral.integral_deriv_smul_comp' (a := 0) (b := L) (f := Real.exp)
      (f' := Real.exp) (g := fun k : ℝ => γ (-k) / k) (fun x _ => Real.hasDerivAt_exp x)
      Real.continuous_exp.continuousOn (fun k hk =>
        ((((hcr (-k)).comp continuous_neg.continuousAt).congr (Eventually.of_forall fun t => by
          simp only [Function.comp, ofReal_neg])).div continuous_ofReal.continuousAt
          (ofReal_ne_zero.2 (hpos k hk).ne')).continuousWithinAt)
    rw [Real.exp_zero, hexpL] at h
    have h2 := intervalIntegral.integral_comp_neg (a := 1) (b := k0) (fun k : ℝ => γ k / k)
    have h3 : ∫ k in (1:ℝ)..k0, γ (-k) / k = -∫ k in -k0..(-1), γ k / k := by
      rw [← h2, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun k _ => ?_
      simp only [ofReal_neg]; ring
    rw [← h3, ← h]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have : cexp (x + π * I) = -(Real.exp x : ℂ) := by
      rw [Complex.exp_add, Complex.exp_pi_mul_I, ofReal_exp]; ring
    simp only [f, Function.comp, real_smul, this]
    field_simp
  -- vertical sides
  have hS : ∀ a : ℝ, ‖∫ y in (0:ℝ)..π, f (a + y * I)‖ ≤ π * η := fun a => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := π) (C := η)
      (f := fun y : ℝ => f (a + y * I)) fun y hy => by
        rw [uIoc_of_le Real.pi_pos.le] at hy
        refine hη _ ?_
        rw [him]
        simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
          add_zero, add_im, mul_im, zero_add]
        exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hy.1.le hy.2)
    rwa [sub_zero, abs_of_pos Real.pi_pos, mul_comm] at this
  have hS0 := hS 0
  simp only [ofReal_zero, zero_add] at hS0
  have hS1 := hS L
  have hkey : (∫ k in -k0..(-1), γ k / k) + ∫ k in (1:ℝ)..k0, γ k / k =
      I • (∫ y in (0:ℝ)..π, f (y * I)) - I • ∫ y in (0:ℝ)..π, f (L + y * I) := by
    rw [hB1, hB2] at hrect
    linear_combination hrect
  rw [hkey]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_I, one_mul, one_mul]
  linarith

/-- **Lemma 3.11**: `|ℓ(ε)| ≤ 2πη` (in the normalisation without `2/π`; the paper's `ℓ` is `2/π` times
this, so `|ℓ| ≤ 4η`). Here `P(0,k) = d(k) + d̃(k)` because the truncated impedances start at the data. -/
theorem ell_bound {k0 : ℝ} (M Mt : TS k0) {d dt : ℂ → ℂ} {η : ℝ} (hk0 : 1 ≤ k0)
    (hlink : ∀ k : ℝ, M.d k = d k) (hlinkt : ∀ k : ℝ, Mt.d k = dt k)
    (hd : DifferentiableOn ℂ (fun z => (d z - dt z) / (d z + dt z)) {z | 0 < z.im})
    (hc : ContinuousOn (fun z => (d z - dt z) / (d z + dt z)) {z | 0 ≤ z.im})
    (hη : ∀ z : ℂ, 0 ≤ z.im → ‖(d z - dt z) / (d z + dt z)‖ ≤ η) :
    ‖ell M Mt (eps M Mt)‖ ≤ 2 * π * η := by
  set γ : ℂ → ℂ := fun z => (d z - dt z) / (d z + dt z)
  have hpt : ∀ k : ℝ, k ≠ 0 → eps M Mt k * (I * k)⁻¹ * (PP M Mt 0 k)⁻¹ = -I * (γ k / k) := fun k hk => by
    have h1 : eps M Mt k = d k - dt k := by simp only [eps, hlink, hlinkt]
    have h2 : PP M Mt 0 k = d k + dt k := by simp only [PP, M.init, Mt.init, hlink, hlinkt]
    rw [h1, h2]; simp only [γ]; rw [mul_inv, inv_I]; ring
  have h := contour_bound hk0 hd hc hη
  have e1 : ∫ k in -k0..(-1), eps M Mt k * (I * k)⁻¹ * (PP M Mt 0 k)⁻¹ =
      ∫ k in -k0..(-1), -I * (γ k / k) := intervalIntegral.integral_congr fun k hk => by
    rw [uIcc_of_le (by linarith)] at hk; exact hpt k (by linarith [hk.2])
  have e2 : ∫ k in (1:ℝ)..k0, eps M Mt k * (I * k)⁻¹ * (PP M Mt 0 k)⁻¹ =
      ∫ k in (1:ℝ)..k0, -I * (γ k / k) := intervalIntegral.integral_congr fun k hk => by
    rw [uIcc_of_le hk0] at hk; exact hpt k (by linarith [hk.1])
  unfold ell Hi
  rw [e1, e2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← mul_add, norm_mul,
    norm_neg, Complex.norm_I, one_mul]
  exact h

/-- `(eq:EL2)`: from `φ ≤ αψ + β∫₀ˣφ`, `‖φ‖_{L^p} ≤ C ‖ψ‖_{L^p}` with `C = 2α(1 + βe^β)` -/
theorem EL2 {φ ψ : ℝ → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hψ0 : ∀ x, 0 ≤ ψ x) {α β p : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hp : 1 ≤ p)
    (h : ∀ x ∈ Icc (0:ℝ) 1, φ x ≤ α * ψ x + β * ∫ t in (0:ℝ)..x, φ t) :
    (∫ x in (0:ℝ)..1, φ x ^ p) ^ (1 / p) ≤
      2 * α * (1 + β * Real.exp β) * (∫ x in (0:ℝ)..1, ψ x ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  set Y : ℝ → ℝ := fun x => ∫ t in (0:ℝ)..x, φ t
  set Ψ : ℝ → ℝ := fun x => ∫ t in (0:ℝ)..x, ψ t
  have hY : ∀ x, HasDerivAt Y (φ x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable _ _)
      hφ.aestronglyMeasurable.stronglyMeasurableAtFilter hφ.continuousAt
  have hΨ : ∀ x, HasDerivAt Ψ (ψ x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hψ.intervalIntegrable _ _)
      hψ.aestronglyMeasurable.stronglyMeasurableAtFilter hψ.continuousAt
  -- `Y(x) e^{-βx} - α Ψ(x)` is antitone
  set G : ℝ → ℝ := fun x => Y x * Real.exp (-(β * x)) - α * Ψ x
  have hG : ∀ x, HasDerivAt G (φ x * Real.exp (-(β * x)) + Y x * (Real.exp (-(β * x)) * (-(β * 1)))
      - α * ψ x) x := fun x => by
    have h2 := (((hasDerivAt_id x).const_mul β).neg).exp
    convert ((hY x).mul h2).sub ((hΨ x).const_mul α) using 1 <;> first | rfl | simp [id]
  have hanti : AntitoneOn G (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun x _ => (hG x).continuousAt.continuousWithinAt)
      (fun x _ => (hG x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hG x).deriv]
    have hx' := h x (Ioo_subset_Icc_self hx)
    have he := Real.exp_pos (-(β * x))
    have he1 : Real.exp (-(β * x)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hx.1])
    have hαψ : 0 ≤ α * ψ x := mul_nonneg hα (hψ0 x)
    nlinarith [mul_le_mul_of_nonneg_right hx' he.le, mul_le_mul_of_nonneg_left he1 hαψ]
  have hΨ1 : ∀ x ∈ Icc (0:ℝ) 1, Ψ x ≤ Ψ 1 := fun x hx =>
    intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2 (ae_of_all _ fun t => hψ0 t)
      (hψ.intervalIntegrable _ _)
  have hYb : ∀ x ∈ Icc (0:ℝ) 1, Y x ≤ α * Real.exp β * Ψ 1 := by
    intro x hx
    have hGx : G x ≤ G 0 := hanti ⟨le_rfl, zero_le_one⟩ hx hx.1
    simp only [G, Y, Ψ, intervalIntegral.integral_same, zero_mul, mul_zero, sub_zero] at hGx
    have he := Real.exp_pos (β * x)
    have e : Real.exp (-(β * x)) * Real.exp (β * x) = 1 := by rw [← Real.exp_add]; simp
    have h1 : Y x ≤ α * Ψ x * Real.exp (β * x) := by
      have := mul_le_mul_of_nonneg_right hGx he.le
      calc Y x = Y x * Real.exp (-(β * x)) * Real.exp (β * x) := by rw [mul_assoc, e, mul_one]
        _ ≤ _ := by simp only [Y, Ψ] at this ⊢; linarith
    have hΨ0 : 0 ≤ Ψ x := intervalIntegral.integral_nonneg hx.1 fun t _ => hψ0 t
    have h2 : Real.exp (β * x) ≤ Real.exp β := Real.exp_le_exp.2 (by nlinarith [hx.2])
    calc Y x ≤ α * Ψ x * Real.exp (β * x) := h1
      _ ≤ α * Ψ 1 * Real.exp β := mul_le_mul (mul_le_mul_of_nonneg_left (hΨ1 x hx) hα) h2
          (Real.exp_pos _).le (mul_nonneg hα (hΨ0.trans (hΨ1 x hx)))
      _ = _ := by ring
  -- `Ψ(1) ≤ ‖ψ‖_p` (Hölder/Jensen on `[0,1]`)
  set Np := (∫ x in (0:ℝ)..1, ψ x ^ p) ^ (1 / p)
  have hNp0 : 0 ≤ Np := Real.rpow_nonneg (intervalIntegral.integral_nonneg zero_le_one fun x _ =>
    Real.rpow_nonneg (hψ0 x) p) _
  have hJ : Ψ 1 ≤ Np := by
    have hconv : ConvexOn ℝ (Ici 0) fun t : ℝ => t ^ p := convexOn_rpow hp
    haveI hpr : IsProbabilityMeasure (volume.restrict (Ioc (0:ℝ) 1)) := ⟨by simp⟩
    have hj := ConvexOn.map_integral_le (μ := volume.restrict (Ioc (0:ℝ) 1)) (f := ψ) hconv
      (continuous_id.rpow_const fun _ => Or.inr hp0.le).continuousOn isClosed_Ici (ae_of_all _ fun x => hψ0 x)
      (hψ.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((hψ.rpow_const fun _ => Or.inr hp0.le).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    simp only [Ψ, Np, intervalIntegral.integral_of_le zero_le_one]
    have hI0 : 0 ≤ ∫ x in Ioc (0:ℝ) 1, ψ x := setIntegral_nonneg measurableSet_Ioc fun x _ => hψ0 x
    calc ∫ x in Ioc (0:ℝ) 1, ψ x = ((∫ x in Ioc (0:ℝ) 1, ψ x) ^ p) ^ (1 / p) := by
          rw [one_div, Real.rpow_rpow_inv hI0 hp0.ne']
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hI0 _) hj (by positivity)
  -- pointwise and integrate
  set K := β * (α * Real.exp β * Np)
  have hK0 : 0 ≤ K := by positivity
  have hpt : ∀ x ∈ Icc (0:ℝ) 1, φ x ≤ (2 * α * ψ x) / 2 + K := fun x hx => by
    have := h x hx
    have := mul_le_mul_of_nonneg_left ((hYb x hx).trans
      (mul_le_mul_of_nonneg_left hJ (by positivity))) hβ
    simp only [Y] at this; simp only [K]; linarith
  have hI : ∫ x in (0:ℝ)..1, φ x ^ p ≤ ∫ x in (0:ℝ)..1, ((2 * α * ψ x) ^ p + (2 * K) ^ p) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hφ.rpow_const fun _ => Or.inr hp0.le).intervalIntegrable _ _)
      ((((continuous_const.mul hψ).rpow_const fun _ => Or.inr hp0.le).add continuous_const).intervalIntegrable _ _)
      fun x hx => (Real.rpow_le_rpow (hφ0 x) (hpt x hx) hp0.le).trans
        (Bao.rpow_add_le_max (mul_nonneg (by positivity) (hψ0 x)) hK0 hp0.le)
  rw [intervalIntegral.integral_add (f := fun x => (2 * α * ψ x) ^ p) (g := fun _ => (2 * K) ^ p)
    (((continuous_const.mul hψ).rpow_const fun _ => Or.inr hp0.le).intervalIntegrable _ _)
    intervalIntegrable_const] at hI
  simp only [intervalIntegral.integral_const, sub_zero, one_smul, smul_eq_mul, one_mul] at hI
  have hsplit : ∫ x in (0:ℝ)..1, (2 * α * ψ x) ^ p = (2 * α) ^ p * ∫ x in (0:ℝ)..1, ψ x ^ p := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => Real.mul_rpow (by positivity) (hψ0 x)
  rw [hsplit] at hI
  have hip : 0 ≤ 1 / p := by positivity
  have hip1 : 1 / p ≤ 1 := by rw [div_le_one hp0]; linarith
  have hA0 : 0 ≤ (2 * α) ^ p * ∫ x in (0:ℝ)..1, ψ x ^ p := mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg zero_le_one fun x _ => Real.rpow_nonneg (hψ0 x) p)
  refine (Real.rpow_le_rpow (intervalIntegral.integral_nonneg zero_le_one fun x _ =>
    Real.rpow_nonneg (hφ0 x) p) hI hip).trans ?_
  refine (Real.rpow_add_le_add_rpow hA0 (by positivity) hip hip1).trans ?_
  rw [Real.mul_rpow (by positivity) (intervalIntegral.integral_nonneg zero_le_one fun x _ =>
    Real.rpow_nonneg (hψ0 x) p), one_div, Real.rpow_rpow_inv (by positivity) hp0.ne',
    Real.rpow_rpow_inv (by positivity) hp0.ne', ← one_div]
  simp only [K]
  nlinarith [mul_nonneg (mul_nonneg hα hβ) (mul_nonneg (Real.exp_pos β).le hNp0)]

/-- `u ≤ v + c` on `[0,1]` gives `‖u‖_p ≤ 2‖v‖_p + 2c` -/
lemma Lp_le_two {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) (hu0 : ∀ x, 0 ≤ u x)
    (hv0 : ∀ x, 0 ≤ v x) {c p : ℝ} (hc : 0 ≤ c) (hp : 1 ≤ p) (h : ∀ x ∈ Icc (0:ℝ) 1, u x ≤ v x + c) :
    (∫ x in (0:ℝ)..1, u x ^ p) ^ (1 / p) ≤ 2 * (∫ x in (0:ℝ)..1, v x ^ p) ^ (1 / p) + 2 * c := by
  have hp0 : 0 < p := by linarith
  have hI : ∫ x in (0:ℝ)..1, u x ^ p ≤ ∫ x in (0:ℝ)..1, ((2 * v x) ^ p + (2 * c) ^ p) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hu.rpow_const fun _ => Or.inr hp0.le).intervalIntegrable _ _)
      ((((continuous_const.mul hv).rpow_const fun _ => Or.inr hp0.le).add continuous_const).intervalIntegrable _ _)
      fun x hx => (Real.rpow_le_rpow (hu0 x) ((h x hx).trans_eq (by ring) : u x ≤ 2 * v x / 2 + c)
        hp0.le).trans (rpow_add_le_max (by linarith [hv0 x]) hc hp0.le)
  rw [intervalIntegral.integral_add (f := fun x => (2 * v x) ^ p) (g := fun _ => (2 * c) ^ p)
    (((continuous_const.mul hv).rpow_const fun _ => Or.inr hp0.le).intervalIntegrable _ _)
    intervalIntegrable_const] at hI
  simp only [intervalIntegral.integral_const, sub_zero, one_smul, smul_eq_mul, one_mul] at hI
  have hsplit : ∫ x in (0:ℝ)..1, (2 * v x) ^ p = (2:ℝ) ^ p * ∫ x in (0:ℝ)..1, v x ^ p := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => Real.mul_rpow (by norm_num) (hv0 x)
  rw [hsplit] at hI
  have hip : 0 ≤ 1 / p := by positivity
  have hip1 : 1 / p ≤ 1 := by rw [div_le_one hp0]; linarith
  have hV0 : 0 ≤ ∫ x in (0:ℝ)..1, v x ^ p :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ => Real.rpow_nonneg (hv0 x) p
  refine (Real.rpow_le_rpow (intervalIntegral.integral_nonneg zero_le_one fun x _ =>
    Real.rpow_nonneg (hu0 x) p) hI hip).trans ?_
  refine (Real.rpow_add_le_add_rpow (by positivity) (by positivity) hip hip1).trans ?_
  rw [Real.mul_rpow (by positivity) hV0, one_div, Real.rpow_rpow_inv (by norm_num) hp0.ne',
    Real.rpow_rpow_inv (by positivity) hp0.ne']

/-- the constant `C₁ = 2α(1 + βe^β)` of (EL2) for the pair -/
noncomputable def CEL (c1 c5 n2 : ℝ) : ℝ :=
  2 * (n2 * (2 / π)) * (1 + n2 * (2 / π) * CK c1 c5 * Real.exp (n2 * (2 / π) * CK c1 c5))

/-- **Theorem 3.12** (first inequality, explicit form):
`‖q_{k₀} - q̃_{k₀}‖_{L^p} ≤ C₁ (2 C p δ + 4π η)`, `η = (δ + 2c_d k₀^{-m})/(2b)`. -/
theorem thm_Lp {k0 : ℝ} {M Mt : TS k0} {b B c1 c2 c3 c5 n2 Cr σ0 cd δ p : ℝ} {m : ℕ}
    (hM : ChenBd M b B c1 c2) (hMt : ChenBd Mt b B c1 c2) (hS : Symm M) (hSt : Symm Mt)
    (hC : Close M m c5) (hCt : Close Mt m c5) (hm : 4 ≤ m) (hk0 : 1 ≤ k0) (hc5 : 0 ≤ c5) (hb : 0 < b)
    (hc2 : 0 ≤ c2) (hn : ∀ x ∈ Icc (0:ℝ) 1, 1 + M.q x ≤ n2) (hnt : ∀ x ∈ Icc (0:ℝ) 1, 1 + Mt.q x ≤ n2)
    (H : DecHyp M Mt c3 Cr) (ha : ∀ x ∈ Icc (0:ℝ) 1, |H.a x| ≤ 1 / 2)
    {σd : ℝ → ℝ} (hσ : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt H.σ (σd x) x) (hσd : ContinuousOn σd (uIcc 0 1))
    (hσ0 : 0 < σ0) (hlow : ∀ x ∈ Icc (0:ℝ) 1, σ0 ≤ σd x) (hp : 2 ≤ p)
    (hHY : ∫ y in H.σ 0..H.σ 1, ‖ghat (k0 := k0) (eps M Mt) y‖ ^ p ≤
      2 * π * (HiR (k0 := k0) fun k => ‖eps M Mt k * gk k‖ ^ (p / (p - 1))) ^ (p - 1))
    (hδ : ∀ k ∈ Icc (-k0) k0, ‖eps M Mt k‖ ≤ δ)
    {d dt : ℂ → ℂ} {Bq bq : ℝ} (hbq : 0 < bq) (hlink : ∀ k : ℝ, M.d k = d k) (hlinkt : ∀ k : ℝ, Mt.d k = dt k)
    (hdd : DifferentiableOn ℂ d {z | 0 < z.im}) (hddt : DifferentiableOn ℂ dt {z | 0 < z.im})
    (hcd : ContinuousOn d {z | 0 ≤ z.im}) (hcdt : ContinuousOn dt {z | 0 ≤ z.im})
    (hBd : ∀ z : ℂ, 0 ≤ z.im → ‖d z‖ ≤ Bq) (hBdt : ∀ z : ℂ, 0 ≤ z.im → ‖dt z‖ ≤ Bq)
    (hbd : ∀ z : ℂ, 0 ≤ z.im → bq ≤ (d z).re) (hbdt : ∀ z : ℂ, 0 ≤ z.im → bq ≤ (dt z).re)
    (hre : ∀ k : ℝ, b ≤ (d k).re) (hret : ∀ k : ℝ, b ≤ (dt k).re)
    (hdec : ∀ k : ℝ, k0 < |k| → ‖d k - 1‖ ≤ cd / |k| ^ m)
    (hdect : ∀ k : ℝ, k0 < |k| → ‖dt k - 1‖ ≤ cd / |k| ^ m) :
    (∫ x in (0:ℝ)..1, |M.q x - Mt.q x| ^ p) ^ (1 / p) ≤
      CEL c1 c5 n2 * (2 * (Cdec b c1 c2 c3 Cr σ0 * p * δ) + 2 * (2 * π * ((δ + 2 * cd / k0 ^ m) / (2 * b)))) := by
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hn2 : 0 ≤ n2 := ((M.pos 0 h01).le).trans (hn 0 h01)
  have hc1 : 0 ≤ c1 := c1_nonneg' hM hMt (by linarith)
  have hCK : 0 ≤ CK c1 c5 := by unfold CK; positivity
  have he := cont_eps M Mt
  have hpi : (0:ℝ) < 2 / π := by positivity
  -- (EL2) with `φ = |q̂|`, `ψ = ‖E‖`
  have hEc : Continuous fun x => ‖Edata M Mt x‖ := (cont_EdE M Mt he).norm
  have key : ∀ x ∈ Icc (0:ℝ) 1, |qh M Mt x| ≤
      n2 * (2 / π) * ‖Edata M Mt x‖ + n2 * (2 / π) * CK c1 c5 * ∫ t in (0:ℝ)..x, |qh M Mt t| := by
    intro x hx
    have hr := congrArg norm (rep M Mt hx)
    rw [Complex.norm_real, Real.norm_eq_abs] at hr
    have e1 : ‖(2:ℂ) / (π:ℂ)‖ = 2 / π := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]; simp
    have e2 : ‖(2:ℂ) * I / (π:ℂ)‖ = 2 / π := by
      rw [norm_div, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]; simp
    have hlog : |Real.log (1 + M.q x) - Real.log (1 + Mt.q x)| ≤
        2 / π * ‖Edata M Mt x‖ + 2 / π * (CK c1 c5 * ∫ t in (0:ℝ)..x, |qh M Mt t|) := by
      rw [hr]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, e1, e2]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (kterm_bound M Mt hM hMt hS hSt hC hCt hm hk0 hc5 hx) hpi.le)
    have hq := abs_sub_le_log (M.pos x hx) (Mt.pos x hx) (hn x hx) (hnt x hx)
    have e3 : (1 + M.q x) - (1 + Mt.q x) = qh M Mt x := by simp [qh]
    rw [e3] at hq
    calc |qh M Mt x| ≤ n2 * |Real.log (1 + M.q x) - Real.log (1 + Mt.q x)| := hq
      _ ≤ n2 * (2 / π * ‖Edata M Mt x‖ + 2 / π * (CK c1 c5 * ∫ t in (0:ℝ)..x, |qh M Mt t|)) :=
          mul_le_mul_of_nonneg_left hlog hn2
      _ = _ := by ring
  have hEL := EL2 (p := p) (cont_qh M Mt).abs hEc (fun _ => abs_nonneg _) (fun _ => norm_nonneg _)
    (by positivity : 0 ≤ n2 * (2 / π)) (by positivity : 0 ≤ n2 * (2 / π) * CK c1 c5) (by linarith) key
  -- `‖E‖_p ≤ 2‖E - ℓ‖_p + 2|ℓ|`
  have hvc : Continuous fun x => ‖Edata M Mt x - ell M Mt (eps M Mt)‖ :=
    ((cont_EdE M Mt he).sub continuous_const).norm
  have hEℓ := Lp_le_two hEc hvc (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) (norm_nonneg (ell M Mt (eps M Mt))) (by linarith : (1:ℝ) ≤ p)
    fun x _ => by
      have := norm_sub_le (Edata M Mt x - ell M Mt (eps M Mt)) (-ell M Mt (eps M Mt))
      rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at this
      exact this
  have hdecp := decomp_Lp hM hMt H hb he hk0 hc2 hp hδ ha hσ hσd hσ0 hlow hHY
  -- `|ℓ| ≤ 2πη`
  have hγ := gbound hk0 hb hbq hdd hddt hcd hcdt hBd hBdt hbd hbdt hre hret hdec hdect
    (fun k hk => by rw [← hlink, ← hlinkt]; exact hδ k (by rw [mem_Icc, ← abs_le]; exact hk))
  have hne : ∀ z : ℂ, 0 ≤ z.im → d z + dt z ≠ 0 := fun z hz h => by
    have := Complex.re_le_norm (d z + dt z); rw [Complex.add_re, h, norm_zero] at this
    linarith [hbd z hz, hbdt z hz]
  have hℓ := ell_bound M Mt hk0 hlink hlinkt
    ((hdd.sub hddt).div (hdd.add hddt) fun z hz => hne z (le_of_lt hz))
    ((hcd.sub hcdt).div (hcd.add hcdt) hne) hγ
  -- assemble
  have hCEL : 0 ≤ CEL c1 c5 n2 := by unfold CEL; positivity
  have h1 : (∫ x in (0:ℝ)..1, ‖Edata M Mt x‖ ^ p) ^ (1 / p) ≤
      2 * (Cdec b c1 c2 c3 Cr σ0 * p * δ) + 2 * (2 * π * ((δ + 2 * cd / k0 ^ m) / (2 * b))) := by
    refine hEℓ.trans ?_
    have : (∫ x in (0:ℝ)..1, ‖Edata M Mt x - ell M Mt (eps M Mt)‖ ^ p) ^ (1 / p) ≤
        Cdec b c1 c2 c3 Cr σ0 * p * δ := hdecp
    linarith [this, hℓ]
  calc (∫ x in (0:ℝ)..1, |M.q x - Mt.q x| ^ p) ^ (1 / p)
      = (∫ x in (0:ℝ)..1, |qh M Mt x| ^ p) ^ (1 / p) := rfl
    _ ≤ 2 * (n2 * (2 / π)) * (1 + n2 * (2 / π) * CK c1 c5 * Real.exp (n2 * (2 / π) * CK c1 c5)) *
        (∫ x in (0:ℝ)..1, ‖Edata M Mt x‖ ^ p) ^ (1 / p) := hEL
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hCEL

/-- the constant of Theorem 3.12 in the form `C(pδ + k₀^{-m})` -/
noncomputable def CLp (b c1 c2 c3 c5 n2 Cr σ0 cd : ℝ) : ℝ :=
  CEL c1 c5 n2 * (2 * Cdec b c1 c2 c3 Cr σ0 + 2 * π / b + 4 * π * cd / b)

lemma arith_Lp {A Cd b cd p δ t : ℝ} (hA : 0 ≤ A) (hCd : 0 ≤ Cd) (hb : 0 < b) (hcd : 0 ≤ cd)
    (hp : 2 ≤ p) (hδ : 0 ≤ δ) (ht : 0 ≤ t) :
    A * (2 * (Cd * p * δ) + 2 * (2 * π * ((δ + 2 * cd * t) / (2 * b)))) ≤
      A * (2 * Cd + 2 * π / b + 4 * π * cd / b) * (p * δ + t) := by
  rw [show A * (2 * Cd + 2 * π / b + 4 * π * cd / b) * (p * δ + t) =
    A * ((2 * Cd + 2 * π / b + 4 * π * cd / b) * (p * δ + t)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hA
  have e : 2 * (2 * π * ((δ + 2 * cd * t) / (2 * b))) = 2 * π / b * δ + 4 * π * cd / b * t := by
    field_simp; ring
  rw [e]
  have h1 : 2 * π / b * δ ≤ 2 * π / b * (p * δ) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
  have h2 : 0 ≤ 2 * Cd * t := by positivity
  have h3 : 0 ≤ 2 * π / b * t := by positivity
  have h4 : 0 ≤ 4 * π * cd / b * (p * δ) := by positivity
  nlinarith

/-- **Theorem 3.12** (first inequality): `‖q_{k₀} - q̃_{k₀}‖_{L^p} ≤ C (p δ + k₀^{-m})`, `C` independent of
`p` and `k₀` -/
theorem thm_Lp' {k0 : ℝ} {M Mt : TS k0} {b B c1 c2 c3 c5 n2 Cr σ0 cd δ p : ℝ} {m : ℕ}
    (hM : ChenBd M b B c1 c2) (hMt : ChenBd Mt b B c1 c2) (hS : Symm M) (hSt : Symm Mt)
    (hC : Close M m c5) (hCt : Close Mt m c5) (hm : 4 ≤ m) (hk0 : 1 ≤ k0) (hc5 : 0 ≤ c5) (hb : 0 < b)
    (hc2 : 0 ≤ c2) (hn : ∀ x ∈ Icc (0:ℝ) 1, 1 + M.q x ≤ n2) (hnt : ∀ x ∈ Icc (0:ℝ) 1, 1 + Mt.q x ≤ n2)
    (H : DecHyp M Mt c3 Cr) (ha : ∀ x ∈ Icc (0:ℝ) 1, |H.a x| ≤ 1 / 2)
    {σd : ℝ → ℝ} (hσ : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt H.σ (σd x) x) (hσd : ContinuousOn σd (uIcc 0 1))
    (hσ0 : 0 < σ0) (hlow : ∀ x ∈ Icc (0:ℝ) 1, σ0 ≤ σd x) (hp : 2 ≤ p)
    (hHY : ∫ y in H.σ 0..H.σ 1, ‖ghat (k0 := k0) (eps M Mt) y‖ ^ p ≤
      2 * π * (HiR (k0 := k0) fun k => ‖eps M Mt k * gk k‖ ^ (p / (p - 1))) ^ (p - 1))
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
      CLp b c1 c2 c3 c5 n2 Cr σ0 cd * (p * δ + 1 / k0 ^ m) := by
  have h := thm_Lp hM hMt hS hSt hC hCt hm hk0 hc5 hb hc2 hn hnt H ha hσ hσd hσ0 hlow hp hHY hδ hbq
    hlink hlinkt hdd hddt hcd hcdt hBd hBdt hbd hbdt hre hret hdec hdect
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hn2 : 0 ≤ n2 := ((M.pos 0 h01).le).trans (hn 0 h01)
  have hc1 : 0 ≤ c1 := c1_nonneg' hM hMt (by linarith)
  have hδ0 : 0 ≤ δ := le_trans (norm_nonneg _) (hδ 0 ⟨by linarith, by linarith⟩)
  have h1k : (1:ℝ) ≤ |1| ∧ |(1:ℝ)| ≤ k0 := by simp [hk0]
  have hCr : 0 ≤ Cr := by
    have := H.asym 0 h01 1 h1k.1 h1k.2
    simp only [abs_one, div_one] at this; exact (norm_nonneg _).trans this
  have hc3 : 0 ≤ c3 := (norm_nonneg _).trans (H.bP2 0 h01 1 h1k.1 h1k.2)
  have hCdec : 0 ≤ Cdec b c1 c2 c3 Cr σ0 := by
    unfold Cdec Cosc C2c; have : (0:ℝ) ≤ max 1 (2 * π / σ0) := le_trans zero_le_one (le_max_left _ _)
    positivity
  have hCEL : 0 ≤ CEL c1 c5 n2 := by unfold CEL CK; positivity
  have e : 2 * cd / k0 ^ m = 2 * cd * (1 / k0 ^ m) := by ring
  rw [e] at h
  exact h.trans (arith_Lp hCEL hCdec hb hcd0 hp hδ0 (by positivity))

/-- **Theorem 3.12** (second inequality): with Proposition 2.4 (`|q - q_{k₀}| ≤ c₄ k₀^{1-m}`),
`‖q - q̃‖_{L^p} ≤ 2‖q_{k₀} - q̃_{k₀}‖_{L^p} + 4 c₄ k₀^{1-m}` -/
theorem thm_Lp_true {k0 c4 p : ℝ} {M Mt : TS k0} {m : ℕ} {qT qTt : ℝ → ℝ} (hqT : Continuous qT)
    (hqTt : Continuous qTt) (hc4 : 0 ≤ c4) (hk0 : 0 < k0) (hp : 1 ≤ p)
    (hT : ∀ x ∈ Icc (0:ℝ) 1, |qT x - M.q x| ≤ c4 / k0 ^ (m - 1))
    (hTt : ∀ x ∈ Icc (0:ℝ) 1, |qTt x - Mt.q x| ≤ c4 / k0 ^ (m - 1)) :
    (∫ x in (0:ℝ)..1, |qT x - qTt x| ^ p) ^ (1 / p) ≤
      2 * (∫ x in (0:ℝ)..1, |M.q x - Mt.q x| ^ p) ^ (1 / p) + 2 * (2 * (c4 / k0 ^ (m - 1))) := by
  refine Lp_le_two (hqT.sub hqTt).abs (M.cq.sub Mt.cq).abs (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
    (by positivity) hp fun x hx => ?_
  show |qT x - qTt x| ≤ |M.q x - Mt.q x| + 2 * (c4 / k0 ^ (m - 1))
  have e : qT x - qTt x = (qT x - M.q x) + (M.q x - Mt.q x) - (qTt x - Mt.q x) := by ring
  rw [e]
  have := abs_sub (qT x - M.q x + (M.q x - Mt.q x)) (qTt x - Mt.q x)
  have := abs_add_le (qT x - M.q x) (M.q x - Mt.q x)
  linarith [hT x hx, hTt x hx]

/-- the last sentence of Theorem 3.12: if `X ≤ C(pδ + k₀^{1-m})` for all large `k₀`, then `X ≤ Cpδ` -/
lemma limit_k0 {X C pδ kQ : ℝ} {m : ℕ} (hm : 2 ≤ m) (hC : 0 ≤ C)
    (h : ∀ k0, kQ ≤ k0 → 1 ≤ k0 → X ≤ C * (pδ + 1 / k0 ^ (m - 1))) : X ≤ C * pδ := by
  by_contra hX
  push Not at hX
  set ε := X - C * pδ
  have hε : 0 < ε := by simp only [ε]; linarith
  set k0 := max (max kQ 1) (2 * C / ε + 1)
  have hk1 : 1 ≤ k0 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hkQ : kQ ≤ k0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hk2 : 2 * C / ε + 1 ≤ k0 := le_max_right _ _
  have hk0p : 0 < k0 := by linarith
  have hpow : k0 ≤ k0 ^ (m - 1) := by
    calc k0 = k0 ^ 1 := (pow_one _).symm
      _ ≤ k0 ^ (m - 1) := pow_le_pow_right₀ hk1 (by omega)
  have h1 : C * (1 / k0 ^ (m - 1)) ≤ C / k0 := by
    rw [mul_one_div]; exact div_le_div_of_nonneg_left hC hk0p hpow
  have h2 : C / k0 < ε := by
    rw [div_lt_iff₀ hk0p]
    have : 2 * C / ε * ε = 2 * C := by field_simp
    nlinarith
  have := h k0 hkQ hk1
  nlinarith

end PaperVerify.Bao
