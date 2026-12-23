import PaperVerify.RLMImpBounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Chen's impedance: the Jost solution as a power series in `k`

For a continuous real `q` we solve `ψ' = kχ`, `χ' = -k(1+q)ψ`, `ψ(1) = 1`, `χ(1) = i`
(so `φ₊ = e^{ik}ψ` is the Jost solution, `φ₊' = e^{ik}kχ`) by the power series
`ψ = Σ aⱼ(x)kʲ`, `χ = Σ bⱼ(x)kʲ` with `aⱼ₊₁' = bⱼ`, `bⱼ₊₁' = -(1+q)aⱼ`, `aⱼ₊₁(1) = bⱼ₊₁(1) = 0`,
`|aⱼ|, |bⱼ| ≤ (N(1-x))ʲ/j!` on `x ≤ 1`. Both are entire in `k`.
-/

open Complex Set Filter Topology intervalIntegral

namespace PaperVerify.Chen

variable (q : ℝ → ℝ)

/-- the coefficient pairs `(aⱼ, bⱼ)` -/
noncomputable def coef : ℕ → (ℝ → ℂ) × (ℝ → ℂ)
  | 0 => (fun _ => 1, fun _ => I)
  | j + 1 => (fun x => ∫ t in (1:ℝ)..x, (coef j).2 t,
              fun x => -∫ t in (1:ℝ)..x, ((1 + q t : ℝ) : ℂ) * (coef j).1 t)

/-- `aⱼ` -/
noncomputable def ca (j : ℕ) (x : ℝ) : ℂ := (coef q j).1 x
/-- `bⱼ` -/
noncomputable def cb (j : ℕ) (x : ℝ) : ℂ := (coef q j).2 x

@[simp] lemma ca_zero (x : ℝ) : ca q 0 x = 1 := rfl
@[simp] lemma cb_zero (x : ℝ) : cb q 0 x = I := rfl
lemma ca_succ (j : ℕ) (x : ℝ) : ca q (j + 1) x = ∫ t in (1:ℝ)..x, cb q j t := rfl
lemma cb_succ (j : ℕ) (x : ℝ) :
    cb q (j + 1) x = -∫ t in (1:ℝ)..x, ((1 + q t : ℝ) : ℂ) * ca q j t := rfl

variable {q}

lemma continuous_coef (hq : Continuous q) : ∀ j, Continuous (ca q j) ∧ Continuous (cb q j)
  | 0 => ⟨continuous_const, continuous_const⟩
  | j + 1 => by
    obtain ⟨ha, hb⟩ := continuous_coef hq j
    refine ⟨?_, ?_⟩
    · show Continuous fun x => ∫ t in (1:ℝ)..x, cb q j t
      exact continuous_primitive (fun a b => hb.intervalIntegrable a b) 1
    · show Continuous fun x => -∫ t in (1:ℝ)..x, ((1 + q t : ℝ) : ℂ) * ca q j t
      exact (continuous_primitive (fun a b =>
        ((continuous_ofReal.comp (continuous_const.add hq)).mul ha).intervalIntegrable a b) 1).neg

lemma hasDerivAt_ca (hq : Continuous q) (j : ℕ) (x : ℝ) :
    HasDerivAt (ca q (j + 1)) (cb q j x) x :=
  ((continuous_coef hq j).2.integral_hasStrictDerivAt 1 x).hasDerivAt

lemma hasDerivAt_cb (hq : Continuous q) (j : ℕ) (x : ℝ) :
    HasDerivAt (cb q (j + 1)) (-(((1 + q x : ℝ) : ℂ) * ca q j x)) x :=
  (((continuous_ofReal.comp (continuous_const.add hq)).mul
    (continuous_coef hq j).1).integral_hasStrictDerivAt 1 x).hasDerivAt.neg

@[simp] lemma ca_succ_one (j : ℕ) : ca q (j + 1) 1 = 0 := by simp [ca_succ]
@[simp] lemma cb_succ_one (j : ℕ) : cb q (j + 1) 1 = 0 := by simp [cb_succ]

/-- `‖∫ₓ¹ f‖ ≤ C(1-x)^{j+1}/(j+1)` when `‖f t‖ ≤ C(1-t)ʲ` -/
lemma norm_int_le {f : ℝ → ℂ} (hf : Continuous f) {C : ℝ} {j : ℕ}
    (h : ∀ t ≤ 1, ‖f t‖ ≤ C * (1 - t) ^ j) {x : ℝ} (hx : x ≤ 1) :
    ‖∫ t in (1:ℝ)..x, f t‖ ≤ C * (1 - x) ^ (j + 1) / (j + 1) := by
  rw [integral_symm, norm_neg]
  have hb : ∀ t ∈ Ioc x 1, ‖f t‖ ≤ C * (1 - t) ^ j := fun t ht => h t ht.2
  have hg : IntervalIntegrable (fun t : ℝ => C * (1 - t) ^ j) MeasureTheory.volume x 1 :=
    (continuous_const.mul ((continuous_const.sub continuous_id).pow j)).intervalIntegrable _ _
  refine (norm_integral_le_of_norm_le hx (MeasureTheory.ae_of_all _ hb) hg).trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left
    (fun u => u ^ j), integral_pow]
  simp; ring

/-- `|aⱼ(x)|, |bⱼ(x)| ≤ (N(1-x))ʲ/j!` for `x ≤ 1` -/
lemma coef_le (hq : Continuous q) {N : ℝ} (hN : 1 ≤ N) (hqN : ∀ t, |1 + q t| ≤ N) :
    ∀ j, ∀ x ≤ 1, ‖ca q j x‖ ≤ (N * (1 - x)) ^ j / j.factorial ∧
      ‖cb q j x‖ ≤ (N * (1 - x)) ^ j / j.factorial
  | 0, x, _ => by simp
  | j + 1, x, hx => by
    have ih := coef_le hq hN hqN j
    have hN0 : 0 ≤ N := by linarith
    have hfac : ((j + 1).factorial : ℝ) = (j + 1) * j.factorial := by push_cast [Nat.factorial_succ]; ring
    have hjf : (0:ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
    constructor
    · rw [ca_succ]
      have := norm_int_le (continuous_coef hq j).2 (C := N ^ j / j.factorial) (j := j)
        (fun t ht => by
          have h1 := (ih t ht).2; rw [mul_pow] at h1
          calc ‖cb q j t‖ ≤ N ^ j * (1 - t) ^ j / j.factorial := h1
            _ = N ^ j / j.factorial * (1 - t) ^ j := by ring) hx
      refine this.trans ?_
      have e : N ^ j / j.factorial * (1 - x) ^ (j + 1) / (j + 1) =
          N ^ j * (1 - x) ^ (j + 1) / ((j + 1) * j.factorial) := by field_simp
      rw [e, hfac, mul_pow]
      have : 0 ≤ (1 - x) ^ (j + 1) := pow_nonneg (by linarith) _
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN (Nat.le_succ j)) this
    · rw [cb_succ, norm_neg]
      have := norm_int_le (f := fun t => ((1 + q t : ℝ) : ℂ) * ca q j t) ((continuous_ofReal.comp (continuous_const.add hq)).mul
          (continuous_coef hq j).1) (C := N * (N ^ j / j.factorial)) (j := j)
        (fun t ht => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have h1 := (ih t ht).1; rw [mul_pow] at h1
          calc |1 + q t| * ‖ca q j t‖ ≤ N * (N ^ j * (1 - t) ^ j / j.factorial) :=
                mul_le_mul (hqN t) h1 (norm_nonneg _) hN0
            _ = N * (N ^ j / j.factorial) * (1 - t) ^ j := by ring) hx
      refine this.trans (le_of_eq ?_)
      rw [hfac, mul_pow, pow_succ N]; field_simp


variable (q)

/-- `ψ(x,k) = Σ aⱼ(x)kʲ` -/
noncomputable def psi (k : ℂ) (x : ℝ) : ℂ := ∑' j, ca q j x * k ^ j
/-- `χ(x,k) = Σ bⱼ(x)kʲ` -/
noncomputable def chi (k : ℂ) (x : ℝ) : ℂ := ∑' j, cb q j x * k ^ j

variable {q}

@[simp] lemma psi_one (k : ℂ) : psi q k 1 = 1 := by
  rw [psi, tsum_eq_single 0 fun j hj => by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj; simp]
  simp

@[simp] lemma chi_one (k : ℂ) : chi q k 1 = I := by
  rw [chi, tsum_eq_single 0 fun j hj => by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj; simp]
  simp

lemma summable_exp_bound (A : ℝ) : Summable fun j : ℕ => A ^ j / j.factorial :=
  Real.summable_pow_div_factorial A

lemma norm_term_le {c : ℂ} {k : ℂ} {A : ℝ} {j : ℕ} (hc : ‖c‖ ≤ A ^ j / j.factorial) :
    ‖c * k ^ j‖ ≤ (A * ‖k‖) ^ j / j.factorial := by
  rw [norm_mul, norm_pow, mul_pow]
  calc ‖c‖ * ‖k‖ ^ j ≤ A ^ j / j.factorial * ‖k‖ ^ j := by gcongr
    _ = _ := by ring

/-- differentiating a power series in `k` termwise in `x` -/
lemma hasDerivAt_pseries {f F : ℕ → ℝ → ℂ} {k : ℂ} {x A C ρ : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hd0 : ∀ y, HasDerivAt (f 0) 0 y) (hd : ∀ j, ∀ y ∈ Ioo (x - ρ) (x + ρ), HasDerivAt (f (j + 1)) (F j y) y)
    (hb : ∀ j, ∀ y ∈ Ioo (x - ρ) (x + ρ), ‖f j y‖ ≤ A ^ j / j.factorial ∧ ‖F j y‖ ≤ C * (A ^ j / j.factorial)) :
    HasDerivAt (fun y => ∑' j, f j y * k ^ j) (k * ∑' j, F j x * k ^ j) x := by
  set g' : ℕ → ℝ → ℂ := fun n y => if n = 0 then 0 else F (n - 1) y * k ^ n
  set u : ℕ → ℝ := fun n => C * ‖k‖ * (A * ‖k‖) ^ (n - 1) / (n - 1).factorial
  have hu : Summable u := by
    refine (summable_nat_add_iff 1).1 ?_
    simpa [u, mul_div_assoc] using (summable_exp_bound (A * ‖k‖)).mul_left (C * ‖k‖)
  have hxt : x ∈ Ioo (x - ρ) (x + ρ) := ⟨by linarith, by linarith⟩
  have key := hasDerivAt_tsum_of_isPreconnected (g := fun n y => f n y * k ^ n) (g' := g') hu isOpen_Ioo
    isPreconnected_Ioo (fun n y hy => by
      rcases n with _ | n
      · rw [show g' 0 y = 0 * k ^ 0 by simp [g']]; exact (hd0 y).mul_const _
      · rw [show g' (n + 1) y = F n y * k ^ (n + 1) by simp [g']]; exact (hd n y ‹_›).mul_const _)
    (fun n y hy => by
      rcases n with _ | n
      · have : 0 ≤ u 0 := by simp only [u, Nat.zero_sub, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]; positivity
        simpa [g'] using this
      · simp only [g', u, Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero n)]
        rw [norm_mul, norm_pow, pow_succ]
        calc ‖F n y‖ * (‖k‖ ^ n * ‖k‖) ≤ C * (A ^ n / n.factorial) * (‖k‖ ^ n * ‖k‖) := by
              gcongr; exact (hb n y hy).2
          _ = _ := by ring)
    hxt (by
      have hs := (summable_exp_bound (A * ‖k‖))
      refine Summable.of_norm_bounded hs fun j => norm_term_le (hb j x hxt).1) hxt
  have hS : Summable fun n => g' n x := by
    refine Summable.of_norm_bounded hu fun n => ?_
    rcases n with _ | n
    · have : 0 ≤ u 0 := by simp only [u, Nat.zero_sub, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]; positivity
      simpa [g'] using this
    · simp only [g', u, Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero n)]
      rw [norm_mul, norm_pow, pow_succ]
      calc ‖F n x‖ * (‖k‖ ^ n * ‖k‖) ≤ C * (A ^ n / n.factorial) * (‖k‖ ^ n * ‖k‖) := by
            gcongr; exact (hb n x hxt).2
        _ = _ := by ring
  have e : ∑' n, g' n x = k * ∑' j, F j x * k ^ j := by
    rw [hS.tsum_eq_zero_add]
    simp only [g', if_pos rfl, zero_add, Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero _)]
    rw [← tsum_mul_left]; congr 1; funext j; ring
  rw [← e]; exact key

variable {N : ℝ}

lemma coef_le' (hq : Continuous q) (hN : 1 ≤ N) (hqN : ∀ t, |1 + q t| ≤ N) {x : ℝ} (hx : x < 1) (j : ℕ) :
    ∀ y ∈ Ioo (x - (1 - x)) (x + (1 - x)), ‖ca q j y‖ ≤ (N * (2 - 2 * x)) ^ j / j.factorial ∧
      ‖cb q j y‖ ≤ (N * (2 - 2 * x)) ^ j / j.factorial := by
  intro y hy
  have h := coef_le hq hN hqN j y (by linarith [hy.2])
  have h1 : N * (1 - y) ≤ N * (2 - 2 * x) := by nlinarith [hy.1]
  have h0 : 0 ≤ N * (1 - y) := by nlinarith [hy.2]
  have hp : (N * (1 - y)) ^ j ≤ (N * (2 - 2 * x)) ^ j := pow_le_pow_left₀ h0 h1 j
  exact ⟨h.1.trans (by gcongr), h.2.trans (by gcongr)⟩

/-- `ψ' = kχ` -/
theorem hasDerivAt_psi (hq : Continuous q) (hN : 1 ≤ N) (hqN : ∀ t, |1 + q t| ≤ N) (k : ℂ) {x : ℝ}
    (hx : x < 1) : HasDerivAt (psi q k) (k * chi q k x) x :=
  hasDerivAt_pseries (f := ca q) (F := cb q) (C := 1) (ρ := 1 - x) (by linarith) zero_le_one
    (fun y => hasDerivAt_const y (1:ℂ)) (fun j y _ => hasDerivAt_ca hq j y)
    (fun j y hy => by rw [one_mul]; exact coef_le' hq hN hqN hx j y hy)

/-- `χ' = -k(1+q)ψ` -/
theorem hasDerivAt_chi (hq : Continuous q) (hN : 1 ≤ N) (hqN : ∀ t, |1 + q t| ≤ N) (k : ℂ) {x : ℝ}
    (hx : x < 1) : HasDerivAt (chi q k) (-(k * (((1 + q x : ℝ) : ℂ) * psi q k x))) x := by
  have h := hasDerivAt_pseries (f := cb q) (F := fun j y => -(((1 + q y : ℝ) : ℂ) * ca q j y)) (k := k)
    (C := N) (ρ := 1 - x) (by linarith) (by linarith)
    (fun y => hasDerivAt_const y I) (fun j y _ => hasDerivAt_cb hq j y)
    (fun j y hy => by
      refine ⟨(coef_le' hq hN hqN hx j y hy).2, ?_⟩
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hqN y) (coef_le' hq hN hqN hx j y hy).1 (norm_nonneg _) (by linarith))
  have e : ∑' j, -(((1 + q x : ℝ) : ℂ) * ca q j x) * k ^ j = -((1 + q x : ℝ) : ℂ) * psi q k x := by
    rw [psi, ← tsum_mul_left]; congr 1; funext j; ring
  convert h using 1
  · rfl
  · rw [e]; ring

/-- a power series with coefficients `≤ Aʲ/j!` is entire -/
lemma differentiable_pseries {c : ℕ → ℂ} {A : ℝ} (hA : 0 ≤ A) (hc : ∀ j, ‖c j‖ ≤ A ^ j / j.factorial) :
    Differentiable ℂ fun k => ∑' j, c j * k ^ j := by
  intro k0
  set R := ‖k0‖ + 1
  have hR : 0 ≤ R := by positivity
  refine (differentiableOn_tsum_of_summable_norm (u := fun j => (A * R) ^ j / j.factorial)
    (U := Metric.ball (0:ℂ) R) (F := fun j k => c j * k ^ j)
    (summable_exp_bound _) (fun j => ((differentiable_id.pow j).const_mul (c j)).differentiableOn)
    Metric.isOpen_ball fun j w hw => ?_).differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [R]))
  refine (norm_term_le (hc j)).trans ?_
  have : ‖w‖ ≤ R := by have := Metric.mem_ball.1 hw; simp at this; linarith
  gcongr

/-- joint continuity of a power series with continuous coefficients `≤ Aʲ/j!` on `s` -/
lemma continuousOn_pseries {c : ℕ → ℝ → ℂ} {s : Set ℝ} {A : ℝ} (hA : 0 ≤ A) (hc : ∀ j, ContinuousOn (c j) s)
    (hb : ∀ j, ∀ x ∈ s, ‖c j x‖ ≤ A ^ j / j.factorial) :
    ContinuousOn (fun z : ℝ × ℂ => ∑' j, c j z.1 * z.2 ^ j) (s ×ˢ univ) := by
  intro z hz
  set R := ‖z.2‖ + 1
  have hR : 0 ≤ R := by positivity
  have h1 : ContinuousOn (fun z : ℝ × ℂ => ∑' j, c j z.1 * z.2 ^ j) (s ×ˢ Metric.ball 0 R) := by
    refine continuousOn_tsum (u := fun j => (A * R) ^ j / j.factorial)
      (f := fun j (z : ℝ × ℂ) => c j z.1 * z.2 ^ j) (s := s ×ˢ Metric.ball (0:ℂ) R) (fun j => ?_) (summable_exp_bound _)
      fun j w hw => ?_
    · exact ((hc j).comp continuousOn_fst fun (w : ℝ × ℂ) (hw : w ∈ s ×ˢ Metric.ball (0:ℂ) R) => hw.1).mul
        ((continuous_snd.pow j).continuousOn)
    · refine (norm_term_le (hb j w.1 hw.1)).trans ?_
      have : ‖w.2‖ ≤ R := by have := Metric.mem_ball.1 hw.2; simp at this; linarith
      gcongr
  have hmem : s ×ˢ Metric.ball 0 R ∈ 𝓝[s ×ˢ univ] z := by
    have : s ×ˢ Metric.ball (0:ℂ) R = (s ×ˢ univ) ∩ (univ ×ˢ Metric.ball 0 R) := by
      ext w; simp [and_comm]
    rw [this]
    exact inter_mem_nhdsWithin _ ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds ⟨trivial, by simp [R]⟩)
  exact (h1 z ⟨hz.1, by simp [R]⟩).mono_of_mem_nhdsWithin hmem

lemma coef_le01 (hq : Continuous q) (hN : 1 ≤ N) (hqN : ∀ t, |1 + q t| ≤ N) (j : ℕ) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) : ‖ca q j x‖ ≤ N ^ j / j.factorial ∧ ‖cb q j x‖ ≤ N ^ j / j.factorial := by
  have h := coef_le hq hN hqN j x hx.2
  have hp : (N * (1 - x)) ^ j ≤ N ^ j :=
    pow_le_pow_left₀ (by nlinarith [hx.2]) (by nlinarith [hx.1]) j
  exact ⟨h.1.trans (by gcongr), h.2.trans (by gcongr)⟩

theorem differentiable_psi (hq : Continuous q) (hN : 1 ≤ N) (hqN : ∀ t, |1 + q t| ≤ N) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) : Differentiable ℂ fun k => psi q k x :=
  differentiable_pseries (by linarith) fun j => (coef_le01 hq hN hqN j hx).1

theorem differentiable_chi (hq : Continuous q) (hN : 1 ≤ N) (hqN : ∀ t, |1 + q t| ≤ N) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) : Differentiable ℂ fun k => chi q k x :=
  differentiable_pseries (by linarith) fun j => (coef_le01 hq hN hqN j hx).2

theorem continuousOn_psi (hq : Continuous q) (hN : 1 ≤ N) (hqN : ∀ t, |1 + q t| ≤ N) :
    ContinuousOn (fun z : ℝ × ℂ => psi q z.2 z.1) (Icc 0 1 ×ˢ univ) :=
  continuousOn_pseries (c := ca q) (by linarith) (fun j => (continuous_coef hq j).1.continuousOn)
    fun j x hx => (coef_le01 hq hN hqN j hx).1

theorem continuousOn_chi (hq : Continuous q) (hN : 1 ≤ N) (hqN : ∀ t, |1 + q t| ≤ N) :
    ContinuousOn (fun z : ℝ × ℂ => chi q z.2 z.1) (Icc 0 1 ×ˢ univ) :=
  continuousOn_pseries (c := cb q) (by linarith) (fun j => (continuous_coef hq j).2.continuousOn)
    fun j x hx => (coef_le01 hq hN hqN j hx).2

lemma continuousOn_psi_x (hq : Continuous q) (hN : 1 ≤ N) (hqN : ∀ t, |1 + q t| ≤ N) (k : ℂ) :
    ContinuousOn (psi q k) (Icc 0 1) :=
  continuousOn_tsum (u := fun j => (N * ‖k‖) ^ j / j.factorial) (f := fun j x => ca q j x * k ^ j)
    (fun j => ((continuous_coef hq j).1.mul continuous_const).continuousOn) (summable_exp_bound _)
    fun j x hx => norm_term_le (coef_le01 hq hN hqN j hx).1

lemma continuousOn_chi_x (hq : Continuous q) (hN : 1 ≤ N) (hqN : ∀ t, |1 + q t| ≤ N) (k : ℂ) :
    ContinuousOn (chi q k) (Icc 0 1) :=
  continuousOn_tsum (u := fun j => (N * ‖k‖) ^ j / j.factorial) (f := fun j x => cb q j x * k ^ j)
    (fun j => ((continuous_coef hq j).2.mul continuous_const).continuousOn) (summable_exp_bound _)
    fun j x hx => norm_term_le (coef_le01 hq hN hqN j hx).2

open scoped ComplexConjugate

/-- the flux-type quantity `g = Im(ψ̄χ)` is nonincreasing for `Im k ≥ 0`: its derivative is
`-Im k (|χ|² + (1+q)|ψ|²)` -/
lemma hasDerivAt_g (hq : Continuous q) (hN : 1 ≤ N) (hqN : ∀ t, |1 + q t| ≤ N) (k : ℂ) {x : ℝ}
    (hx : x < 1) : HasDerivAt (fun y => (conj (psi q k y) * chi q k y).im)
      (-k.im * (‖chi q k x‖ ^ 2 + (1 + q x) * ‖psi q k x‖ ^ 2)) x := by
  have h1 := (HasDerivAt.star (hasDerivAt_psi hq hN hqN k hx)).mul (hasDerivAt_chi hq hN hqN k hx)
  have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h1
  convert h2 using 1
  · funext y; rfl
  simp only [Function.comp_def, Complex.imCLM_apply]
  rw [show (star (k * chi q k x) * chi q k x + star (psi q k x) * -(k * (((1 + q x : ℝ) : ℂ) * psi q k x)))
      = conj k * (conj (chi q k x) * chi q k x) - k * ((1 + q x : ℝ) : ℂ) * (conj (psi q k x) * psi q k x) by
    simp only [star_mul', Complex.star_def]; ring]
  rw [Complex.conj_mul', Complex.conj_mul']
  simp only [Complex.sub_im, Complex.mul_im, Complex.conj_re, Complex.conj_im, ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem g_ge_one (hq : Continuous q) (hN : 1 ≤ N) (hqN : ∀ t, |1 + q t| ≤ N)
    (hpos : ∀ t, 0 ≤ 1 + q t) {k : ℂ} (hk : 0 ≤ k.im) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    1 ≤ (conj (psi q k x) * chi q k x).im := by
  have hc : ContinuousOn (fun y => (conj (psi q k y) * chi q k y).im) (Icc 0 1) :=
    Complex.continuous_im.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn (continuousOn_psi_x hq hN hqN k)).mul
        (continuousOn_chi_x hq hN hqN k))
  have hanti : AntitoneOn (fun y => (conj (psi q k y) * chi q k y).im) (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hc (fun y hy => ?_) fun y hy => ?_
    · rw [interior_Icc] at hy
      exact (hasDerivAt_g hq hN hqN k hy.2).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hy
      rw [(hasDerivAt_g hq hN hqN k hy.2).deriv]
      have := hpos y
      have : 0 ≤ ‖chi q k y‖ ^ 2 + (1 + q y) * ‖psi q k y‖ ^ 2 := by positivity
      nlinarith
  have := hanti hx ⟨zero_le_one, le_rfl⟩ hx.2
  simpa using this

theorem psi_ne_zero (hq : Continuous q) (hN : 1 ≤ N) (hqN : ∀ t, |1 + q t| ≤ N)
    (hpos : ∀ t, 0 ≤ 1 + q t) {k : ℂ} (hk : 0 ≤ k.im) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    psi q k x ≠ 0 := by
  intro h0
  have := g_ge_one hq hN hqN hpos hk hx
  rw [h0] at this; norm_num at this

variable (q)

/-- the impedance `p₊ = φ₊'/(ikφ₊) = χ/(iψ)` -/
noncomputable def pz (k : ℂ) (x : ℝ) : ℂ := chi q k x / (I * psi q k x)

variable {q}

lemma pz_re (k : ℂ) (x : ℝ) (h : psi q k x ≠ 0) :
    (pz q k x).re = (conj (psi q k x) * chi q k x).im / ‖psi q k x‖ ^ 2 := by
  have hn : (‖psi q k x‖ : ℂ) ^ 2 = conj (psi q k x) * psi q k x := by
    rw [mul_comm, Complex.mul_conj']
  have hn0 : ‖psi q k x‖ ≠ 0 := norm_ne_zero_iff.2 h
  have e : pz q k x = (conj (psi q k x) * chi q k x) * (-I) / ((‖psi q k x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; rw [hn, pz]
    have hc : conj (psi q k x) ≠ 0 := by simpa using h
    field_simp
    linear_combination (chi q k x) * Complex.I_sq
  rw [e, Complex.div_ofReal_re]; simp

/-- `Re p₊ ≥ 1/|ψ|² > 0` on `[0,1]` for `Im k ≥ 0` -/
theorem pz_re_ge (hq : Continuous q) (hN : 1 ≤ N) (hqN : ∀ t, |1 + q t| ≤ N)
    (hpos : ∀ t, 0 ≤ 1 + q t) {k : ℂ} (hk : 0 ≤ k.im) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    1 / ‖psi q k x‖ ^ 2 ≤ (pz q k x).re := by
  have h := psi_ne_zero hq hN hqN hpos hk hx
  rw [pz_re k x h]
  have : 0 < ‖psi q k x‖ ^ 2 := by positivity
  exact div_le_div_of_nonneg_right (g_ge_one hq hN hqN hpos hk hx) this.le

/-- the Riccati equation `p₊' = ik(1+q) - ik p₊²` -/
theorem hasDerivAt_pz (hq : Continuous q) (hN : 1 ≤ N) (hqN : ∀ t, |1 + q t| ≤ N) (k : ℂ) {x : ℝ}
    (hx : x < 1) (h : psi q k x ≠ 0) :
    HasDerivAt (pz q k) (I * k * ((1 + q x : ℝ) : ℂ) - I * k * pz q k x ^ 2) x := by
  have hd := (hasDerivAt_chi hq hN hqN k hx).div ((hasDerivAt_psi hq hN hqN k hx).const_mul I)
    (mul_ne_zero I_ne_zero h)
  convert hd using 1
  · funext y; rfl
  rw [pz]
  field_simp
  linear_combination (k * ((1 + q x : ℝ) : ℂ) * psi q k x ^ 2) * Complex.I_sq

end PaperVerify.Chen
