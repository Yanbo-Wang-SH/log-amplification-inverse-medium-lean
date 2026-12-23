import PaperVerify.RLMForward2
import PaperVerify.RLMTOUnique

/-! # paper2: the Liouville transform

The admissible media (`Med`): `q` is `C¹` on `ℝ`, vanishes outside `(0,1)`, `1 + q ≥ μ₀ > 0`, and
`q'', q'''` exist on `(0,1)` and extend continuously to `[0,1]` (so `q''` may jump at `0, 1`,
as in the class `Z` of the paper). The travel time `τ(x) = ∫₀ˣ ν` is a strictly increasing
bijection `ℝ → ℝ` with inverse `X`, `τ = id` on `(-∞,0]`, `τ(x) = T₁ + (x-1)` on `[1,∞)`. -/

open MeasureTheory Set Filter Topology intervalIntegral Complex

namespace PaperVerify.RLM

/-- admissible media -/
structure Med where
  q : ℝ → ℝ
  q1 : ℝ → ℝ
  q2 : ℝ → ℝ
  q3 : ℝ → ℝ
  μ0 : ℝ
  hμ0 : 0 < μ0
  hd : ∀ x, HasDerivAt q (q1 x) x
  hc1 : Continuous q1
  h0 : ∀ t, t ∉ Ioo (0:ℝ) 1 → q t = 0
  hμ : ∀ x, μ0 ≤ 1 + q x
  hd2 : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt q1 (q2 x) x
  hd3 : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt q2 (q3 x) x
  hc2 : ContinuousOn q2 (Icc 0 1)
  hc3 : ContinuousOn q3 (Icc 0 1)
  hm2 : Measurable q2

namespace Med

variable (M : Med)

lemma qc : Continuous M.q := hq_cont M.hμ0 M.hd M.hc1 M.h0 M.hμ

lemma nu_cont : Continuous (nu M.q) := Real.continuous_sqrt.comp (continuous_const.add M.qc)

lemma nu_pos (x : ℝ) : 0 < nu M.q x := PaperVerify.RLM.nu_pos M.hμ0 M.hd M.hc1 M.h0 M.hμ x

lemma nu_eq_one {x : ℝ} (hx : x ∉ Ioo (0:ℝ) 1) : nu M.q x = 1 := by
  simp [nu, M.h0 x hx]

/-- the travel time `τ(x) = ∫₀ˣ ν` -/
noncomputable def tau (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, nu M.q t

/-- `T₁ = τ(1)` -/
noncomputable def T1 : ℝ := M.tau 1

lemma hasDerivAt_tau (x : ℝ) : HasDerivAt M.tau (nu M.q x) x :=
  (M.nu_cont.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma tau_strictMono : StrictMono M.tau :=
  strictMono_of_hasDerivAt_pos M.hasDerivAt_tau M.nu_pos

lemma tau_continuous : Continuous M.tau :=
  continuous_iff_continuousAt.2 fun x => (M.hasDerivAt_tau x).continuousAt

lemma tau_zero : M.tau 0 = 0 := by simp [tau]

lemma tau_of_nonpos {x : ℝ} (hx : x ≤ 0) : M.tau x = x := by
  simp only [tau]
  rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) fun t ht => ?_]
  · simp
  · rw [uIcc_of_ge hx] at ht
    exact M.nu_eq_one fun h => by linarith [h.1, ht.2]

lemma T1_pos : 0 < M.T1 := by
  have := M.tau_strictMono (show (0:ℝ) < 1 by norm_num)
  rwa [M.tau_zero] at this

lemma tau_of_ge {x : ℝ} (hx : 1 ≤ x) : M.tau x = M.T1 + (x - 1) := by
  simp only [tau, T1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1)
    (M.nu_cont.intervalIntegrable _ _) (M.nu_cont.intervalIntegrable _ _)]
  congr 1
  rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) fun t ht => ?_]
  · simp
  · rw [uIcc_of_le hx] at ht
    exact M.nu_eq_one fun h => by linarith [h.2, ht.1]

lemma tau_surjective : Function.Surjective M.tau := by
  intro s
  rcases le_or_gt s 0 with hs | hs
  · exact ⟨s, M.tau_of_nonpos hs⟩
  rcases le_or_gt M.T1 s with hT | hT
  · exact ⟨s - M.T1 + 1, by rw [M.tau_of_ge (by linarith)]; ring⟩
  · have h := intermediate_value_Icc (zero_le_one' ℝ) M.tau_continuous.continuousOn
      (show s ∈ Icc (M.tau 0) (M.tau 1) from ⟨by rw [M.tau_zero]; exact hs.le, hT.le⟩)
    obtain ⟨x, -, hx⟩ := h
    exact ⟨x, hx⟩

/-- `τ` as an order isomorphism -/
noncomputable def tauIso : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective M.tau M.tau_strictMono M.tau_surjective

/-- the inverse `X = τ⁻¹` -/
noncomputable def X (s : ℝ) : ℝ := M.tauIso.symm s

lemma tau_X (s : ℝ) : M.tau (M.X s) = s := M.tauIso.apply_symm_apply s

lemma X_tau (x : ℝ) : M.X (M.tau x) = x := M.tauIso.symm_apply_apply x

lemma X_continuous : Continuous M.X := M.tauIso.symm.continuous

lemma X_strictMono : StrictMono M.X := M.tauIso.symm.strictMono

lemma hasDerivAt_X (s : ℝ) : HasDerivAt M.X (nu M.q (M.X s))⁻¹ s :=
  HasDerivAt.of_local_left_inverse M.X_continuous.continuousAt (M.hasDerivAt_tau (M.X s))
    (M.nu_pos _).ne' (Eventually.of_forall M.tau_X)

lemma X_zero : M.X 0 = 0 := by
  have := M.X_tau 0; rwa [M.tau_zero] at this
lemma X_T1 : M.X M.T1 = 1 := by rw [T1, M.X_tau]

lemma X_mem_Ioo {s : ℝ} (hs : s ∈ Ioo 0 M.T1) : M.X s ∈ Ioo (0:ℝ) 1 := by
  constructor
  · have := M.X_strictMono hs.1; rwa [M.X_zero] at this
  · have := M.X_strictMono hs.2; rwa [M.X_T1] at this

end Med

namespace Med

variable (M : Med)

/-- `w = (1+q)^{1/4}` -/
noncomputable def w (x : ℝ) : ℝ := (1 + M.q x) ^ (1 / 4 : ℝ)

lemma one_add_q_pos (x : ℝ) : 0 < 1 + M.q x := lt_of_lt_of_le M.hμ0 (M.hμ x)

lemma w_pos (x : ℝ) : 0 < M.w x := Real.rpow_pos_of_pos (M.one_add_q_pos x) _

lemma w_pow4 (x : ℝ) : M.w x ^ 4 = 1 + M.q x := by
  rw [w, ← Real.rpow_natCast, ← Real.rpow_mul (M.one_add_q_pos x).le]; norm_num

lemma nu_eq_w2 (x : ℝ) : nu M.q x = M.w x ^ 2 := by
  rw [nu, ← M.w_pow4, show M.w x ^ 4 = (M.w x ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]

lemma hasDerivAt_w (x : ℝ) : HasDerivAt M.w (M.q1 x / (4 * M.w x ^ 3)) x := by
  have h := ((M.hd x).const_add 1).rpow_const (p := 1 / 4) (Or.inl (M.one_add_q_pos x).ne')
  refine h.congr_deriv ?_
  have hw := M.w_pos x
  have e : (1 + M.q x) ^ ((1:ℝ) / 4 - 1) = (M.w x ^ 3)⁻¹ := by
    rw [Real.rpow_sub (M.one_add_q_pos x), Real.rpow_one]
    change M.w x / _ = _
    rw [← M.w_pow4]; field_simp
  rw [e]; field_simp

/-- `V(x) = q''/(4(1+q)²) - 5q'²/(16(1+q)³)` on `(0,1)` -/
noncomputable def Vx (x : ℝ) : ℝ :=
  M.q2 x / (4 * (1 + M.q x) ^ 2) - 5 * M.q1 x ^ 2 / (16 * (1 + M.q x) ^ 3)

/-- `a = q'/(4w⁵)` and its derivative on `(0,1)` -/
noncomputable def a (x : ℝ) : ℝ := M.q1 x / (4 * M.w x ^ 5)
noncomputable def a' (x : ℝ) : ℝ := M.q2 x / (4 * M.w x ^ 5) - 5 * M.q1 x ^ 2 / (16 * M.w x ^ 9)

lemma hasDerivAt_a {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt M.a (M.a' x) x := by
  have hw := M.w_pos x
  have h := (M.hd2 x hx).div (((M.hasDerivAt_w x).pow 5).const_mul 4)
    (by simp only [Pi.pow_apply]; positivity)
  refine h.congr_deriv ?_
  simp only [a', Pi.pow_apply]
  field_simp
  norm_num
  ring

lemma Vx_eq (x : ℝ) : M.Vx x = M.a' x / M.w x ^ 3 := by
  have hw := M.w_pos x
  simp only [Vx, a', ← M.w_pow4]
  field_simp

end Med

/-- `Ψ(x) = c w(x) φ₊(x)` and `Ψ₁ = Ψ'/ν`, `c = e^{-ik(1-T₁)}` -/
noncomputable def Med.Psi (M : Med) (k x : ℝ) : ℂ :=
  cexp (-(I * k * (1 - M.T1))) * (M.w x : ℂ) * jost M.q k x
noncomputable def Med.Psi1 (M : Med) (k x : ℝ) : ℂ :=
  cexp (-(I * k * (1 - M.T1))) * ((M.a x : ℂ) * jost M.q k x + jost' M.q k x / (M.w x : ℂ))

namespace Med

variable (M : Med)

lemma hasDerivAt_Psi (k x : ℝ) : HasDerivAt (M.Psi k) (nu M.q x * M.Psi1 k x) x := by
  have hw := M.w_pos x
  have hwc : (M.w x : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have h := (((M.hasDerivAt_w x).ofReal_comp).const_mul (cexp (-(I * k * (1 - M.T1))))).mul
    (hasDerivAt_jost (k := k) M.qc M.h0 x)
  refine h.congr_deriv ?_
  simp only [Psi1, a, M.nu_eq_w2]
  push_cast
  field_simp

lemma hasDerivAt_Psi1 (k : ℝ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (M.Psi1 k) (nu M.q x * (((M.Vx x : ℝ) : ℂ) - (k:ℂ) ^ 2) * M.Psi k x) x := by
  have hw := M.w_pos x
  have hwc : (M.w x : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have h := ((((M.hasDerivAt_a hx).ofReal_comp).mul (hasDerivAt_jost (k := k) M.qc M.h0 x)).add
    ((hasDerivAt_jost' (k := k) M.qc M.h0 x).div ((M.hasDerivAt_w x).ofReal_comp) hwc)).const_mul
    (cexp (-(I * k * (1 - M.T1))))
  refine h.congr_deriv ?_
  simp only [Psi, a, M.nu_eq_w2, M.Vx_eq, a']
  have h4 := M.w_pow4 x
  have h4c : ((1 + M.q x : ℝ) : ℂ) = (M.w x : ℂ) ^ 4 := by rw [← h4]; push_cast; ring
  push_cast at h4c ⊢
  rw [h4c]
  field_simp
  ring

end Med

namespace Med

variable (M : Med)

lemma q1_zero_of_gt {x : ℝ} (hx : 1 < x) : M.q1 x = 0 := by
  have h0 : M.q =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact M.h0 y fun h => by linarith [h.2, show (1:ℝ) < y from hy]
  exact (M.hd x).unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq h0)

lemma q1_zero_of_lt {x : ℝ} (hx : x < 0) : M.q1 x = 0 := by
  have h0 : M.q =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact M.h0 y fun h => by linarith [h.1, show y < (0:ℝ) from hy]
  exact (M.hd x).unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq h0)

lemma q1_one : M.q1 1 = 0 := by
  have hcl : IsClosed {x | M.q1 x = 0} := isClosed_eq M.hc1 continuous_const
  have hsub : Ioi (1:ℝ) ⊆ {x | M.q1 x = 0} := fun x hx => M.q1_zero_of_gt hx
  have := hcl.closure_subset_iff.2 hsub
  rw [closure_Ioi] at this
  exact this (le_refl (1:ℝ))

lemma q1_zero : M.q1 0 = 0 := by
  have hcl : IsClosed {x | M.q1 x = 0} := isClosed_eq M.hc1 continuous_const
  have hsub : Iio (0:ℝ) ⊆ {x | M.q1 x = 0} := fun x hx => M.q1_zero_of_lt hx
  have := hcl.closure_subset_iff.2 hsub
  rw [closure_Iio] at this
  exact this (le_refl (0:ℝ))

lemma w_eq_one {x : ℝ} (hx : x ∉ Ioo (0:ℝ) 1) : M.w x = 1 := by
  simp [w, M.h0 x hx]

/-- `ψ = Ψ ∘ X`, `ψ₁ = Ψ₁ ∘ X` -/
noncomputable def psi (k s : ℝ) : ℂ := M.Psi k (M.X s)
noncomputable def psi1 (k s : ℝ) : ℂ := M.Psi1 k (M.X s)

lemma hasDerivAt_psi (k s : ℝ) : HasDerivAt (M.psi k) (M.psi1 k s) s := by
  have h := (M.hasDerivAt_Psi k (M.X s)).scomp s (M.hasDerivAt_X s)
  have hn := (M.nu_pos (M.X s)).ne'
  refine h.congr_deriv ?_
  simp only [psi1, Complex.real_smul]
  push_cast
  field_simp

lemma hasDerivAt_psi1 (k : ℝ) {s : ℝ} (hs : s ∈ Ioo 0 M.T1) :
    HasDerivAt (M.psi1 k) ((((M.Vx (M.X s) : ℝ) : ℂ) - (k:ℂ) ^ 2) * M.psi k s) s := by
  have h := (M.hasDerivAt_Psi1 k (M.X_mem_Ioo hs)).scomp s (M.hasDerivAt_X s)
  have hn := (M.nu_pos (M.X s)).ne'
  refine h.congr_deriv ?_
  simp only [psi, Complex.real_smul]
  push_cast
  field_simp

lemma psi_T1 (k : ℝ) : M.psi k M.T1 = cexp (I * k * M.T1) := by
  simp only [psi, Psi, M.X_T1, M.w_eq_one (show (1:ℝ) ∉ Ioo 0 1 by simp),
    jost_of_ge M.qc M.h0 le_rfl]
  push_cast
  rw [mul_one, ← Complex.exp_add]; congr 1; ring

lemma psi1_T1 (k : ℝ) : M.psi1 k M.T1 = I * k * cexp (I * k * M.T1) := by
  simp only [psi1, Psi1, M.X_T1, a, M.q1_one, M.w_eq_one (show (1:ℝ) ∉ Ioo 0 1 by simp),
    jost_of_ge M.qc M.h0 le_rfl, jost'_one]
  push_cast
  simp only [zero_div, zero_mul, div_one, zero_add]
  rw [show cexp (-(I * k * (1 - M.T1))) * (I * k * cexp (I * k)) =
    I * k * (cexp (-(I * k * (1 - M.T1))) * cexp (I * k)) by ring, ← Complex.exp_add]
  congr 2; ring

lemma continuous_Psi1 (k : ℝ) : Continuous (M.Psi1 k) := by
  have hwc : Continuous M.w := continuous_iff_continuousAt.2 fun x => (M.hasDerivAt_w x).continuousAt
  have hac : Continuous M.a := M.hc1.div (continuous_const.mul (hwc.pow 5)) fun x => by
    have := M.w_pos x; positivity
  have hj' : Continuous (jost' M.q k) :=
    continuous_iff_continuousAt.2 fun x => (hasDerivAt_jost' (k := k) M.qc M.h0 x).continuousAt
  unfold Psi1
  exact continuous_const.mul (((Complex.continuous_ofReal.comp hac).mul (continuous_jost M.qc M.h0)).add
    (hj'.div (Complex.continuous_ofReal.comp hwc) fun x => by
      have := M.w_pos x; exact_mod_cast this.ne'))

lemma continuous_psi (k : ℝ) : Continuous (M.psi k) :=
  continuous_iff_continuousAt.2 fun s => (M.hasDerivAt_psi k s).continuousAt

lemma continuous_psi1 (k : ℝ) : Continuous (M.psi1 k) := (M.continuous_Psi1 k).comp M.X_continuous

end Med

/-- the kernel identity `(e^{2ia}-1)/(2ik) · e^{-ikσ} = (sin a / k) e^{-ikτ}`, `a = k(σ-τ)` -/
lemma kernel_identity {k : ℝ} (hk : k ≠ 0) (σ τ : ℝ) :
    (cexp (2 * I * k * (σ - τ)) - 1) / (2 * I * k) * cexp (-(I * k * σ)) =
      (Real.sin (k * (σ - τ)) : ℂ) / k * cexp (-(I * k * τ)) := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  set u := cexp (((k * (σ - τ) : ℝ) : ℂ) * I) with hudef
  have hu : u ≠ 0 := Complex.exp_ne_zero _
  have e1 : cexp (2 * I * k * (σ - τ)) = u ^ 2 := by
    rw [hudef, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have e2 : cexp (-(I * k * σ)) = cexp (-(I * k * τ)) * u⁻¹ := by
    rw [hudef, ← Complex.exp_neg, ← Complex.exp_add]; congr 1; push_cast; ring
  have e3 : (Real.sin (k * (σ - τ)) : ℂ) = (u⁻¹ - u) * I / 2 := by
    rw [ofReal_sin]
    unfold Complex.sin
    rw [hudef, ← Complex.exp_neg, neg_mul]
  rw [e1, e2, e3]
  field_simp
  linear_combination (u ^ 2 - 1) * I_sq

namespace Med

variable (M : Med)

/-- the potential on the `τ` side (zero outside `(0,T₁)`) -/
noncomputable def Vg (s : ℝ) : ℝ := (Ioo 0 M.T1).indicator (fun s => M.Vx (M.X s)) s

lemma Vx_continuousOn : ContinuousOn M.Vx (Icc 0 1) := by
  have hq := M.qc.continuousOn (s := Icc (0:ℝ) 1)
  have hp : ∀ x ∈ Icc (0:ℝ) 1, (0:ℝ) < 1 + M.q x := fun x _ => M.one_add_q_pos x
  have hqc := M.qc
  have hq1 := M.hc1
  have hd2 : ContinuousOn (fun x => 4 * (1 + M.q x) ^ 2) (Icc 0 1) := by fun_prop
  have hd3 : ContinuousOn (fun x => 16 * (1 + M.q x) ^ 3) (Icc 0 1) := by fun_prop
  have hn3 : ContinuousOn (fun x => 5 * M.q1 x ^ 2) (Icc 0 1) := by fun_prop
  exact (M.hc2.div hd2 fun x hx => mul_ne_zero (by norm_num) (pow_ne_zero _ (hp x hx).ne')).sub
    (hn3.div hd3 fun x hx => mul_ne_zero (by norm_num) (pow_ne_zero _ (hp x hx).ne'))

lemma Vg_measurable : Measurable M.Vg := by
  have hVx : Measurable M.Vx := by
    unfold Vx
    exact (M.hm2.div (measurable_const.mul ((measurable_const.add M.qc.measurable).pow_const 2))).sub
      ((measurable_const.mul (M.hc1.measurable.pow_const 2)).div
        (measurable_const.mul ((measurable_const.add M.qc.measurable).pow_const 3)))
  exact (hVx.comp M.X_continuous.measurable).indicator measurableSet_Ioo

lemma Vg_bound : ∃ A, 0 ≤ A ∧ ∀ s, |M.Vg s| ≤ A := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn M.Vx_continuousOn
  refine ⟨max C 0, le_max_right _ _, fun s => ?_⟩
  by_cases hs : s ∈ Ioo 0 M.T1
  · rw [Vg, indicator_of_mem hs]
    exact (Real.norm_eq_abs _ ▸ hC _ (Ioo_subset_Icc_self (M.X_mem_Ioo hs))).trans (le_max_left _ _)
  · rw [Vg, indicator_of_notMem hs, abs_zero]; exact le_max_right _ _

/-- `m(τ) = e^{-ikτ} ψ(τ)` -/
noncomputable def mfun (k s : ℝ) : ℂ := cexp (-(I * k * s)) * M.psi k s

set_option maxHeartbeats 800000 in
/-- **eq:jost for the Liouville-transformed Jost solution** -/
theorem mfun_jost {k : ℝ} (hk : k ≠ 0) {τ : ℝ} (hτ : τ ∈ Icc 0 M.T1) :
    M.mfun k τ = 1 + ∫ σ in Ioc τ M.T1,
      (cexp (2 * I * k * (σ - τ)) - 1) / (2 * I * k) * (M.Vg σ : ℂ) * M.mfun k σ := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  set f : ℝ → ℂ := fun σ => (Real.sin (k * (σ - τ)) : ℂ) * M.psi1 k σ -
    k * (Real.cos (k * (σ - τ)) : ℂ) * M.psi k σ
  set f' : ℝ → ℂ := fun σ => (Real.sin (k * (σ - τ)) : ℂ) * ((M.Vg σ : ℂ) * M.psi k σ)
  have hsd : ∀ σ, HasDerivAt (fun σ : ℝ => (Real.sin (k * (σ - τ)) : ℂ))
      ((k : ℂ) * (Real.cos (k * (σ - τ)) : ℂ)) σ := by
    intro σ
    have := ((Real.hasDerivAt_sin _).comp σ (((hasDerivAt_id σ).sub_const τ).const_mul k)).ofReal_comp
    refine this.congr_deriv ?_; simp only [id]; push_cast; ring_nf
  have hcd : ∀ σ, HasDerivAt (fun σ : ℝ => (Real.cos (k * (σ - τ)) : ℂ))
      (-(k : ℂ) * (Real.sin (k * (σ - τ)) : ℂ)) σ := by
    intro σ
    have := ((Real.hasDerivAt_cos _).comp σ (((hasDerivAt_id σ).sub_const τ).const_mul k)).ofReal_comp
    refine this.congr_deriv ?_; simp only [id]; push_cast; ring_nf
  have hfd : ∀ σ ∈ Ioo τ M.T1, HasDerivAt f (f' σ) σ := by
    intro σ hσ
    have hσ0 : σ ∈ Ioo 0 M.T1 := ⟨lt_of_le_of_lt hτ.1 hσ.1, hσ.2⟩
    have h := ((hsd σ).mul (M.hasDerivAt_psi1 k hσ0)).sub
      (((hcd σ).const_mul (k : ℂ)).mul (M.hasDerivAt_psi k σ))
    refine h.congr_deriv ?_
    simp only [f', Vg, indicator_of_mem hσ0]
    ring
  have hfc : Continuous f := by
    have h1 : Continuous fun σ : ℝ => (Real.sin (k * (σ - τ)) : ℂ) :=
      continuous_iff_continuousAt.2 fun σ => (hsd σ).continuousAt
    have h2 : Continuous fun σ : ℝ => (Real.cos (k * (σ - τ)) : ℂ) :=
      continuous_iff_continuousAt.2 fun σ => (hcd σ).continuousAt
    exact (h1.mul (M.continuous_psi1 k)).sub ((continuous_const.mul h2).mul (M.continuous_psi k))
  obtain ⟨A, hA0, hA⟩ := M.Vg_bound
  have hf'i : IntervalIntegrable f' volume τ M.T1 := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.2).2 ?_
    obtain ⟨P, hP⟩ := (isCompact_Icc (a := τ) (b := M.T1)).exists_bound_of_continuousOn
      (M.continuous_psi k).continuousOn
    refine Measure.integrableOn_of_bounded (M := A * P) measure_Ioc_lt_top.ne ?_ ?_
    · exact ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).measurable.mul
        ((Complex.measurable_ofReal.comp M.Vg_measurable).mul
          (M.continuous_psi k).measurable)).aestronglyMeasurable
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun σ hσ => ?_
      simp only [f']
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 := Real.abs_sin_le_one (k * (σ - τ))
      have h2 := hA σ
      have h3 := hP σ ⟨hσ.1.le, hσ.2⟩
      have hP0 : 0 ≤ P := (norm_nonneg _).trans h3
      calc |Real.sin (k * (σ - τ))| * (|M.Vg σ| * ‖M.psi k σ‖) ≤ 1 * (A * P) := by gcongr
        _ = A * P := one_mul _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.2 hfc.continuousOn hfd hf'i
  -- endpoint values
  have hfT : f M.T1 = -(k : ℂ) * cexp (I * k * τ) := by
    simp only [f, M.psi_T1, M.psi1_T1]
    rw [ofReal_sin, ofReal_cos]
    have e5 : cexp (-((k * (M.T1 - τ) : ℝ) : ℂ) * I) =
        Complex.cos ((k * (M.T1 - τ) : ℝ) : ℂ) - Complex.sin ((k * (M.T1 - τ) : ℝ) : ℂ) * I := by
      rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
    have e6 : cexp (I * k * τ) = cexp (I * k * M.T1) * cexp (-((k * (M.T1 - τ) : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [e6, e5]
    ring
  have hfτ : f τ = -(k : ℂ) * M.psi k τ := by simp [f]
  rw [← intervalIntegral.integral_of_le hτ.2]
  have hpt : ∀ σ : ℝ, (cexp (2 * I * k * (σ - τ)) - 1) / (2 * I * k) * (M.Vg σ : ℂ) * M.mfun k σ =
      cexp (-(I * k * τ)) / k * f' σ := by
    intro σ
    have hki := kernel_identity hk σ τ
    simp only [mfun, f']
    calc (cexp (2 * I * k * (σ - τ)) - 1) / (2 * I * k) * (M.Vg σ : ℂ) * (cexp (-(I * k * σ)) * M.psi k σ)
        = ((cexp (2 * I * k * (σ - τ)) - 1) / (2 * I * k) * cexp (-(I * k * σ))) *
            ((M.Vg σ : ℂ) * M.psi k σ) := by ring
      _ = ((Real.sin (k * (σ - τ)) : ℂ) / k * cexp (-(I * k * τ))) * ((M.Vg σ : ℂ) * M.psi k σ) := by
          rw [hki]
      _ = _ := by ring
  rw [intervalIntegral.integral_congr (fun σ _ => hpt σ), intervalIntegral.integral_const_mul, hftc,
    hfT, hfτ]
  simp only [mfun]
  have he : cexp (-(I * k * τ)) * cexp (I * k * τ) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  field_simp
  linear_combination he

end Med

namespace Med

variable (M : Med)

lemma continuous_mfun (k : ℝ) : Continuous (M.mfun k) :=
  (by fun_prop : Continuous fun s : ℝ => cexp (-(I * k * s))).mul (M.continuous_psi k)

/-- **Liouville + transformation operator**: `e^{-iks} ψ(s) = m̃(s)` on `[0, T₁]` -/
theorem mfun_eq_mt {k : ℝ} (hk : k ≠ 0) {s : ℝ} (hs : s ∈ Icc 0 M.T1) :
    M.mfun k s = PaperVerify.TransOp.mt M.Vg M.T1 k s := by
  obtain ⟨A, hA0, hA⟩ := M.Vg_bound
  obtain ⟨P, hP⟩ := (isCompact_Icc (a := (0:ℝ)) (b := M.T1)).exists_bound_of_continuousOn
    (M.continuous_mfun k).continuousOn
  exact PaperVerify.TransOp.jost_eq_mt hA0 M.Vg_measurable hA hk M.T1_pos.le
    (M.continuous_mfun k).measurable hP (fun τ hτ => M.mfun_jost hk hτ) s hs

lemma psi_eq_mt {k : ℝ} (hk : k ≠ 0) {s : ℝ} (hs : s ∈ Icc 0 M.T1) :
    M.psi k s = cexp (I * k * s) * PaperVerify.TransOp.mt M.Vg M.T1 k s := by
  rw [← M.mfun_eq_mt hk hs, mfun, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
    one_mul]

lemma Psi_eq_psi_tau (k x : ℝ) : M.Psi k x = M.psi k (M.tau x) := by
  simp [psi, M.X_tau]

end Med

end PaperVerify.RLM
