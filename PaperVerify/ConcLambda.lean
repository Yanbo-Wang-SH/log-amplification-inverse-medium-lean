import PaperVerify.KernelOp
import PaperVerify.ConcPlancherel
import PaperVerify.NormAttain

/-! # paper2, lem:conc — `λ₀(T) < 1`

For `T > 0` there is `λ₀ < 1` with `∫_{-1}^{1} |Ĝ|² ≤ λ₀ ∫_ℝ |Ĝ|²` for all `G ∈ L²(0,T)`,
where `Ĝ(k) = ∫₀ᵀ G(θ) e^{2ikθ} dθ`. Proof: `G ↦ 1_{(-1,1)} Ĝ` is a compact operator
(uniform Taylor approximation of the kernel by finite-rank kernels), `‖AG‖² < π‖G‖²` for `G ≠ 0`
(Plancherel + uniqueness), and compact operators attain their norm. -/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal Real

namespace PaperVerify.ConcLambda

open KernelOp

variable {T : ℝ}

/-- The measure on `(0,T]`. -/
noncomputable abbrev μT (T : ℝ) : Measure ℝ := volume.restrict (Ioc (0:ℝ) T)

/-- `L²(0,T)`. -/
noncomputable abbrev H (T : ℝ) := Lp ℂ 2 (μT T)

lemma memH {h : ℝ → ℂ} (hc : Continuous h) : MemLp h 2 (μT T) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
    hc.continuousOn
  refine MemLp.of_bound hc.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with k hk
  exact hC k (Ioc_subset_Icc_self hk)

/-- The (conjugated) kernel `θ ↦ e^{-2ikθ}`. -/
noncomputable def ek (k : ℝ) : ℝ → ℂ := fun θ => Complex.exp (-(2 * Complex.I * k * θ))

lemma continuous_ek (k : ℝ) : Continuous (ek k) := by unfold ek; fun_prop

noncomputable def φ (T : ℝ) (k : ℝ) : H T := (memH (T := T) (continuous_ek k)).toLp _

/-- `⟪φ_k, G⟫ = ∫ e^{2ikθ} G(θ)`. -/
lemma inner_φ (k : ℝ) (G : H T) :
    ⟪φ T k, G⟫_ℂ = ∫ θ in Ioc 0 T, Complex.exp (2 * Complex.I * k * θ) * (G : ℝ → ℂ) θ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memH (T := T) (continuous_ek k))] with θ hθ
  show ⟪((memH (T := T) (continuous_ek k)).toLp _ : ℝ → ℂ) θ, _⟫_ℂ = _
  rw [hθ, ek, RCLike.inner_apply, ← Complex.exp_conj]
  rw [mul_comm]
  congr 2
  simp [map_neg, map_mul, Complex.conj_ofReal]
  left; left
  exact Complex.conj_ofNat 2

lemma norm_cexp_I_sub (x y : ℝ) :
    ‖Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I)‖ ≤ |x - y| := by
  have e : Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I)
      = Complex.exp (y * Complex.I) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq (Real.norm_eq_abs _))

lemma norm_φ_sub_le (hT : 0 ≤ T) (k k' : ℝ) :
    ‖φ T k - φ T k'‖ ≤ measureUnivNNReal (μT T) ^ (2:ℝ≥0∞).toReal⁻¹ * (2 * T * |k - k'|) := by
  unfold φ
  rw [← MemLp.toLp_sub]
  apply Lp.norm_le_of_ae_bound (by positivity)
  filter_upwards [MemLp.coeFn_toLp ((memH (T := T) (continuous_ek k)).sub
    (memH (T := T) (continuous_ek k'))), ae_restrict_mem measurableSet_Ioc] with θ hθ hθI
  rw [hθ]
  simp only [Pi.sub_apply, ek]
  have h := norm_cexp_I_sub (-(2 * k * θ)) (-(2 * k' * θ))
  have e1 : -(2 * Complex.I * k * θ) = ((-(2 * k * θ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have e2 : -(2 * Complex.I * k' * θ) = ((-(2 * k' * θ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e1, e2]
  refine h.trans ?_
  have : -(2 * k * θ) - -(2 * k' * θ) = -(2 * θ) * (k - k') := by ring
  rw [this, abs_mul, abs_neg, abs_of_nonneg (by linarith [hθI.1] : (0:ℝ) ≤ 2 * θ)]
  have := hθI.2
  nlinarith [abs_nonneg (k - k')]

lemma continuous_φ (hT : 0 ≤ T) : Continuous (φ T) := by
  set C := measureUnivNNReal (μT T) ^ (2:ℝ≥0∞).toReal⁻¹ * (2 * T)
  have hC : 0 ≤ C := by positivity
  apply LipschitzWith.continuous (K := ⟨C, hC⟩)
  apply LipschitzWith.of_dist_le_mul
  intro k k'
  rw [dist_eq_norm, Real.dist_eq]
  have := norm_φ_sub_le hT k k'
  show _ ≤ C * |k - k'|
  calc _ ≤ _ := this
    _ = C * |k - k'| := by simp only [C]; ring

lemma norm_φ_le (k : ℝ) : ‖φ T k‖ ≤ measureUnivNNReal (μT T) ^ (2:ℝ≥0∞).toReal⁻¹ * 1 := by
  apply Lp.norm_le_of_ae_bound zero_le_one
  filter_upwards [MemLp.coeFn_toLp (memH (T := T) (continuous_ek k))] with θ hθ
  show ‖((memH (T := T) (continuous_ek k)).toLp _ : ℝ → ℂ) θ‖ ≤ 1
  rw [hθ, ek, Complex.norm_exp]
  simp

lemma coeFn_fsum {μ : Measure ℝ} {N : ℕ} (a : Fin N → ℂ) (g : Fin N → Lp ℂ 2 μ) :
    ⇑(∑ n, a n • g n) =ᵐ[μ] fun x => ∑ n, a n * (g n : ℝ → ℂ) x := by
  suffices h : ∀ s : Finset (Fin N),
      ⇑(∑ n ∈ s, a n • g n) =ᵐ[μ] fun x => ∑ n ∈ s, a n * (g n : ℝ → ℂ) x from h _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | insert n s hn ih =>
    simp only [Finset.sum_insert hn]
    filter_upwards [Lp.coeFn_add (a n • g n) (∑ n ∈ s, a n • g n), Lp.coeFn_smul (a n) (g n),
      ih] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, smul_eq_mul]

/-- Monomials `θ ↦ θⁿ` in `L²(0,T)`. -/
noncomputable def pm (T : ℝ) (n : ℕ) : H T :=
  (memH (T := T) (by fun_prop : Continuous fun θ : ℝ => (θ : ℂ) ^ n)).toLp _

/-- Taylor coefficients. -/
noncomputable def cc (n : ℕ) (k : ℝ) : ℂ := (-(2 * Complex.I * k)) ^ n / n.factorial

lemma continuous_cc (n : ℕ) : Continuous (cc n) := by unfold cc; fun_prop

/-- Finite-rank approximations. -/
noncomputable def φN (T : ℝ) (N : ℕ) (k : ℝ) : H T := ∑ n : Fin N, cc n k • pm T n

lemma continuous_φN (N : ℕ) : Continuous (φN T N) := by
  unfold φN
  exact continuous_finsetSum _ fun n _ => (continuous_cc n).smul continuous_const

/-- The Taylor remainder bound. -/
lemma norm_φ_sub_φN_le (hT : 0 ≤ T) {N : ℕ} (hN : 4 * T ≤ N + 1) {k : ℝ}
    (hk : k ∈ Ioo (-1:ℝ) 1) :
    ‖φ T k - φN T N k‖ ≤
      measureUnivNNReal (μT T) ^ (2:ℝ≥0∞).toReal⁻¹ * ((2 * T) ^ N / N.factorial * 2) := by
  apply Lp.norm_le_of_ae_bound (by positivity)
  filter_upwards [Lp.coeFn_sub (φ T k) (φN T N k), MemLp.coeFn_toLp (memH (T := T) (continuous_ek k)),
    coeFn_fsum (fun n : Fin N => cc n k) (fun n => pm T n),
    ae_all_iff.2 fun n : Fin N => MemLp.coeFn_toLp
      (memH (T := T) (by fun_prop : Continuous fun θ : ℝ => (θ : ℂ) ^ (n:ℕ))),
    ae_restrict_mem measurableSet_Ioc] with θ h1 h2 h3 h4 hθ
  rw [h1, Pi.sub_apply]
  have e2 : (φ T k : ℝ → ℂ) θ = ek k θ := h2
  have e3 : (φN T N k : ℝ → ℂ) θ = ∑ n : Fin N, cc n k * (θ : ℂ) ^ (n:ℕ) := by
    unfold φN; rw [h3]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold pm; rw [h4 n]
  rw [e2, e3]
  set x : ℂ := -(2 * Complex.I * k * θ)
  have hxn : ‖x‖ = 2 * |k| * θ := by
    simp only [x, norm_neg, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_eq_abs, mul_one, abs_of_pos hθ.1]
  have hk1 : |k| ≤ 1 := abs_le.2 ⟨hk.1.le, hk.2.le⟩
  have hx2T : ‖x‖ ≤ 2 * T := by
    rw [hxn]; nlinarith [hθ.1, hθ.2, abs_nonneg k]
  have hsum : ∑ n : Fin N, cc n k * (θ : ℂ) ^ (n:ℕ) = ∑ m ∈ Finset.range N, x ^ m / m.factorial := by
    rw [Fin.sum_univ_eq_sum_range (fun m => cc m k * (θ : ℂ) ^ m)]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [cc, x]; rw [div_mul_eq_mul_div]; congr 1
    rw [← mul_pow]; congr 1; ring
  rw [hsum]
  have hx : ‖x‖ / (N.succ : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; push_cast; linarith
  refine (Complex.exp_bound' hx).trans ?_
  gcongr

lemma norm_cc_le (n : ℕ) {k : ℝ} (hk : k ∈ Ioo (-1:ℝ) 1) : ‖cc n k‖ ≤ 2 ^ n / n.factorial := by
  have hk1 : |k| ≤ 1 := abs_le.2 ⟨hk.1.le, hk.2.le⟩
  unfold cc
  rw [norm_div, norm_pow, norm_neg, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
    Complex.norm_ofNat, Complex.norm_natCast, mul_one, Real.norm_eq_abs]
  gcongr
  nlinarith

/-- The concentration operator `A G = 1_{(-1,1)} Ĝ`. -/
noncomputable def A (hT : 0 ≤ T) : H T →L[ℂ] K :=
  KernelOp.T (φ T) (continuous_φ hT) (by positivity : (0:ℝ) ≤
    measureUnivNNReal (μT T) ^ (2:ℝ≥0∞).toReal⁻¹ * 1) (fun k _ => norm_φ_le k)

lemma BN_nonneg (N : ℕ) : 0 ≤ ∑ n : Fin N, (2:ℝ) ^ (n:ℕ) / (n:ℕ).factorial * ‖pm T n‖ :=
  Finset.sum_nonneg fun n _ => by positivity

lemma norm_φN_le (N : ℕ) : ∀ k ∈ Ioo (-1:ℝ) 1,
    ‖φN T N k‖ ≤ ∑ n : Fin N, (2:ℝ) ^ (n:ℕ) / (n:ℕ).factorial * ‖pm T n‖ := by
  intro k hk
  unfold φN
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_smul]
  gcongr
  exact norm_cc_le n hk

noncomputable def AN (T : ℝ) (N : ℕ) : H T →L[ℂ] K :=
  KernelOp.T (φN T N) (continuous_φN N) (BN_nonneg N) (norm_φN_le N)

lemma isCompact_AN (N : ℕ) : IsCompactOperator (AN T N) :=
  KernelOp.isCompact_T_finite (fun n : Fin N => cc n) (fun n => continuous_cc n)
    (fun n => pm T n) (continuous_φN N) (BN_nonneg N) (norm_φN_le N)

lemma isCompact_A (hT : 0 ≤ T) : IsCompactOperator (A hT) := by
  apply isCompactOperator_of_tendsto (l := atTop) (F := fun N => AN T N) _
    (Eventually.of_forall fun N => isCompact_AN N)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set c := measureUnivNNReal ν ^ (2:ℝ≥0∞).toReal⁻¹ *
    measureUnivNNReal (μT T) ^ (2:ℝ≥0∞).toReal⁻¹
  have hlim : Tendsto (fun N : ℕ => c * ((2 * T) ^ N / N.factorial * 2)) atTop (𝓝 0) := by
    have h1 := ((FloorSemiring.tendsto_pow_div_factorial_atTop (2 * T)).mul_const (2:ℝ)).const_mul
      (c:ℝ)
    rw [zero_mul, mul_zero] at h1
    exact h1
  refine squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _) ?_ hlim
  obtain ⟨N0, hN0⟩ := exists_nat_ge (4 * T)
  filter_upwards [eventually_ge_atTop N0] with N hN
  have hNT : 4 * T ≤ N + 1 := by
    have : (N0:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have := KernelOp.norm_T_sub_le (φN T N) (φ T) (continuous_φN N) (continuous_φ hT)
    (BN_nonneg N) (norm_φN_le N) (by positivity : (0:ℝ) ≤
      measureUnivNNReal (μT T) ^ (2:ℝ≥0∞).toReal⁻¹ * 1) (fun k _ => norm_φ_le k)
    (by positivity : (0:ℝ) ≤ measureUnivNNReal (μT T) ^ (2:ℝ≥0∞).toReal⁻¹ *
      ((2 * T) ^ N / N.factorial * 2))
    (fun k hk => by rw [norm_sub_rev]; exact norm_φ_sub_φN_le hT hNT hk)
  refine this.trans (le_of_eq ?_)
  simp only [c]; push_cast; ring

lemma Lnorm_sq {μ : Measure ℝ} (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖(f : ℝ → ℂ) x‖ ^ 2 ∂μ := by
  have h := @norm_sq_eq_re_inner ℂ _ _ _ _ f
  rw [h, MeasureTheory.L2.inner_def]
  rw [← integral_re (L2.integrable_inner f f)]
  congr 1; ext x
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

lemma F_eq_inner (hT : 0 ≤ T) (G : H T) (k : ℝ) :
    ConcUnique.F T (G : ℝ → ℂ) k = ⟪φ T k, G⟫_ℂ := by
  rw [inner_φ, ConcUnique.F, intervalIntegral.integral_of_le hT]

lemma intervalIntegrable_H (hT : 0 ≤ T) (G : H T) :
    IntervalIntegrable (G : ℝ → ℂ) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  exact (Lp.memLp G).integrable (by norm_num)

lemma memLp_indicator_H (G : H T) : MemLp ((Ioc 0 T).indicator (G : ℝ → ℂ)) 2 := by
  rw [memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet]
  exact Lp.memLp G

lemma continuous_F (hT : 0 ≤ T) (G : H T) :
    Continuous fun k : ℝ => ConcUnique.F T (G : ℝ → ℂ) k :=
  (ConcUnique.differentiable_F hT (intervalIntegrable_H hT G)).continuous.comp
    Complex.continuous_ofReal

lemma normA_sq (hT : 0 ≤ T) (G : H T) :
    ‖A hT G‖ ^ 2 = ∫ k in Ioo (-1:ℝ) 1, ‖ConcUnique.F T (G : ℝ → ℂ) k‖ ^ 2 := by
  rw [Lnorm_sq]
  refine integral_congr_ae ?_
  filter_upwards [KernelOp.T_apply_ae (φ T) (continuous_φ hT) (by positivity : (0:ℝ) ≤
    measureUnivNNReal (μT T) ^ (2:ℝ≥0∞).toReal⁻¹ * 1) (fun k _ => norm_φ_le k) G] with k hk
  show ‖(A hT G : ℝ → ℂ) k‖ ^ 2 = _
  unfold A; rw [hk, F_eq_inner hT]

lemma normG_sq (G : H T) : ‖G‖ ^ 2 = ∫ θ in Ioc 0 T, ‖(G : ℝ → ℂ) θ‖ ^ 2 := Lnorm_sq G

/-- `‖A G‖² < π‖G‖²` for `G ≠ 0`. -/
lemma normA_sq_lt (hT : 0 ≤ T) {G : H T} (hG : G ≠ 0) : ‖A hT G‖ ^ 2 < π * ‖G‖ ^ 2 := by
  set I : ℝ → ℝ := fun k => ‖ConcUnique.F T (G : ℝ → ℂ) k‖ ^ 2
  have hpl := ConcUnique.conc_plancherel hT (intervalIntegrable_H hT G) (memLp_indicator_H G)
  have hGpos : 0 < ‖G‖ := norm_pos_iff.2 hG
  rw [normA_sq, normG_sq, ← hpl]
  have hIc : Continuous I := (continuous_F hT G).norm.pow 2
  have hI0 : ∀ k, 0 ≤ I k := fun k => by positivity
  have hint : Integrable I := by
    by_contra hni
    have h0 : ∫ k, I k = 0 := integral_undef hni
    have : π * ‖G‖ ^ 2 = 0 := by rw [normG_sq, ← hpl]; exact h0
    have : 0 < π * ‖G‖ ^ 2 := by positivity
    linarith
  rw [← integral_add_compl measurableSet_Ioo hint]
  by_contra hle
  push Not at hle
  have hc0 : ∫ k in (Ioo (-1:ℝ) 1)ᶜ, I k = 0 := by
    have : 0 ≤ ∫ k in (Ioo (-1:ℝ) 1)ᶜ, I k := setIntegral_nonneg measurableSet_Ioo.compl
      fun k _ => hI0 k
    linarith
  have hae : I =ᵐ[volume.restrict (Ioo (-1:ℝ) 1)ᶜ] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hI0) hint.integrableOn).1 hc0
  have hae' : I =ᵐ[volume.restrict (Ioi 1)] 0 :=
    ae_restrict_of_ae_restrict_of_subset (fun k hk => by
      simp only [mem_compl_iff, mem_Ioo, not_and, not_lt]; intro _; exact (mem_Ioi.1 hk).le) hae
  have heq : EqOn I 0 (Ioi 1) :=
    Measure.eqOn_open_of_ae_eq hae' isOpen_Ioi hIc.continuousOn continuousOn_const
  -- F vanishes on [1, ∞)
  have hF0 : ∀ k ∈ Ioi (1:ℝ), ConcUnique.F T (G : ℝ → ℂ) k = 0 := fun k hk => by
    have := heq hk
    simpa [I] using this
  have hclosed : IsClosed {k : ℝ | ConcUnique.F T (G : ℝ → ℂ) k = 0} :=
    isClosed_eq (continuous_F hT G) continuous_const
  have hvan : ∀ k : ℝ, 1 ≤ k → ConcUnique.F T (G : ℝ → ℂ) k = 0 := by
    intro k hk
    have hsub : closure (Ioi (1:ℝ)) ⊆ {k : ℝ | ConcUnique.F T (G : ℝ → ℂ) k = 0} :=
      hclosed.closure_subset_iff.2 hF0
    rw [closure_Ioi] at hsub
    exact hsub hk
  have hz := ConcUnique.ae_zero_of_transform_vanish hT (intervalIntegrable_H hT G) hvan
  apply hG
  rw [Lp.eq_zero_iff_ae_eq_zero]
  exact (ae_restrict_iff' measurableSet_Ioc).2 hz

lemma normA_lt (hT : 0 ≤ T) {G : H T} (hG : G ≠ 0) : ‖A hT G‖ < √π * ‖G‖ := by
  have h := normA_sq_lt hT hG
  have h1 : ‖A hT G‖ = √(‖A hT G‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
  rw [h1, ← Real.sqrt_sq (norm_nonneg G), ← Real.sqrt_mul Real.pi_pos.le]
  exact Real.sqrt_lt_sqrt (by positivity) h

lemma nontrivial_H (hT : 0 < T) : Nontrivial (H T) := by
  refine ⟨⟨φ T 0, 0, fun h => ?_⟩⟩
  have h2 : ‖φ T 0‖ ^ 2 = T := by
    rw [Lnorm_sq]
    have : ∫ θ, ‖(φ T 0 : ℝ → ℂ) θ‖ ^ 2 ∂(μT T) = ∫ θ in Ioc 0 T, (1:ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (memH (T := T) (continuous_ek 0))] with θ hθ
      show ‖((memH (T := T) (continuous_ek 0)).toLp _ : ℝ → ℂ) θ‖ ^ 2 = 1
      rw [hθ]; simp [ek]
    rw [this]; simp [hT.le]
  rw [h, norm_zero] at h2
  norm_num at h2; linarith

/-- **lem:conc: `λ₀(T) < 1`.** -/
theorem lambda0_lt_one (hT : 0 < T) :
    ∃ l0 : ℝ, 0 ≤ l0 ∧ l0 < 1 ∧ ∀ G : ℝ → ℂ, MemLp G 2 (volume.restrict (Ioc 0 T)) →
      ∫ k in Ioo (-1:ℝ) 1, ‖ConcUnique.F T G k‖ ^ 2 ≤ l0 * ∫ k : ℝ, ‖ConcUnique.F T G k‖ ^ 2 := by
  haveI := nontrivial_H hT
  have hA := NormAttain.opNorm_lt_of_compact (A hT.le) (isCompact_A hT.le)
    (fun G hG => normA_lt hT.le hG)
  refine ⟨‖A hT.le‖ ^ 2 / π, by positivity, ?_, fun G hG => ?_⟩
  · rw [div_lt_one Real.pi_pos]
    have h0 := norm_nonneg (A hT.le)
    calc ‖A hT.le‖ ^ 2 < (√π) ^ 2 := by gcongr
      _ = π := Real.sq_sqrt Real.pi_pos.le
  · set g : H T := hG.toLp G
    have hFg : ∀ k : ℝ, ConcUnique.F T G k = ConcUnique.F T (g : ℝ → ℂ) k := by
      intro k
      unfold ConcUnique.F
      rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hG] with θ hθ
      rw [hθ]
    simp_rw [hFg]
    have hpl := ConcUnique.conc_plancherel hT.le (intervalIntegrable_H hT.le g)
      (memLp_indicator_H g)
    rw [← normA_sq hT.le, hpl, ← normG_sq]
    have h1 := (A hT.le).le_opNorm g
    have h2 : ‖A hT.le g‖ ^ 2 ≤ (‖A hT.le‖ * ‖g‖) ^ 2 := by gcongr
    calc ‖A hT.le g‖ ^ 2 ≤ (‖A hT.le‖ * ‖g‖) ^ 2 := h2
      _ = ‖A hT.le‖ ^ 2 / π * (π * ‖g‖ ^ 2) := by
        field_simp

end PaperVerify.ConcLambda
