import PaperVerify.ChenSmooth

/-!
# The high-frequency coefficients of the local reflection coefficient

`r ~ Σⱼ bⱼ k⁻ʲ` with `b₀ = 0`, `b₁ = -(i/2)w`, `bₙ₊₁ = (i/2)ρ(bₙ' + γ cₙ)`, `cₙ = Σₐ₌₀ⁿ bₐ bₙ₋ₐ`.
-/

open Complex Set Filter Topology

namespace PaperVerify.Chen

/-- the coefficients `bₙ` -/
noncomputable def bco (ρ γ w : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => fun _ => 0
  | 1 => fun x => -(I / 2) * w x
  | j + 2 => fun x => (I / 2) * ρ x * (deriv (bco ρ γ w (j + 1)) x +
      γ x * ∑ a ∈ (Finset.range (j + 2)).attach, bco ρ γ w a.1 x * bco ρ γ w (j + 1 - a.1) x)
termination_by j => j
decreasing_by
  all_goals simp_wf
  all_goals (try have := Finset.mem_range.1 a.2)
  all_goals omega

variable {ρ γ w : ℝ → ℂ}

/-- `cₙ = Σₐ₌₀ⁿ bₐ bₙ₋ₐ` -/
noncomputable def cco (ρ γ w : ℝ → ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  ∑ a ∈ Finset.range (n + 1), bco ρ γ w a x * bco ρ γ w (n - a) x

@[simp] lemma bco_zero (x : ℝ) : bco ρ γ w 0 x = 0 := by rw [bco.eq_1]
lemma bco_one (x : ℝ) : bco ρ γ w 1 x = -(I / 2) * w x := by rw [bco.eq_2]
lemma bco_succ_succ (j : ℕ) (x : ℝ) :
    bco ρ γ w (j + 2) x = (I / 2) * ρ x * (deriv (bco ρ γ w (j + 1)) x + γ x * cco ρ γ w (j + 1) x) := by
  rw [bco.eq_3]
  beta_reduce
  rw [Finset.sum_attach (Finset.range (j + 2)) (fun a => bco ρ γ w a x * bco ρ γ w (j + 1 - a) x)]
  rfl

lemma Bd.sum {r : ℕ} {ι : Type*} (s : Finset ι) {K : ι → ℝ} {f : ι → ℝ → ℂ}
    (h : ∀ i ∈ s, Bd r (K i) (f i)) : Bd r (∑ i ∈ s, K i) (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using Bd.const 0 r
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- the bound for `b₀, …, bₙ` -/
noncomputable def Mb (m : ℕ) (Kρ Kγ Kw : ℝ) : ℕ → ℝ
  | 0 => Kw / 2
  | n + 1 => max (Mb m Kρ Kγ Kw n)
      (1 / 2 * (2 ^ m * Kρ * (Mb m Kρ Kγ Kw n + 2 ^ m * Kγ * ((n + 2) *
        (2 ^ m * Mb m Kρ Kγ Kw n * Mb m Kρ Kγ Kw n)))))

section bounds

variable {m : ℕ} {Kρ Kγ Kw : ℝ} (hρ : Bd m Kρ ρ) (hγ : Bd m Kγ γ) (hw : Bd m Kw w)
include hρ hγ hw

lemma Mb_nonneg : ∀ n, 0 ≤ Mb m Kρ Kγ Kw n
  | 0 => by simp only [Mb]; linarith [hw.nonneg]
  | n + 1 => le_trans (Mb_nonneg n) (le_max_left _ _)

omit hρ hγ hw in
lemma Mb_mono {n n' : ℕ} (h : n ≤ n') : Mb m Kρ Kγ Kw n ≤ Mb m Kρ Kγ Kw n' :=
  monotone_nat_of_le_succ (fun n => le_max_left _ _) h

/-- **smoothness and uniform bounds** of `b₀, …, bₙ` (`n ≤ m`): `bₐ ∈ C^{m+1-a}` -/
theorem bco_Bd : ∀ n ≤ m, ∀ a ≤ n, Bd (m + 1 - a) (Mb m Kρ Kγ Kw n) (bco ρ γ w a) := by
  have hM := Mb_nonneg hρ hγ hw
  intro n
  induction n with
  | zero =>
    intro _ a ha
    obtain rfl : a = 0 := by omega
    have : bco ρ γ w 0 = fun _ => 0 := funext fun x => bco_zero x
    rw [this]; exact (Bd.const 0 _).mono le_rfl (by simpa using hM 0)
  | succ n ih =>
    intro hn a ha
    rcases Nat.lt_or_ge a (n + 1) with h | h
    · exact (ih (by omega) a (by omega)).mono le_rfl (le_max_left _ _)
    obtain rfl : a = n + 1 := by omega
    rcases n with _ | j
    · -- `b₁`
      have e : bco ρ γ w 1 = fun x => -(I / 2) * w x := funext fun x => bco_one x
      rw [e]
      have := hw.const_mul (-(I / 2))
      refine (this.mono (by omega) ?_)
      have : ‖-(I / 2)‖ = 1 / 2 := by rw [norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat]
      rw [this]
      calc 1 / 2 * Kw = Mb m Kρ Kγ Kw 0 := by simp only [Mb]; ring
        _ ≤ _ := Mb_mono (Nat.zero_le _)
    · -- `b_{j+2}`
      set r := m + 1 - (j + 1 + 1)
      have hr : r + 1 = m + 1 - (j + 1) := by omega
      set M := Mb m Kρ Kγ Kw (j + 1)
      have hM0 : 0 ≤ M := hM _
      have hd : Bd r M (deriv (bco ρ γ w (j + 1))) := by
        have := ih (by omega) (j + 1) le_rfl
        rw [← hr] at this; exact this.deriv
      have hc : Bd r ((j + 2) * (2 ^ m * M * M)) (cco ρ γ w (j + 1)) := by
        have := Bd.sum (Finset.range (j + 1 + 1)) (r := r) (K := fun _ => 2 ^ m * M * M)
          (f := fun a x => bco ρ γ w a x * bco ρ γ w (j + 1 - a) x) fun a ha => by
            have ha' := Finset.mem_range.1 ha
            have h1 := (ih (by omega) a (by omega)).mono (r' := r) (by omega) le_rfl
            have h2 := (ih (by omega) (j + 1 - a) (by omega)).mono (r' := r) (by omega) le_rfl
            exact (h1.mul h2).mono le_rfl (by
              have : (2:ℝ) ^ r ≤ 2 ^ m := pow_le_pow_right₀ one_le_two (by omega)
              have := mul_nonneg hM0 hM0
              nlinarith)
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
        refine this.mono le_rfl (le_of_eq ?_); push_cast; ring
      have hsum := hd.add ((hγ.mono (r' := r) (by omega) le_rfl).mul hc)
      have hprod := ((hρ.mono (r' := r) (by omega) le_rfl).mul hsum).const_mul (I / 2)
      have e : bco ρ γ w (j + 2) = fun x => I / 2 * (ρ x * (deriv (bco ρ γ w (j + 1)) x +
          γ x * cco ρ γ w (j + 1) x)) := funext fun x => by rw [bco_succ_succ]; ring
      rw [e]
      refine hprod.mono le_rfl ?_
      have hI : ‖I / 2‖ = 1 / 2 := by rw [norm_div, Complex.norm_I, Complex.norm_ofNat]
      rw [hI]
      refine le_trans ?_ (le_max_right _ _)
      have h2 : (2:ℝ) ^ r ≤ 2 ^ m := pow_le_pow_right₀ one_le_two (by omega)
      have hKρ := hρ.nonneg
      have hKγ := hγ.nonneg
      have hA : 0 ≤ (j + 2 : ℝ) * (2 ^ m * M * M) := by positivity
      have hB : 2 ^ r * Kγ * ((j + 2) * (2 ^ m * M * M)) ≤ 2 ^ m * Kγ * ((↑(j + 1) + 2) * (2 ^ m * M * M)) := by
        push_cast
        have : (j + 2 : ℝ) ≤ j + 1 + 2 := by linarith
        gcongr
      have hC : 0 ≤ M + 2 ^ r * Kγ * ((j + 2) * (2 ^ m * M * M)) := by positivity
      calc 1 / 2 * (2 ^ r * Kρ * (M + 2 ^ r * Kγ * ((j + 2) * (2 ^ m * M * M))))
          ≤ 1 / 2 * (2 ^ m * Kρ * (M + 2 ^ m * Kγ * ((↑(j + 1) + 2) * (2 ^ m * M * M)))) := by
            gcongr
        _ = _ := rfl

omit hρ hγ hw in
/-- a `C¹` function vanishing off `(0,1)` has derivative vanishing off `(0,1)` -/
lemma deriv_vanish {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (h0 : ∀ x ∉ Ioo (0:ℝ) 1, f x = 0) :
    ∀ x ∉ Ioo (0:ℝ) 1, deriv f x = 0 := by
  have hdc : Continuous (deriv f) := (contDiff_one_iff_deriv.1 hf).2
  have hcl : IsClosed {x | deriv f x = 0} := isClosed_eq hdc continuous_const
  have hl : Iio (0:ℝ) ⊆ {x | deriv f x = 0} := fun x hx => by
    have : f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (show x < (0:ℝ) from hx)] with y hy using h0 y fun h => by linarith [h.1, show y < 0 from hy]
    simpa using this.deriv_eq
  have hr : Ioi (1:ℝ) ⊆ {x | deriv f x = 0} := fun x hx => by
    have : f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds (show (1:ℝ) < x from hx)] with y hy using h0 y fun h => by linarith [h.2, show (1:ℝ) < y from hy]
    simpa using this.deriv_eq
  intro x hx
  simp only [mem_Ioo, not_and_or, not_lt] at hx
  rcases hx with hx | hx
  · rcases hx.lt_or_eq with hx | rfl
    · exact hl hx
    · have := hcl.closure_subset_iff.2 hl; rw [closure_Iio] at this; exact this (Set.mem_Iic.2 le_rfl)
  · rcases hx.lt_or_eq with hx | rfl
    · exact hr hx
    · have := hcl.closure_subset_iff.2 hr; rw [closure_Ioi] at this; exact this (Set.mem_Ici.2 le_rfl)

/-- the coefficients vanish off `(0,1)` -/
theorem bco_vanish (hγ0 : ∀ x ∉ Ioo (0:ℝ) 1, γ x = 0) (hw0 : ∀ x ∉ Ioo (0:ℝ) 1, w x = 0) :
    ∀ a ≤ m, ∀ x ∉ Ioo (0:ℝ) 1, bco ρ γ w a x = 0 := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro ha x hx
    rcases a with _ | _ | j
    · simp
    · rw [bco_one, hw0 x hx, mul_zero]
    · rw [bco_succ_succ, hγ0 x hx, zero_mul, add_zero]
      have hb : ContDiff ℝ 1 (bco ρ γ w (j + 1)) :=
        (bco_Bd hρ hγ hw (j + 1) (by omega) (j + 1) le_rfl).1.of_le (by norm_cast; omega)
      rw [deriv_vanish hb (ih (j + 1) (by omega) (by omega)) x hx, mul_zero]

end bounds

section residual

/-- `Σₙ<N Σₐ≤ₙ f a (n-a) = Σ_{a+b<N} f a b` -/
lemma sum_diag (f : ℕ → ℕ → ℂ) {N M : ℕ} (hNM : N ≤ M) :
    ∑ n ∈ Finset.range N, ∑ a ∈ Finset.range (n + 1), f a (n - a) =
      ∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p => p.1 + p.2 < N), f p.1 p.2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    have hsplit : (Finset.range M ×ˢ Finset.range M).filter (fun p => p.1 + p.2 < N + 1) =
        (Finset.range M ×ˢ Finset.range M).filter (fun p => p.1 + p.2 < N) ∪
          Finset.antidiagonal N := by
      ext p; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
        Finset.mem_antidiagonal]
      omega
    have hdisj : Disjoint ((Finset.range M ×ˢ Finset.range M).filter (fun p => p.1 + p.2 < N))
        (Finset.antidiagonal N) := by
      rw [Finset.disjoint_left]; intro p hp hq
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp hq; omega
    rw [hsplit, Finset.sum_union hdisj, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => f a b)]

variable (ρ γ w)

/-- the approximate reflection coefficient `R_N = Σₐ≤N bₐ κᵃ` -/
noncomputable def Rs (N : ℕ) (κ : ℂ) (x : ℝ) : ℂ := ∑ a ∈ Finset.range (N + 1), bco ρ γ w a x * κ ^ a

variable {ρ γ w}

/-- `2ikνR_N = γ - Σₙ<N (bₙ' + γcₙ)κⁿ` (`kκ = 1`) -/
lemma two_ik_R {ν : ℝ → ℂ} (hνρ : ∀ x, ν x * ρ x = 1) (hνw : ∀ x, ν x * w x = γ x) {k κ : ℂ}
    (hkκ : k * κ = 1) (x : ℝ) : ∀ N, 1 ≤ N →
    2 * I * k * ν x * Rs ρ γ w N κ x =
      γ x - ∑ n ∈ Finset.range N, (deriv (bco ρ γ w n) x + γ x * cco ρ γ w n x) * κ ^ n := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    have h0 : deriv (bco ρ γ w 0) x = 0 := by
      have : bco ρ γ w 0 = fun _ => 0 := funext fun y => bco_zero y
      rw [this]; simp
    simp only [Rs, Finset.sum_range_succ, Finset.sum_range_zero, bco_zero, bco_one, h0, cco]
    simp only [zero_add, zero_mul, mul_zero, add_zero, pow_one, pow_zero, mul_one, Nat.sub_self, bco_zero]
    rw [← hνw x]
    linear_combination (ν x * w x) * hkκ + (-(k * ν x * w x * κ)) * Complex.I_sq
  | succ N hN ih =>
    rw [Rs, Finset.sum_range_succ, mul_add, ← Rs, ih, Finset.sum_range_succ]
    obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := ⟨N - 1, by omega⟩
    rw [show j + 1 + 1 = j + 2 by ring, bco_succ_succ]
    have hk : k * κ ^ (j + 2) = κ ^ (j + 1) := by rw [pow_succ, ← mul_assoc, mul_comm k, mul_assoc, hkκ,
      mul_one]
    have : 2 * I * k * ν x * (I / 2 * ρ x * (deriv (bco ρ γ w (j + 1)) x + γ x * cco ρ γ w (j + 1) x) *
        κ ^ (j + 2)) = -((ν x * ρ x) * (deriv (bco ρ γ w (j + 1)) x + γ x * cco ρ γ w (j + 1) x)) *
          (k * κ ^ (j + 2)) := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [this, hνρ, hk]; ring

variable (ρ γ w)

/-- the residual `R' + 2ikνR - γ(1 - R²)` -/
noncomputable def Res (N : ℕ) (κ k : ℂ) (ν : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ a ∈ Finset.range (N + 1), deriv (bco ρ γ w a) x * κ ^ a + 2 * I * k * ν x * Rs ρ γ w N κ x -
    γ x * (1 - Rs ρ γ w N κ x ^ 2)

variable {ρ γ w}

lemma res_eq {ν : ℝ → ℂ} (hνρ : ∀ x, ν x * ρ x = 1) (hνw : ∀ x, ν x * w x = γ x) {k κ : ℂ}
    (hkκ : k * κ = 1) (x : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    Res ρ γ w N κ k ν x = deriv (bco ρ γ w N) x * κ ^ N +
      γ x * (Rs ρ γ w N κ x ^ 2 - ∑ n ∈ Finset.range N, cco ρ γ w n x * κ ^ n) := by
  rw [Res, two_ik_R hνρ hνw hkκ x N hN, Finset.sum_range_succ]
  have : ∑ n ∈ Finset.range N, (deriv (bco ρ γ w n) x + γ x * cco ρ γ w n x) * κ ^ n =
      ∑ n ∈ Finset.range N, deriv (bco ρ γ w n) x * κ ^ n +
        γ x * ∑ n ∈ Finset.range N, cco ρ γ w n x * κ ^ n := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; congr 1; funext n; ring
  rw [this]; ring

lemma sq_sub_le {κ : ℂ} (hκ : ‖κ‖ ≤ 1) (x : ℝ) (N : ℕ) :
    ‖Rs ρ γ w N κ x ^ 2 - ∑ n ∈ Finset.range N, cco ρ γ w n x * κ ^ n‖ ≤
      ‖κ‖ ^ N * (∑ a ∈ Finset.range (N + 1), ‖bco ρ γ w a x‖) ^ 2 := by
  set b := fun a => bco ρ γ w a x
  set f : ℕ → ℕ → ℂ := fun a c => b a * b c * κ ^ (a + c)
  set S := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
  have hT : ∑ n ∈ Finset.range N, cco ρ γ w n x * κ ^ n =
      ∑ p ∈ S.filter (fun p => p.1 + p.2 < N), f p.1 p.2 := by
    rw [← sum_diag f (by omega : N ≤ N + 1)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [cco, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    have := Finset.mem_range.1 ha
    simp only [f, b]; rw [show a + (n - a) = n by omega]
  have hR : Rs ρ γ w N κ x ^ 2 = ∑ p ∈ S, f p.1 p.2 := by
    rw [sq, Rs, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [f, b]; ring
  rw [hT, hR, ← Finset.sum_filter_add_sum_filter_not S (fun p => p.1 + p.2 < N), add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  have hbound : ∀ p ∈ S.filter (fun p => ¬ p.1 + p.2 < N), ‖f p.1 p.2‖ ≤ ‖κ‖ ^ N * (‖b p.1‖ * ‖b p.2‖) := by
    intro p hp
    have h := (Finset.mem_filter.1 hp).2
    simp only [f, norm_mul, norm_pow]
    have : ‖κ‖ ^ (p.1 + p.2) ≤ ‖κ‖ ^ N := pow_le_pow_of_le_one (norm_nonneg _) hκ (by omega)
    have h0 : 0 ≤ ‖b p.1‖ * ‖b p.2‖ := by positivity
    nlinarith
  refine (Finset.sum_le_sum hbound).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc ∑ p ∈ S.filter (fun p => ¬ p.1 + p.2 < N), ‖b p.1‖ * ‖b p.2‖
      ≤ ∑ p ∈ S, ‖b p.1‖ * ‖b p.2‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    _ = _ := by rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']

end residual

end PaperVerify.Chen
