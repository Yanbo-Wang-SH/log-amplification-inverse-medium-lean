import PaperVerify.IM1Step

/-!
# lem:onesided(i)：构造 `h` 并计算其傅里叶变换

* `SB`：导数界与支集的簿记，对常数倍、差、有限和封闭；
* `FT σ f P`：`2ik·𝓗_f(k) = φ̂(θ) P(e^{iθ})`（`θ = 2kσ`，`k ≠ 0`），同样封闭；
* `hfun N σ`：`Q(z) = Σ_j (z^{j+1} − P_{j+1}(z))/(j+1)` 按单项式展开后的阶梯函数组合；
* `FT_hfun`：`k 𝓗(k) = φ̂(θ) Q(e^{iθ}) (−i/2)`。
-/

open Real Set MeasureTheory intervalIntegral Complex Finset

namespace PaperVerify.IM1

/-- 导数界与支集的簿记 -/
structure SB (s : ℕ) (M : ℕ → ℝ) (b S : ℝ) (f : ℝ → ℝ) : Prop where
  cd : ContDiff ℝ s f
  der : ∀ r ≤ s, ∀ t, |iteratedDeriv r f t| ≤ S * M r
  zero : ∀ t, t ≤ 0 ∨ b ≤ t → f t = 0

section SBsec
variable {s : ℕ} {M : ℕ → ℝ} {b : ℝ}

lemma SB.const_mul {S : ℝ} {f : ℝ → ℝ} (h : SB s M b S f) (a : ℝ) :
    SB s M b (|a| * S) (fun t => a * f t) where
  cd := contDiff_const.mul h.cd
  der r hr t := by
    rw [iteratedDeriv_const_mul_field, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.der r hr t) (abs_nonneg a)
  zero t ht := by rw [h.zero t ht, mul_zero]

lemma SB.sub {S1 S2 : ℝ} {f g : ℝ → ℝ} (hf : SB s M b S1 f) (hg : SB s M b S2 g) :
    SB s M b (S1 + S2) (fun t => f t - g t) where
  cd := hf.cd.sub hg.cd
  der r hr t := by
    have hfr : ContDiff ℝ r f := hf.cd.of_le (by exact_mod_cast hr)
    have hgr : ContDiff ℝ r g := hg.cd.of_le (by exact_mod_cast hr)
    rw [show (fun t => f t - g t) = f - g from rfl,
      iteratedDeriv_sub hfr.contDiffAt hgr.contDiffAt, add_mul]
    exact (abs_sub _ _).trans (add_le_add (hf.der r hr t) (hg.der r hr t))
  zero t ht := by rw [hf.zero t ht, hg.zero t ht, sub_zero]

lemma SB.sum {ι : Type*} (I : Finset ι) {S : ι → ℝ} {f : ι → ℝ → ℝ}
    (h : ∀ i ∈ I, SB s M b (S i) (f i)) :
    SB s M b (∑ i ∈ I, S i) (fun t => ∑ i ∈ I, f i t) where
  cd := ContDiff.sum fun i hi => (h i hi).cd
  der r hr t := by
    rw [iteratedDeriv_fun_sum fun i hi => ((h i hi).cd.of_le (by exact_mod_cast hr)).contDiffAt,
      Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i hi => (h i hi).der r hr t)
  zero t ht := Finset.sum_eq_zero fun i hi => (h i hi).zero t ht

end SBsec

lemma SB_gstep {s : ℕ} {B σ b : ℝ} (hB : ∀ r ≤ s, ∀ x, |iteratedDeriv r Phi x| ≤ B)
    (hσ : 0 < σ) {m : ℕ} (hmb : (m + 1) * σ ≤ b) :
    SB s (fun r => 2 * B * σ⁻¹ ^ r) b 1 (gstep σ m) where
  cd := gstep_contDiff σ m s
  der r hr t := by rw [one_mul]; exact abs_iteratedDeriv_gstep_le hB hσ m hr t
  zero t ht := by
    rcases ht with h | h
    · exact gstep_eq_zero_left hσ m (by linarith)
    · exact gstep_eq_zero_right hσ m (hmb.trans h)

/-! ### `𝓗` 的线性 -/

lemma Hh_int {f : ℝ → ℝ} (hf : Continuous f) (k a c : ℝ) :
    IntervalIntegrable (fun t : ℝ => (f t : ℂ) * cexp (2 * I * k * t)) volume a c :=
  ((continuous_ofReal.comp hf).mul
    (Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal))).intervalIntegrable _ _

lemma Hh_const_mul (a : ℝ) (f : ℝ → ℝ) (k : ℝ) : Hh (fun t => a * f t) k = a * Hh f k := by
  unfold Hh
  rw [← intervalIntegral.integral_const_mul]
  congr 1; funext t; push_cast; ring

lemma Hh_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (k : ℝ) :
    Hh (fun t => f t - g t) k = Hh f k - Hh g k := by
  unfold Hh
  rw [← intervalIntegral.integral_sub (Hh_int hf k 0 1) (Hh_int hg k 0 1)]
  congr 1; funext t; push_cast; ring

lemma Hh_sum {ι : Type*} (I : Finset ι) {f : ι → ℝ → ℝ} (hf : ∀ i ∈ I, Continuous (f i))
    (k : ℝ) : Hh (fun t => ∑ i ∈ I, f i t) k = ∑ i ∈ I, Hh (f i) k := by
  unfold Hh
  rw [← intervalIntegral.integral_finsetSum fun i hi => Hh_int (hf i hi) k 0 1]
  congr 1; funext t; push_cast; rw [Finset.sum_mul]

lemma continuous_Hh {f : ℝ → ℝ} (hf : Continuous f) : Continuous (Hh f) := by
  unfold Hh
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    ((continuous_ofReal.comp (hf.comp continuous_snd)).mul (Complex.continuous_exp.comp
      ((continuous_const.mul (continuous_ofReal.comp continuous_fst)).mul
        (continuous_ofReal.comp continuous_snd)))) 0 1

lemma Hh_gstep {σ : ℝ} (hσ : 0 < σ) {m : ℕ} (hm : (m + 1) * σ ≤ 1) {k : ℝ} (hk : k ≠ 0) :
    Hh (gstep σ m) k =
      phat (2 * k * σ) * (cexp (I * (2 * k * σ : ℝ) * m) - 1) / (2 * I * k) := by
  unfold Hh
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (m + 1) * σ)
    (Hh_int (continuous_gstep σ m) k _ _) (Hh_int (continuous_gstep σ m) k _ _),
    fourier_gstep hσ m hk]
  rw [intervalIntegral.integral_congr (g := fun _ => (0:ℂ)) fun t ht => ?_]
  · simp
  · rw [uIcc_of_le hm] at ht
    show (gstep σ m t : ℂ) * cexp (2 * I * k * t) = 0
    rw [gstep_eq_zero_right hσ m ht.1]; simp

/-! ### 傅里叶簿记 -/

/-- `2ik 𝓗_f(k) = φ̂(θ) P(e^{iθ})`，`θ = 2kσ` -/
def FT (σ : ℝ) (f : ℝ → ℝ) (P : ℂ → ℂ) : Prop :=
  Continuous f ∧ ∀ k : ℝ, k ≠ 0 →
    2 * I * k * Hh f k = phat (2 * k * σ) * P (cexp (I * (2 * k * σ : ℝ)))

lemma FT.const_mul {σ : ℝ} {f : ℝ → ℝ} {P : ℂ → ℂ} (h : FT σ f P) (a : ℝ) :
    FT σ (fun t => a * f t) (fun z => a * P z) :=
  ⟨continuous_const.mul h.1, fun k hk => by
    beta_reduce
    rw [Hh_const_mul]; linear_combination (a : ℂ) * h.2 k hk⟩

lemma FT.sub {σ : ℝ} {f g : ℝ → ℝ} {P R : ℂ → ℂ} (hf : FT σ f P) (hg : FT σ g R) :
    FT σ (fun t => f t - g t) (fun z => P z - R z) :=
  ⟨hf.1.sub hg.1, fun k hk => by
    beta_reduce
    rw [Hh_sub hf.1 hg.1, mul_sub, hf.2 k hk, hg.2 k hk]; ring⟩

lemma FT.sum {σ : ℝ} {ι : Type*} (I : Finset ι) {f : ι → ℝ → ℝ} {P : ι → ℂ → ℂ}
    (h : ∀ i ∈ I, FT σ (f i) (P i)) :
    FT σ (fun t => ∑ i ∈ I, f i t) (fun z => ∑ i ∈ I, P i z) :=
  ⟨continuous_finsetSum _ fun i hi => (h i hi).1, fun k hk => by
    beta_reduce
    rw [Hh_sum I fun i hi => (h i hi).1, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => (h i hi).2 k hk⟩

lemma FT_gstep {σ : ℝ} (hσ : 0 < σ) {m : ℕ} (hm : (m + 1) * σ ≤ 1) :
    FT σ (gstep σ m) (fun z => z ^ m - 1) :=
  ⟨continuous_gstep σ m, fun k hk => by
    have hkc : (2 * I * k : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (by exact_mod_cast hk)
    beta_reduce
    rw [Hh_gstep hσ hm hk, ← Complex.exp_natCast_mul,
      show I * ((2 * k * σ : ℝ) : ℂ) * (m : ℂ) = (m : ℂ) * (I * ((2 * k * σ : ℝ) : ℂ)) by ring]
    first | (field_simp; ring) | field_simp⟩

/-! ### `h` 的定义 -/

/-- `Q` 的单项式展开所对应的阶梯函数组合（论文的 `h₀` 经磨光） -/
noncomputable def hfun (N : ℕ) (σ : ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ range N, (1 / ((j:ℝ) + 1)) * (gstep σ (j + 1) t -
    ∑ n ∈ range (2 * N + 1), ((n + j).choose j : ℝ) *
      ∑ l ∈ range (n + 1), ((n.choose l : ℝ) * (-1) ^ l) * gstep σ l t)

/-- 系数绝对值之和 -/
noncomputable def Scoef (N : ℕ) : ℝ :=
  ∑ j ∈ range N, |1 / ((j:ℝ) + 1)| * (1 + ∑ n ∈ range (2 * N + 1), |((n + j).choose j : ℝ)| *
    ∑ l ∈ range (n + 1), |((n.choose l : ℝ) * (-1) ^ l)| * 1)

/-- `hfun` 对应的多项式（展开形式） -/
noncomputable def Pexp (N : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ range N, ((1 / ((j:ℝ) + 1) : ℝ) : ℂ) * ((z ^ (j + 1) - 1) -
    ∑ n ∈ range (2 * N + 1), (((n + j).choose j : ℝ) : ℂ) *
      ∑ l ∈ range (n + 1), (((n.choose l : ℝ) * (-1) ^ l : ℝ) : ℂ) * (z ^ l - 1))

lemma idx_le {N j n l : ℕ} (hj : j ∈ range N) (hn : n ∈ range (2 * N + 1)) (hl : l ∈ range (n + 1)) :
    l ≤ 2 * N ∧ j + 1 ≤ 2 * N := by
  simp only [Finset.mem_range] at hj hn hl; omega

lemma step_le {σ : ℝ} (hσ : 0 < σ) {N m : ℕ} (hm : m ≤ 2 * N) :
    ((m:ℝ) + 1) * σ ≤ (2 * N + 1) * σ := by
  have : (m:ℝ) ≤ 2 * N := by exact_mod_cast hm
  nlinarith

lemma SB_hfun {s : ℕ} {B σ : ℝ} (hB : ∀ r ≤ s, ∀ x, |iteratedDeriv r Phi x| ≤ B)
    (hσ : 0 < σ) (N : ℕ) :
    SB s (fun r => 2 * B * σ⁻¹ ^ r) ((2 * N + 1) * σ) (Scoef N) (hfun N σ) := by
  have hg : ∀ m, m ≤ 2 * N → SB s (fun r => 2 * B * σ⁻¹ ^ r) ((2 * N + 1) * σ) 1 (gstep σ m) :=
    fun m hm => SB_gstep hB hσ (step_le hσ hm)
  unfold Scoef hfun
  refine SB.sum _ fun j hj => SB.const_mul (SB.sub (hg (j + 1) ?_) (SB.sum _ fun n hn =>
    SB.const_mul (SB.sum _ fun l hl => SB.const_mul (hg l ?_) _) _)) _
  · simp only [Finset.mem_range] at hj; omega
  · exact (idx_le hj hn hl).1

lemma FT_hfun {σ : ℝ} (hσ : 0 < σ) {N : ℕ} (hN : (2 * N + 1) * σ ≤ 1) :
    FT σ (hfun N σ) (Pexp N) := by
  have hg : ∀ m, m ≤ 2 * N → FT σ (gstep σ m) (fun z => z ^ m - 1) :=
    fun m hm => FT_gstep hσ ((step_le hσ hm).trans hN)
  unfold hfun Pexp
  refine FT.sum _ fun j hj => FT.const_mul (FT.sub (hg (j + 1) ?_) (FT.sum _ fun n hn =>
    FT.const_mul (FT.sum _ fun l hl => FT.const_mul (hg l ?_) _) _)) _
  · simp only [Finset.mem_range] at hj; omega
  · exact (idx_le hj hn hl).1

/-! ### 展开多项式就是 `Q` -/

lemma binom_expand (n : ℕ) (z : ℂ) :
    ∑ l ∈ range (n + 1), ((n.choose l : ℂ) * (-1) ^ l) * z ^ l = (1 - z) ^ n := by
  rw [show (1 - z) = (-z) + 1 by ring, add_pow]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [one_pow, mul_one, neg_pow]; ring

lemma binom_expand_sub (n : ℕ) (z : ℂ) :
    ∑ l ∈ range (n + 1), (((n.choose l : ℝ) * (-1) ^ l : ℝ) : ℂ) * (z ^ l - 1) =
      (1 - z) ^ n - 0 ^ n := by
  have h1 := binom_expand n z
  have h0 := binom_expand n 1
  simp only [one_pow, mul_one, sub_self] at h0
  push_cast
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
  rw [h1, h0]

lemma sum_choose_zero_pow (j N : ℕ) :
    ∑ n ∈ range (2 * N + 1), (((n + j).choose j : ℝ) : ℂ) * (0:ℂ) ^ n = 1 := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro n _ hn; rw [zero_pow hn, mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

lemma Pexp_eq_QN (N : ℕ) (z : ℂ) : Pexp N z = QN N z := by
  unfold Pexp QN
  refine Finset.sum_congr rfl fun j _ => ?_
  have hP : ∑ n ∈ range (2 * N + 1), (((n + j).choose j : ℝ) : ℂ) *
      ∑ l ∈ range (n + 1), (((n.choose l : ℝ) * (-1) ^ l : ℝ) : ℂ) * (z ^ l - 1) = Pj j N z - 1 := by
    simp only [binom_expand_sub]
    simp only [mul_sub, Finset.sum_sub_distrib, sum_choose_zero_pow]
    unfold Pj
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [show -(z - 1) = 1 - z by ring]; push_cast; ring
  rw [hP]
  have hj : ((j:ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  push_cast
  first | (field_simp; ring) | field_simp

/-- `k 𝓗(k) = φ̂(θ) Q(e^{iθ}) (−i/2)` -/
lemma k_Hh_hfun {σ : ℝ} (hσ : 0 < σ) {N : ℕ} (hN : (2 * N + 1) * σ ≤ 1) {k : ℝ} (hk : k ≠ 0) :
    (k : ℂ) * Hh (hfun N σ) k =
      phat (2 * k * σ) * QN N (cexp (I * (2 * k * σ : ℝ))) * (-I / 2) := by
  have h := (FT_hfun hσ hN).2 k hk
  rw [Pexp_eq_QN] at h
  rw [← h]
  linear_combination (↑k * Hh (hfun N σ) k) * I_sq

end PaperVerify.IM1

#print axioms PaperVerify.IM1.SB_hfun
#print axioms PaperVerify.IM1.k_Hh_hfun
