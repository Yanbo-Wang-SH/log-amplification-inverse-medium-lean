import PaperVerify.BaoHY3

/-!
# 补齐（三）：prop:decomp 的一般形式

`‖E − ℓ(ε)‖_{L^p(0,1)} ≤ C (‖ε‖_{L¹(−1,1)} + ‖ε/k‖_{L^{p'}(1≤|k|≤K)})`，`C` 与 `p`、`K` 无关
（`decomp_Lp_gen`）。证明与 `decomp_Lp` 相同：逐点结构 `decomp`、变量替换 `cov_le`、
Hausdorff–Young `hy_gen`；余项 `∫_{1≤|k|≤K} |ε|/k²` 用 Young 不等式
`ab ≤ t^{1−q}a^q/q + t b^p/p`（取 `t = ‖ε/k‖_{p'}`）化为 `2‖ε/k‖_{p'}`。
-/

open MeasureTheory Set Filter Topology Complex intervalIntegral
open scoped Real

namespace PaperVerify.Bao

variable {k0 : ℝ}

/-- 区域 `1 ≤ |k| ≤ k₀` 上连续的函数在两段上都连续 -/
lemma contOn_neg_seg {f : ℝ → ℝ} (hk0 : 1 ≤ k0) (hf : ∀ k, 1 ≤ |k| → ContinuousAt f k) :
    ContinuousOn f (uIcc (-k0) (-1)) := fun k hk => by
  rw [uIcc_of_le (by linarith)] at hk
  exact (hf k (by rw [abs_of_neg (by linarith [hk.2])]; linarith [hk.2])).continuousWithinAt

lemma contOn_pos_seg {f : ℝ → ℝ} (hk0 : 1 ≤ k0) (hf : ∀ k, 1 ≤ |k| → ContinuousAt f k) :
    ContinuousOn f (uIcc 1 k0) := fun k hk => by
  rw [uIcc_of_le hk0] at hk
  exact (hf k (by rw [abs_of_pos (by linarith [hk.1])]; exact hk.1)).continuousWithinAt

lemma hiR_mono {f g : ℝ → ℝ} (hk0 : 1 ≤ k0) (hf : ∀ k, 1 ≤ |k| → ContinuousAt f k)
    (hg : ∀ k, 1 ≤ |k| → ContinuousAt g k) (h : ∀ k, 1 ≤ |k| → f k ≤ g k) :
    HiR (k0 := k0) f ≤ HiR (k0 := k0) g := by
  unfold HiR
  refine add_le_add ?_ ?_
  · refine intervalIntegral.integral_mono_on (by linarith) (contOn_neg_seg hk0 hf).intervalIntegrable
      (contOn_neg_seg hk0 hg).intervalIntegrable fun k hk => h k ?_
    rw [abs_of_neg (by linarith [hk.2])]; linarith [hk.2]
  · refine intervalIntegral.integral_mono_on hk0 (contOn_pos_seg hk0 hf).intervalIntegrable
      (contOn_pos_seg hk0 hg).intervalIntegrable fun k hk => h k ?_
    rw [abs_of_pos (by linarith [hk.1])]; exact hk.1

lemma hiR_lin {f g : ℝ → ℝ} (hk0 : 1 ≤ k0) (hf : ∀ k, 1 ≤ |k| → ContinuousAt f k)
    (hg : ∀ k, 1 ≤ |k| → ContinuousAt g k) (α β : ℝ) :
    HiR (k0 := k0) (fun k => α * f k + β * g k) = α * HiR (k0 := k0) f + β * HiR (k0 := k0) g := by
  unfold HiR
  rw [intervalIntegral.integral_add ((contOn_neg_seg hk0 hf).intervalIntegrable.const_mul α)
      ((contOn_neg_seg hk0 hg).intervalIntegrable.const_mul β),
    intervalIntegral.integral_add ((contOn_pos_seg hk0 hf).intervalIntegrable.const_mul α)
      ((contOn_pos_seg hk0 hg).intervalIntegrable.const_mul β),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

lemma hiR_congr {f g : ℝ → ℝ} (hk0 : 1 ≤ k0) (h : ∀ k, 1 ≤ |k| → |k| ≤ k0 → f k = g k) :
    HiR (k0 := k0) f = HiR (k0 := k0) g := by
  unfold HiR
  congr 1
  · refine intervalIntegral.integral_congr fun k hk => ?_
    rw [uIcc_of_le (by linarith)] at hk
    exact h k (by rw [abs_of_neg (by linarith [hk.2])]; linarith [hk.2])
      (by rw [abs_of_neg (by linarith [hk.2])]; linarith [hk.1])
  · refine intervalIntegral.integral_congr fun k hk => ?_
    rw [uIcc_of_le hk0] at hk
    exact h k (by rw [abs_of_pos (by linarith [hk.1])]; linarith [hk.1])
      (by rw [abs_of_pos (by linarith [hk.1])]; linarith [hk.2])

lemma hiR_nonneg {f : ℝ → ℝ} (hk0 : 1 ≤ k0) (h : ∀ k, 0 ≤ f k) : 0 ≤ HiR (k0 := k0) f :=
  add_nonneg (intervalIntegral.integral_nonneg (by linarith) fun k _ => h k)
    (intervalIntegral.integral_nonneg hk0 fun k _ => h k)

/-- 余项：`∫_{1≤|k|≤K} |ε|/k² ≤ 2 ‖ε/k‖_{L^{p'}}` -/
lemma hiR_tail_le {e : ℝ → ℂ} (he : Continuous e) (hk0 : 1 ≤ k0) {p : ℝ} (hp : 2 ≤ p) :
    HiR (k0 := k0) (fun k => ‖e k‖ * (1 / |k| ^ 2)) ≤
      2 * (HiR (k0 := k0) fun k => (‖e k‖ / |k|) ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) := by
  have hp1 : 1 < p := by linarith
  set q := p / (p - 1) with hq
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp1).2 rfl
  have hq1 : 1 < q := hpq.symm.lt
  have hq0 : 0 < q := by linarith
  set G := HiR (k0 := k0) fun k => (‖e k‖ / |k|) ^ q with hG
  have hG0 : 0 ≤ G := hiR_nonneg hk0 fun k => by positivity
  set S := HiR (k0 := k0) fun k => (1 / |k|) ^ p with hS
  -- 连续性
  have ca : ∀ k, 1 ≤ |k| → ContinuousAt (fun k => ‖e k‖ / |k|) k := fun k hk =>
    he.norm.continuousAt.div continuous_abs.continuousAt (ne_of_gt (by linarith : |k| > 0))
  have cb : ∀ k, 1 ≤ |k| → ContinuousAt (fun k : ℝ => 1 / |k|) k := fun k hk =>
    continuousAt_const.div continuous_abs.continuousAt (ne_of_gt (by linarith : |k| > 0))
  have caq : ∀ k, 1 ≤ |k| → ContinuousAt (fun k => (‖e k‖ / |k|) ^ q) k := fun k hk =>
    (ca k hk).rpow_const (Or.inr hq0.le)
  have cbp : ∀ k, 1 ≤ |k| → ContinuousAt (fun k : ℝ => (1 / |k|) ^ p) k := fun k hk =>
    (cb k hk).rpow_const (Or.inr (by linarith))
  have cl : ∀ k, 1 ≤ |k| → ContinuousAt (fun k => ‖e k‖ * (1 / |k| ^ 2)) k := fun k hk =>
    he.norm.continuousAt.mul (continuousAt_const.div (continuous_abs.pow 2).continuousAt
      (pow_ne_zero 2 (ne_of_gt (by linarith : |k| > 0))))
  have hS2 : S ≤ 2 := by
    have := hiR_pow_le (k0 := k0) (φ := fun k : ℝ => (1 / |k|) ^ p) (q := 2) (A := 1) cbp one_lt_two
      zero_le_one hk0 fun k hk1 _ => by
        have hkp : 0 < |k| := by linarith
        rw [one_mul, one_div, Real.inv_rpow hkp.le, ← Real.rpow_neg hkp.le]
        exact Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
    linarith [show 2 * (1 / ((2:ℝ) - 1)) = 2 by norm_num]
  have hS0 : 0 ≤ S := hiR_nonneg hk0 fun k => by positivity
  -- 对任意 `t > 0` 的 Young 估计
  have key : ∀ t : ℝ, 0 < t → HiR (k0 := k0) (fun k => ‖e k‖ * (1 / |k| ^ 2)) ≤
      t ^ (1 - q) / q * G + t / p * S := by
    intro t ht
    have hpt : ∀ k, 1 ≤ |k| → ‖e k‖ * (1 / |k| ^ 2) ≤
        t ^ (1 - q) / q * (‖e k‖ / |k|) ^ q + t / p * (1 / |k|) ^ p := by
      intro k hk
      have hkp : 0 < |k| := by linarith
      have ha : 0 ≤ ‖e k‖ / |k| / t := by positivity
      have hb : 0 ≤ 1 / |k| := by positivity
      have hy := Real.young_inequality_of_nonneg ha hb hpq.symm
      have e1 : ‖e k‖ * (1 / |k| ^ 2) = t * (‖e k‖ / |k| / t * (1 / |k|)) := by
        field_simp
      have e2 : (‖e k‖ / |k| / t) ^ q = t ^ (-q) * (‖e k‖ / |k|) ^ q := by
        rw [Real.div_rpow (by positivity) ht.le, Real.rpow_neg ht.le]; ring
      have e3 : t * (t ^ (-q) * (‖e k‖ / |k|) ^ q / q) = t ^ (1 - q) / q * (‖e k‖ / |k|) ^ q := by
        rw [show (1:ℝ) - q = 1 + -q by ring, Real.rpow_add ht, Real.rpow_one]; ring
      rw [e1]
      calc t * (‖e k‖ / |k| / t * (1 / |k|)) ≤ t * ((‖e k‖ / |k| / t) ^ q / q + (1 / |k|) ^ p / p) :=
            mul_le_mul_of_nonneg_left hy ht.le
        _ = t * (t ^ (-q) * (‖e k‖ / |k|) ^ q / q) + t / p * (1 / |k|) ^ p := by rw [e2]; ring
        _ = _ := by rw [e3]
    refine (hiR_mono hk0 cl (fun k hk => (continuousAt_const.mul (caq k hk)).add
      (continuousAt_const.mul (cbp k hk))) hpt).trans (le_of_eq ?_)
    exact hiR_lin hk0 caq cbp _ _
  have hp0 : 0 < p := by linarith
  have hpS : 1 / p * S ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_one hp0]; linarith
  have hqi : 1 / q ≤ 1 := by rw [div_le_one hq0]; linarith
  rcases eq_or_lt_of_le hG0 with h0 | hpos
  · -- `G = 0`：令 `t → 0`
    rw [← h0, Real.zero_rpow (by positivity), mul_zero]
    refine le_of_forall_pos_le_add fun η hη => ?_
    have := key (η / 2) (by positivity)
    rw [← h0, mul_zero, zero_add] at this
    have h2 : η / 2 / p * S ≤ η / 2 := by
      have : η / 2 / p * S = η / 2 * (1 / p * S) := by ring
      rw [this]; exact mul_le_of_le_one_right (by positivity) hpS
    linarith
  · set t := G ^ (1 / q) with ht
    have htp : 0 < t := Real.rpow_pos_of_pos hpos _
    have h1 := key t htp
    have e1 : t ^ (1 - q) / q * G = 1 / q * t := by
      have : t ^ (1 - q) * G = t := by
        rw [ht, ← Real.rpow_mul hG0]
        have : 1 / q * (1 - q) = 1 / q - 1 := by field_simp
        rw [this, Real.rpow_sub hpos, Real.rpow_one]
        field_simp
      rw [div_mul_eq_mul_div, this]; ring
    rw [e1] at h1
    have : t / p * S = t * (1 / p * S) := by ring
    rw [this] at h1
    have h2 : 1 / q * t ≤ t := mul_le_of_le_one_left htp.le hqi
    have h3 : t * (1 / p * S) ≤ t := mul_le_of_le_one_right htp.le hpS
    linarith

/-- prop:decomp 一般形式的常数 -/
noncomputable def CdecG (b c1 c2 c3 Cr σ0 : ℝ) : ℝ :=
  max 1 (2 * π / σ0) + 2 * Cosc b c1 c2 + 4 * (Cr + C2c b c1 c2 c3)

section decG
variable {M Mt : TS k0} {b B c1 c2 c3 Cr : ℝ} (hM : ChenBd M b B c1 c2) (hMt : ChenBd Mt b B c1 c2)
  (H : DecHyp M Mt c3 Cr) (hb : 0 < b) {e : ℝ → ℂ} (he : Continuous e)
include hM hMt H hb he

set_option maxHeartbeats 1000000 in
/-- **Proposition 4.7（一般形式）**：
`‖E − ℓ(ε)‖_{L^p(0,1)} ≤ C(‖ε‖_{L¹(−1,1)} + ‖ε/k‖_{L^{p'}(1≤|k|≤K)})`，`C` 与 `p`、`K` 无关 -/
theorem decomp_Lp_gen (hk0 : 1 ≤ k0) (hc2 : 0 ≤ c2) {p σ0 : ℝ} (hp : 2 ≤ p)
    (ha : ∀ x ∈ Icc (0:ℝ) 1, |H.a x| ≤ 1 / 2)
    {σd : ℝ → ℝ} (hσ : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt H.σ (σd x) x) (hσd : ContinuousOn σd (uIcc 0 1))
    (hσ0 : 0 < σ0) (hlow : ∀ x ∈ Icc (0:ℝ) 1, σ0 ≤ σd x) :
    (∫ x in (0:ℝ)..1, ‖EdE M Mt e x - ell M Mt e‖ ^ p) ^ (1 / p) ≤
      CdecG b c1 c2 c3 Cr σ0 * ((∫ k in (-1:ℝ)..1, ‖e k‖) +
        (HiR (k0 := k0) fun k => (‖e k‖ / |k|) ^ (p / (p - 1))) ^ (1 / (p / (p - 1)))) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have h1k : (1:ℝ) ≤ |1| ∧ |(1:ℝ)| ≤ k0 := by simp [hk0]
  have hc1 : 0 ≤ c1 := c1_nonneg' hM hMt (by linarith)
  have hCr : 0 ≤ Cr := by
    have := H.asym 0 ⟨le_rfl, zero_le_one⟩ 1 h1k.1 h1k.2
    simp only [abs_one, div_one] at this; exact (norm_nonneg _).trans this
  have hc3 : 0 ≤ c3 := (norm_nonneg _).trans (H.bP2 0 ⟨le_rfl, zero_le_one⟩ 1 h1k.1 h1k.2)
  have hC2 : 0 ≤ C2c b c1 c2 c3 := by unfold C2c; positivity
  have hCo : 0 ≤ Cosc b c1 c2 := by unfold Cosc; positivity
  set L1 := ∫ k in (-1:ℝ)..1, ‖e k‖ with hL1
  have hL10 : 0 ≤ L1 := intervalIntegral.integral_nonneg (by norm_num) fun _ _ => norm_nonneg _
  set q := p / (p - 1) with hq
  have hq1 : 1 < q := by rw [hq, lt_div_iff₀ hp1]; linarith
  set G := HiR (k0 := k0) fun k => (‖e k‖ / |k|) ^ q with hGd
  have hG0 : 0 ≤ G := hiR_nonneg hk0 fun k => by positivity
  set Nq := G ^ (1 / q) with hNq
  have hNq0 : 0 ≤ Nq := Real.rpow_nonneg hG0 _
  set T := HiR (k0 := k0) (fun k => ‖e k‖ * ((Cr + C2c b c1 c2 c3) / |k| ^ 2)) with hT
  have hT' : T = (Cr + C2c b c1 c2 c3) * HiR (k0 := k0) (fun k => ‖e k‖ * (1 / |k| ^ 2)) := by
    rw [hT, hiR_congr hk0 (g := fun k => (Cr + C2c b c1 c2 c3) * (‖e k‖ * (1 / |k| ^ 2)))
      fun k _ _ => by ring]
    unfold HiR
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  have hTle : T ≤ (Cr + C2c b c1 c2 c3) * (2 * Nq) := by
    rw [hT']; exact mul_le_mul_of_nonneg_left (hiR_tail_le he hk0 hp) (by linarith)
  set R0 := Cosc b c1 c2 * L1 + T with hR0
  have hT0 : 0 ≤ T := hiR_nonneg hk0 fun k => by
    have : 0 ≤ (Cr + C2c b c1 c2 c3) / |k| ^ 2 := div_nonneg (by linarith) (by positivity)
    positivity
  have hR00 : 0 ≤ R0 := by positivity
  -- 逐点
  have hpt : ∀ x ∈ Icc (0:ℝ) 1, ‖EdE M Mt e x - ell M Mt e‖ ≤ ‖ghat (k0 := k0) e (H.σ x)‖ / 2 + R0 := by
    intro x hx
    have hd := decomp hM hMt H hb he hk0 hc2 hx
    rw [main_eq hk0] at hd
    have hag : ‖(H.a x : ℂ) * ghat (k0 := k0) e (H.σ x)‖ ≤ ‖ghat (k0 := k0) e (H.σ x)‖ / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have := ha x hx
      nlinarith [norm_nonneg (ghat (k0 := k0) e (H.σ x))]
    set Y := EdE M Mt e x - ell M Mt e
    set Z := (H.a x : ℂ) * ghat (k0 := k0) e (H.σ x)
    have hYZ : ‖Y‖ ≤ ‖Y + Z‖ + ‖Z‖ := by
      have h := norm_sub_le (Y + Z) Z
      rwa [add_sub_cancel_right] at h
    linarith
  -- 积分
  have hσc : ContinuousOn H.σ (uIcc 0 1) := fun x hx => (hσ x hx).continuousAt.continuousWithinAt
  have hgc := cont_ghat (k0 := k0) he
  have hI1 : ∫ x in (0:ℝ)..1, ‖EdE M Mt e x - ell M Mt e‖ ^ p ≤
      ∫ x in (0:ℝ)..1, (‖ghat (k0 := k0) e (H.σ x)‖ ^ p + (2 * R0) ^ p) := by
    refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun x hx => ?_
    · exact (((cont_EdE M Mt he).sub continuous_const).norm.rpow_const fun _ => Or.inr hp0.le).intervalIntegrable _ _
    · exact (((hgc.norm.rpow_const fun _ => Or.inr hp0.le).comp_continuousOn hσc).add
        continuousOn_const).intervalIntegrable
    · refine (Real.rpow_le_rpow (norm_nonneg _) (hpt x hx) hp0.le).trans ?_
      exact rpow_add_le_max (norm_nonneg _) hR00 hp0.le
  rw [intervalIntegral.integral_add (f := fun x => ‖ghat (k0 := k0) e (H.σ x)‖ ^ p)
    (g := fun _ => (2 * R0) ^ p) (((hgc.norm.rpow_const fun _ => Or.inr hp0.le).comp_continuousOn
    hσc).intervalIntegrable) intervalIntegrable_const] at hI1
  simp only [intervalIntegral.integral_const, sub_zero, one_smul, smul_eq_mul, one_mul] at hI1
  have hcov := cov_le hσ0 hσ hσd hlow (hgc.norm.rpow_const fun _ => Or.inr hp0.le)
    (fun y => Real.rpow_nonneg (norm_nonneg _) p)
  have hHY := hy_gen he hk0 hp (H.σ 0) (H.σ 1)
  -- `‖εg‖ = |ε|/|k|`
  have hGG : (HiR (k0 := k0) fun k => ‖e k * gk k‖ ^ (p / (p - 1))) = G :=
    hiR_congr hk0 fun k hk1 _ => by
      rw [← gk_eq hk1, norm_mul, norm_inv, show ‖I * (k : ℂ)‖ = |k| by simp, hq]
      simp only [div_eq_mul_inv]
  rw [hGG] at hHY
  set A := 2 * π / σ0 * G ^ (p - 1)
  have hA0 : 0 ≤ A := by positivity
  have hsum : ∫ x in (0:ℝ)..1, ‖EdE M Mt e x - ell M Mt e‖ ^ p ≤ A + (2 * R0) ^ p := by
    have h1 := mul_le_mul_of_nonneg_left hHY (by positivity : (0:ℝ) ≤ 1 / σ0)
    have : A = 1 / σ0 * (2 * π * G ^ (p - 1)) := by simp only [A]; ring
    rw [this]; linarith
  have hLp0 : 0 ≤ ∫ x in (0:ℝ)..1, ‖EdE M Mt e x - ell M Mt e‖ ^ p :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => by positivity
  have hip : 0 ≤ 1 / p := by positivity
  have hip1 : 1 / p ≤ 1 := by rw [div_le_one hp0]; linarith
  refine (Real.rpow_le_rpow hLp0 hsum hip).trans ?_
  refine (Real.rpow_add_le_add_rpow hA0 (by positivity) hip hip1).trans ?_
  have hB : ((2 * R0) ^ p) ^ (1 / p) = 2 * R0 := by
    rw [one_div, Real.rpow_rpow_inv (by positivity) hp0.ne']
  have hA : A ^ (1 / p) ≤ max 1 (2 * π / σ0) * Nq := by
    simp only [A]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hG0]
    have e : (p - 1) * (1 / p) = 1 / q := by rw [hq]; field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ hNq0
    rcases le_total 1 (2 * π / σ0) with h | h
    · calc (2 * π / σ0) ^ (1 / p) ≤ (2 * π / σ0) ^ (1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h hip1
        _ = 2 * π / σ0 := Real.rpow_one _
        _ ≤ _ := le_max_right _ _
    · exact (Real.rpow_le_one (by positivity) h hip).trans (le_max_left _ _)
  rw [hB]
  have hmax : 0 ≤ max 1 (2 * π / σ0) := le_trans zero_le_one (le_max_left _ _)
  unfold CdecG
  have k1 : 2 * R0 ≤ 2 * Cosc b c1 c2 * L1 + 4 * (Cr + C2c b c1 c2 c3) * Nq := by
    rw [hR0]
    have := mul_le_mul_of_nonneg_left hTle (by norm_num : (0:ℝ) ≤ 2)
    linarith
  have k2 : max 1 (2 * π / σ0) * Nq ≤ max 1 (2 * π / σ0) * (L1 + Nq) :=
    mul_le_mul_of_nonneg_left (by linarith) hmax
  have k3 : 2 * Cosc b c1 c2 * L1 ≤ 2 * Cosc b c1 c2 * (L1 + Nq) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have k4 : 4 * (Cr + C2c b c1 c2 c3) * Nq ≤ 4 * (Cr + C2c b c1 c2 c3) * (L1 + Nq) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e5 : (max 1 (2 * π / σ0) + 2 * Cosc b c1 c2 + 4 * (Cr + C2c b c1 c2 c3)) * (L1 + Nq) =
      max 1 (2 * π / σ0) * (L1 + Nq) + 2 * Cosc b c1 c2 * (L1 + Nq) +
        4 * (Cr + C2c b c1 c2 c3) * (L1 + Nq) := by ring
  linarith

end decG

end PaperVerify.Bao

#print axioms PaperVerify.Bao.hiR_tail_le
#print axioms PaperVerify.Bao.decomp_Lp_gen
