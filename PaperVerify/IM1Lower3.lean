import PaperVerify.IM1Lower2

/-!
# thm:small Step 3：扰动后的 `γ = (d_ς − d_b)/(d_ς + d_b)`

背景 `M`（在 `[0,r₀]` 上 `q = 0`），扰动 `Mt.q = M.q + g`，`g` 支集在 `[0,r₀]`。记
`W(k) = −ik𝓗_g(k)`。若 `|k𝓗_g(±k)| ≤ β`、`|𝓗_g(0)| ≤ β`，则对 `1 ≤ k`，
`|γ(k) − W(k)/2| ≤ (E/(2μ))(c₁³k³‖g‖₁² + βC_d(4A+3)/k²)`（`gam_approx`）。
这里 `C_d` 是 prop:chen(d) 的常数，`A = (1+E)/2`，`E = Ē(μ,Q)`。
-/

open Complex Real MeasureTheory Set Filter Topology intervalIntegral
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen
open scoped ComplexConjugate

namespace PaperVerify.IM1

variable {M Mt : Med} {μ Q K : ℝ} {m : ℕ}

/-- prop:chen(d) 在 `x = 0`：`|d(k) − 1| ≤ C_d/|k|^m` -/
lemma d_sub_one_real (hZ : M.InZ μ Q) (hq : ContDiff ℝ (m + 1) M.q)
    (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K) (hm : 1 ≤ m) {k : ℝ} (hk : 1 ≤ |k|) :
    ‖pz M.q k 0 - 1‖ ≤ Decay.Cdec μ Q K m / |k| ^ m := by
  have h := Decay.chen_d hZ hq hK hm hk (x := 0) ⟨le_rfl, zero_le_one⟩
  rw [pm_zero] at h
  rwa [show conj (pz M.q k 0) - 1 = conj (pz M.q k 0 - 1) by simp, RCLike.norm_conj] at h

set_option maxHeartbeats 800000 in
/-- 逐点近似：`|γ(k) − W(k)/2|` -/
theorem gam_approx (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q)
    (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
    (hqt : ContDiff ℝ (m + 1) Mt.q) (hKt : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i Mt.q x| ≤ K)
    (hm : 3 ≤ m) {g : ℝ → ℝ} (hg : Continuous g) (hqg : ∀ x, Mt.q x = M.q x + g x)
    {r0 : ℝ} (hr1 : r0 ≤ 1) (hflat : ∀ t ∈ Icc (0:ℝ) r0, M.q t = 0)
    (hsupp : ∀ t ∈ Ioc r0 1, g t = 0) {β : ℝ} {k : ℝ} (hk : 1 ≤ k)
    (hβk : ‖(k : ℂ) * Hh g k‖ ≤ β) (hβm : ‖((-k : ℝ) : ℂ) * Hh g (-k)‖ ≤ β)
    (hβ0 : ‖Hh g 0‖ ≤ β) :
    ‖gam Mt M k - (-(I * k) * Hh g k) / 2‖ ≤
      Med.Ebar μ Q / (2 * μ) * (c1D μ Q ^ 3 * k ^ 3 * (∫ t in (0:ℝ)..1, |g t|) ^ 2 +
        β * Decay.Cdec μ Q K m * (4 * ((1 + Med.Ebar μ Q) / 2) + 3) / k ^ 2) := by
  have hμ := hZ.hμ
  have hE : 0 < Med.Ebar μ Q := by unfold Med.Ebar; positivity
  set E := Med.Ebar μ Q with hEdef
  set A := (1 + E) / 2 with hA
  set Cd := Decay.Cdec μ Q K m with hCd
  set c1 := c1D μ Q with hc1
  set Lg := ∫ t in (0:ℝ)..1, |g t| with hLg
  have hk0 : 0 < k := by linarith
  have hkabs : 1 ≤ |k| := by rw [abs_of_pos hk0]; exact hk
  have hβ : 0 ≤ β := (norm_nonneg _).trans hβ0
  set d := pz M.q (k:ℂ) 0 with hd
  set dt := pz Mt.q (k:ℂ) 0 with hdt
  have hb := data_uhp_bounds hZ (k : ℂ) (by simp)
  have hbt := data_uhp_bounds hZt (k : ℂ) (by simp)
  have hd1 : ‖d - 1‖ ≤ Cd / k ^ m := by
    have := d_sub_one_real hZ hq hK (by omega) hkabs; rwa [abs_of_pos hk0] at this
  have hdt1 : ‖dt - 1‖ ≤ Cd / k ^ m := by
    have := d_sub_one_real hZt hqt hKt (by omega) hkabs; rwa [abs_of_pos hk0] at this
  have hkm : 0 < k ^ m := by positivity
  have hCd0 : 0 ≤ Cd := by
    have := (norm_nonneg _).trans hd1
    rwa [le_div_iff₀ hkm, zero_mul] at this
  -- 入口公式与余项
  have hent := dDer_entrance hZ hg k hr1 hflat hsupp
  have hrem := forward_rem_le hZ hZt hg hqg k
  rw [← hd] at hent
  rw [← hd, ← hdt] at hrem
  set V := dDer M g k with hV
  set H := Hh g k with hH
  set H0 := Hh g 0 with hH0
  set Hm := Hh g (-k) with hHm
  set W := -(I * k) * H with hW
  set am := (1 - d) / 2 with ham
  set ap := (1 + d) / 2 with hap
  have hap_le : ‖ap‖ ≤ A := by
    rw [hap, norm_div, Complex.norm_two]
    have := norm_add_le (1:ℂ) d
    rw [norm_one] at this; rw [hA]; linarith [hb.1]
  have ham_le : ‖am‖ ≤ Cd / (2 * k ^ m) := by
    rw [ham, norm_div, Complex.norm_two, norm_sub_rev]
    calc ‖d - 1‖ / 2 ≤ Cd / k ^ m / 2 := by linarith
      _ = Cd / (2 * k ^ m) := by ring
  have ham_A : ‖am‖ ≤ A := by
    rw [ham, norm_div, Complex.norm_two]
    have := norm_sub_le (1:ℂ) d
    rw [norm_one] at this; rw [hA]; linarith [hb.1]
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  -- `V − W`
  have eVW : V - W = am * ((ap + 1) * (I * k * H) - 2 * ap * (I * k * H0) -
      am * (I * k * Hm)) := by
    rw [hent, hW, ham, hap]; ring
  have n1 : ‖I * k * H‖ ≤ β := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, ← norm_mul]; exact hβk
  have n2 : ‖I * k * H0‖ ≤ k * β := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hk0.le]
    exact mul_le_mul_of_nonneg_left hβ0 hk0.le
  have n3 : ‖I * k * Hm‖ ≤ β := by
    have : I * (k : ℂ) * Hm = -(I * (((-k : ℝ) : ℂ) * Hm)) := by push_cast; ring
    rw [this, norm_neg, norm_mul, Complex.norm_I, one_mul]; exact hβm
  have hVW : ‖V - W‖ ≤ Cd / (2 * k ^ m) * (β * (4 * A + 1) * k) := by
    rw [eVW, norm_mul]
    refine mul_le_mul ham_le ?_ (norm_nonneg _) (by positivity)
    have t1 : ‖(ap + 1) * (I * k * H)‖ ≤ (A + 1) * β := by
      rw [norm_mul]
      exact mul_le_mul ((norm_add_le _ _).trans (by rw [norm_one]; linarith)) n1 (norm_nonneg _)
        (by linarith)
    have t2 : ‖2 * ap * (I * k * H0)‖ ≤ 2 * A * (k * β) := by
      rw [norm_mul, norm_mul, Complex.norm_two]
      exact mul_le_mul (by linarith) n2 (norm_nonneg _) (by linarith)
    have t3 : ‖am * (I * k * Hm)‖ ≤ A * β := by
      rw [norm_mul]; exact mul_le_mul ham_A n3 (norm_nonneg _) hA0
    calc _ ≤ ‖(ap + 1) * (I * k * H)‖ + ‖2 * ap * (I * k * H0)‖ + ‖am * (I * k * Hm)‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ (A + 1) * β + 2 * A * (k * β) + A * β := by linarith
      _ ≤ β * (4 * A + 1) * k := by
          nlinarith [mul_nonneg (mul_nonneg hβ (by linarith : 0 ≤ 2 * A + 1)) (by linarith : 0 ≤ k - 1)]
  -- `P = d̃ + d`
  obtain ⟨P, hP⟩ : ∃ P, P = dt + d := ⟨_, rfl⟩
  have hPre : 2 * (μ / E) ≤ P.re := by rw [hP, Complex.add_re]; linarith [hb.2, hbt.2]
  have hPn : 2 * (μ / E) ≤ ‖P‖ := hPre.trans (Complex.re_le_norm P)
  have hP0 : P ≠ 0 := by
    intro h; rw [h, norm_zero] at hPn; have : 0 < μ / E := by positivity
    linarith
  have hW1 : ‖W * (1 - P / 2)‖ ≤ β * (Cd / k ^ m) := by
    rw [norm_mul]
    have hW : ‖W‖ ≤ β := by
      rw [hW, neg_mul, norm_neg]; exact n1
    have h2 : ‖1 - P / 2‖ ≤ Cd / k ^ m := by
      have : 1 - P / 2 = -((dt - 1) + (d - 1)) / 2 := by rw [hP]; ring
      rw [this, norm_div, norm_neg, Complex.norm_two]
      have := norm_add_le (dt - 1) (d - 1)
      linarith
    exact mul_le_mul hW h2 (norm_nonneg _) hβ
  -- 组装
  have egam : gam Mt M k - W / 2 = ((dt - d - V) + (V - W) + W * (1 - P / 2)) / P := by
    have hP0' : dt + d ≠ 0 := hP ▸ hP0
    rw [hP, gam, ← hd, ← hdt]
    field_simp
    ring
  rw [egam, norm_div]
  have hnum : ‖(dt - d - V) + (V - W) + W * (1 - P / 2)‖ ≤
      c1 ^ 3 * k ^ 3 * Lg ^ 2 + β * Cd * (4 * A + 3) / k ^ 2 := by
    have hk3 : |k| ^ 3 = k ^ 3 := by rw [abs_of_pos hk0]
    rw [hk3] at hrem
    have hkm2 : k ^ 2 ≤ k ^ (m - 1) := pow_le_pow_right₀ hk (by omega)
    have hsplit : k ^ m = k ^ (m - 1) * k := by
      rw [← pow_succ]; congr 1; omega
    have hkm1 : 0 < k ^ (m - 1) := pow_pos hk0 _
    have e2a : Cd / (2 * k ^ m) * (β * (4 * A + 1) * k) = β * Cd * (4 * A + 1) / (2 * k ^ (m - 1)) := by
      rw [hsplit]; field_simp
    have e2b : β * (Cd / k ^ m) ≤ β * Cd / k ^ (m - 1) := by
      rw [hsplit]
      calc β * (Cd / (k ^ (m - 1) * k)) ≤ β * (Cd / k ^ (m - 1)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hCd0 hkm1 (by nlinarith)) hβ
        _ = β * Cd / k ^ (m - 1) := by ring
    have e2c : β * Cd * (4 * A + 1) / (2 * k ^ (m - 1)) + β * Cd / k ^ (m - 1) =
        β * Cd * (4 * A + 3) / (2 * k ^ (m - 1)) := by
      field_simp; ring
    have e3 : β * Cd * (4 * A + 3) / (2 * k ^ (m - 1)) ≤ β * Cd * (4 * A + 3) / k ^ 2 := by
      have hnn : 0 ≤ β * Cd * (4 * A + 3) := mul_nonneg (mul_nonneg hβ hCd0) (by linarith)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : k ^ 2 ≤ 2 * k ^ (m - 1) := by nlinarith [pow_pos hk0 (m - 1)]
      exact mul_le_mul_of_nonneg_left this hnn
    calc _ ≤ ‖dt - d - V‖ + ‖V - W‖ + ‖W * (1 - P / 2)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ c1 ^ 3 * k ^ 3 * Lg ^ 2 + (Cd / (2 * k ^ m) * (β * (4 * A + 1) * k) + β * (Cd / k ^ m)) := by
          linarith
      _ ≤ _ := by linarith
  have hPinv : 1 / ‖P‖ ≤ E / (2 * μ) := by
    rw [div_le_div_iff₀ (by linarith [show 0 < 2 * (μ / E) by positivity]) (by positivity)]
    have : 2 * (μ / E) * E = 2 * μ := by field_simp
    nlinarith
  calc ‖(dt - d - V) + (V - W) + W * (1 - P / 2)‖ / ‖P‖
      = ‖(dt - d - V) + (V - W) + W * (1 - P / 2)‖ * (1 / ‖P‖) := by ring
    _ ≤ (c1 ^ 3 * k ^ 3 * Lg ^ 2 + β * Cd * (4 * A + 3) / k ^ 2) * (E / (2 * μ)) :=
        mul_le_mul hnum hPinv (by positivity)
          (add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (c1D_nonneg hZ) 3) (by positivity))
            (by positivity)) (div_nonneg (mul_nonneg (mul_nonneg hβ hCd0) (by linarith))
            (by positivity)))
    _ = _ := by ring

end PaperVerify.IM1

#print axioms PaperVerify.IM1.gam_approx
