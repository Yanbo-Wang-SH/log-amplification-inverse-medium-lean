import PaperVerify.IM1Lower5
import PaperVerify.IM1Upper

/-!
# thm:lead（一）：`ℓ` 为实数；扰动数据的精确上界 (eq:Vsup)

* `ell_im_zero`：实介质的数据满足 `d(−k) = conj d(k)`，故 `ℓ(ε)` 是实数，`|Re ℓ| = |ℓ|`；
* `eps_sharp`：`q_b` 在入口段平坦、`g` 支集在入口段内，
  `‖k𝓗_g(k)‖ ≤ σ(1+η)`、`‖k𝓗_g(k)‖ ≤ σβ|k|`、`‖𝓗_g(0)‖ ≤ σβ` 时
  `|d_{q_b+g} − d_{q_b}| ≤ σ V_b(η,β) + c₁³K³‖g‖₁²`，其中 `V_b → 1`（`η, β → 0`）。
  对 `|k|√β ≤ 1` 用 (eq:smallfreq)，否则用 `α₋ = O(k^{−m})` 与 (eq:unitbound)；
  论文取 `k_* = (K/N)^{1/m}`，这里取 `k_* = β^{−1/2}`。
-/

open Complex Real MeasureTheory Set Filter Topology intervalIntegral
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen
open scoped ComplexConjugate

namespace PaperVerify.IM1

variable {M Mt : Med} {μ Q K : ℝ} {m : ℕ}

/-- `ℓ(ε)` 是实数 -/
lemma ell_im_zero {a : ℝ} (T Tt : TS a) (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q) (ha : 1 ≤ a)
    (hd : ∀ k, T.d k = pz M.q k 0) (hdt : ∀ k, Tt.d k = pz Mt.q k 0) :
    (Bao.ell T Tt (eps T Tt)).im = 0 := by
  have hpt : ∀ k : ℝ, k ≠ 0 → eps T Tt k * (I * k)⁻¹ * (PP T Tt 0 k)⁻¹ = -I * (gam M Mt k / k) :=
    fun k hk => by
      have h1 : eps T Tt k = pz M.q k 0 - pz Mt.q k 0 := by simp only [eps, hd, hdt]
      have h2 : PP T Tt 0 k = pz M.q k 0 + pz Mt.q k 0 := by simp only [PP, T.init, Tt.init, hd, hdt]
      rw [h1, h2, gam, mul_inv, Complex.inv_I]
      ring
  have e1 : ∫ k in -a..(-1), eps T Tt k * (I * k)⁻¹ * (PP T Tt 0 k)⁻¹ =
      ∫ k in -a..(-1), -I * (gam M Mt k / k) := intervalIntegral.integral_congr fun k hk => by
    rw [uIcc_of_le (by linarith)] at hk; exact hpt k (by linarith [hk.2])
  have e2 : ∫ k in (1:ℝ)..a, eps T Tt k * (I * k)⁻¹ * (PP T Tt 0 k)⁻¹ =
      ∫ k in (1:ℝ)..a, -I * (gam M Mt k / k) := intervalIntegral.integral_congr fun k hk => by
    rw [uIcc_of_le ha] at hk; exact hpt k (by linarith [hk.1])
  unfold Bao.ell Hi
  rw [e1, e2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← mul_add]
  have hc : Continuous fun x : ℝ => gam M Mt (x : ℂ) := continuous_gam hZt hZ
  have hu : ∀ x ∈ uIcc (1:ℝ) a, ((x : ℝ) : ℂ) ≠ 0 := fun x hx => by
    rw [uIcc_of_le ha] at hx; exact_mod_cast (show x ≠ 0 by linarith [hx.1])
  have hu' : ∀ x ∈ uIcc (1:ℝ) a, (((-x : ℝ)) : ℂ) ≠ 0 := fun x hx => by
    rw [uIcc_of_le ha] at hx; exact_mod_cast (show -x ≠ 0 by linarith [hx.1])
  have hi1 : IntervalIntegrable (fun x : ℝ => gam M Mt ((-x : ℝ) : ℂ) / ((-x : ℝ) : ℂ)) volume 1 a :=
    ContinuousOn.intervalIntegrable ((hc.comp continuous_neg).continuousOn.div
      (Complex.continuous_ofReal.comp continuous_neg).continuousOn hu')
  have hi2 : IntervalIntegrable (fun x : ℝ => gam M Mt (x : ℂ) / (x : ℂ)) volume 1 a :=
    ContinuousOn.intervalIntegrable (hc.continuousOn.div Complex.continuous_ofReal.continuousOn hu)
  have hA : ∫ k in -a..(-1), gam M Mt k / k =
      ∫ x in (1:ℝ)..a, gam M Mt ((-x : ℝ) : ℂ) / ((-x : ℝ) : ℂ) :=
    (intervalIntegral.integral_comp_neg (f := fun k : ℝ => gam M Mt k / k) (a := 1) (b := a)).symm
  rw [hA, ← intervalIntegral.integral_add hi1 hi2]
  have hpt2 : ∀ x : ℝ, gam M Mt ((-x : ℝ) : ℂ) / ((-x : ℝ) : ℂ) + gam M Mt (x : ℂ) / (x : ℂ) =
      (((2 * (gam M Mt x / x).im) : ℝ) : ℂ) * I := by
    intro x
    have h1 : gam M Mt ((-x : ℝ) : ℂ) / ((-x : ℝ) : ℂ) = -conj (gam M Mt x / x) := by
      rw [gam_conj hZt hZ x, map_div₀, Complex.conj_ofReal, ofReal_neg, div_neg]
    rw [h1]
    apply Complex.ext <;> simp <;> ring
  rw [intervalIntegral.integral_congr (g := fun x : ℝ => (((2 * (gam M Mt x / x).im) : ℝ) : ℂ) * I)
    (fun x _ => hpt2 x), intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
  simp [Complex.mul_im, Complex.mul_re]

lemma ell_re_abs {a : ℝ} (T Tt : TS a) (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q) (ha : 1 ≤ a)
    (hd : ∀ k, T.d k = pz M.q k 0) (hdt : ∀ k, Tt.d k = pz Mt.q k 0) :
    |(Bao.ell T Tt (eps T Tt)).re| = ‖Bao.ell T Tt (eps T Tt)‖ :=
  Complex.abs_re_eq_norm.2 (ell_im_zero T Tt hZ hZt ha hd hdt)

/-- `V_b(η,β) = max(4A²√β, (1+c)²(1+η) + 2(1+c)c + c²(1+η))`，`A = (1+E)/2`，`c = C_dβ/2` -/
noncomputable def Vb (E Cd η β : ℝ) : ℝ :=
  max (4 * ((1 + E) / 2) ^ 2 * Real.sqrt β)
    ((1 + Cd * β / 2) ^ 2 * (1 + η) + 2 * (1 + Cd * β / 2) * (Cd * β / 2) +
      (Cd * β / 2) ^ 2 * (1 + η))

theorem eps_sharp (hZ : M.InZ μ Q) (hZt : Mt.InZ μ Q)
    (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
    (hm : 2 ≤ m) {g : ℝ → ℝ} (hg : Continuous g) (hqg : ∀ x, Mt.q x = M.q x + g x)
    {r0 : ℝ} (hr1 : r0 ≤ 1) (hflat : ∀ t ∈ Icc (0:ℝ) r0, M.q t = 0)
    (hsupp : ∀ t ∈ Ioc r0 1, g t = 0) {Kc σ η β : ℝ} (hσ : 0 ≤ σ) (hη : 0 ≤ η)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hu : ∀ k : ℝ, |k| ≤ Kc → ‖(k : ℂ) * Hh g k‖ ≤ σ * (1 + η))
    (hs : ∀ k : ℝ, |k| ≤ Kc → ‖(k : ℂ) * Hh g k‖ ≤ σ * β * |k|)
    (hH0 : ‖Hh g 0‖ ≤ σ * β) {k : ℝ} (hk : |k| ≤ Kc) :
    ‖pz Mt.q (k : ℂ) 0 - pz M.q (k : ℂ) 0‖ ≤
      σ * Vb (Med.Ebar μ Q) (Decay.Cdec μ Q K m) η β +
        c1D μ Q ^ 3 * Kc ^ 3 * (∫ t in (0:ℝ)..1, |g t|) ^ 2 := by
  have hμ := hZ.hμ
  have hE : 0 < Med.Ebar μ Q := by unfold Med.Ebar; positivity
  have hCd0 : 0 ≤ Decay.Cdec μ Q K m := by
    have h1 : (1:ℝ) ≤ |1| := by simp
    have := (norm_nonneg _).trans (d_sub_one_real hZ hq hK (by omega) h1)
    simpa using this
  set E := Med.Ebar μ Q with hEdef
  set A := (1 + E) / 2 with hA
  set Cd := Decay.Cdec μ Q K m with hCd
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  set d := pz M.q (k:ℂ) 0 with hd
  have hb := data_uhp_bounds hZ (k : ℂ) (by simp)
  rw [← hEdef] at hb
  have hent := dDer_entrance hZ hg k hr1 hflat hsupp
  have hrem := forward_rem_le hZ hZt hg hqg k
  rw [← hd] at hent hrem
  set am := (1 - d) / 2 with ham
  set ap := (1 + d) / 2 with hap
  have hap_le : ‖ap‖ ≤ A := by
    rw [hap, norm_div, Complex.norm_two]
    have := norm_add_le (1:ℂ) d
    rw [norm_one] at this; rw [hA]; linarith [hb.1]
  have ham_A : ‖am‖ ≤ A := by
    rw [ham, norm_div, Complex.norm_two]
    have := norm_sub_le (1:ℂ) d
    rw [norm_one] at this; rw [hA]; linarith [hb.1]
  have hap_eq : ap = 1 - am := by rw [hap, ham]; ring
  set c := Cd * β / 2 with hc
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have n1 : ‖(k : ℂ) * Hh g k‖ ≤ σ * (1 + η) := hu k hk
  have n3 : ‖(k : ℂ) * Hh g (-k)‖ ≤ σ * (1 + η) := by
    have := hu (-k) (by rwa [abs_neg])
    rw [ofReal_neg, neg_mul, norm_neg] at this; exact this
  have s1 : ‖(k : ℂ) * Hh g k‖ ≤ σ * β * |k| := hs k hk
  have s3 : ‖(k : ℂ) * Hh g (-k)‖ ≤ σ * β * |k| := by
    have := hs (-k) (by rwa [abs_neg])
    rw [ofReal_neg, neg_mul, norm_neg, abs_neg] at this; exact this
  have s0 : ‖(k : ℂ) * Hh g 0‖ ≤ σ * β * |k| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |k| * ‖Hh g 0‖ ≤ |k| * (σ * β) := mul_le_mul_of_nonneg_left hH0 (abs_nonneg _)
      _ = σ * β * |k| := by ring
  have e : -(I * k) * (ap ^ 2 * Hh g k + 2 * ap * am * Hh g 0 + am ^ 2 * Hh g (-k)) =
      -I * (ap ^ 2 * ((k : ℂ) * Hh g k) + 2 * ap * (am * ((k : ℂ) * Hh g 0)) +
        am ^ 2 * ((k : ℂ) * Hh g (-k))) := by ring
  rw [e] at hent
  generalize (k : ℂ) * Hh g k = X1 at hent n1 s1
  generalize (k : ℂ) * Hh g 0 = X0 at hent s0
  generalize (k : ℂ) * Hh g (-k) = X3 at hent n3 s3
  have hV3 : ‖dDer M g k‖ ≤ ‖ap‖ ^ 2 * ‖X1‖ + 2 * ‖ap‖ * (‖am‖ * ‖X0‖) + ‖am‖ ^ 2 * ‖X3‖ := by
    rw [hent, norm_mul, norm_neg, Complex.norm_I, one_mul]
    calc _ ≤ ‖ap ^ 2 * X1‖ + ‖2 * ap * (am * X0)‖ + ‖am ^ 2 * X3‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ = _ := by simp only [norm_mul, norm_pow, Complex.norm_two]
  have hσβk : 0 ≤ σ * β * |k| := by positivity
  have hV : ‖dDer M g k‖ ≤ σ * Vb E Cd η β := by
    by_cases hcase : |k| * Real.sqrt β ≤ 1
    · have hsq := Real.sqrt_nonneg β
      have hkb : |k| * β ≤ Real.sqrt β := by
        have : |k| * β = (|k| * Real.sqrt β) * Real.sqrt β := by
          rw [mul_assoc, Real.mul_self_sqrt hβ0]
        rw [this]
        calc |k| * Real.sqrt β * Real.sqrt β ≤ 1 * Real.sqrt β := mul_le_mul_of_nonneg_right hcase hsq
          _ = Real.sqrt β := one_mul _
      have t1 : ‖ap‖ ^ 2 * ‖X1‖ ≤ A ^ 2 * (σ * β * |k|) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hap_le 2) s1 (norm_nonneg _) (by positivity)
      have t2 : 2 * ‖ap‖ * (‖am‖ * ‖X0‖) ≤ 2 * A * (A * (σ * β * |k|)) :=
        mul_le_mul (by linarith) (mul_le_mul ham_A s0 (norm_nonneg _) hA0)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      have t3 : ‖am‖ ^ 2 * ‖X3‖ ≤ A ^ 2 * (σ * β * |k|) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ham_A 2) s3 (norm_nonneg _) (by positivity)
      have t4 : 4 * A ^ 2 * (σ * β * |k|) ≤ σ * (4 * A ^ 2 * Real.sqrt β) := by
        have := mul_le_mul_of_nonneg_left hkb (mul_nonneg (by positivity : (0:ℝ) ≤ 4 * A ^ 2) hσ)
        calc 4 * A ^ 2 * (σ * β * |k|) = 4 * A ^ 2 * σ * (|k| * β) := by ring
          _ ≤ 4 * A ^ 2 * σ * Real.sqrt β := this
          _ = σ * (4 * A ^ 2 * Real.sqrt β) := by ring
      have t5 : σ * (4 * A ^ 2 * Real.sqrt β) ≤ σ * Vb E Cd η β :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) hσ
      linarith
    · push_neg at hcase
      have hsq1 : Real.sqrt β ≤ 1 := by
        have := Real.sqrt_le_sqrt hβ1; rwa [Real.sqrt_one] at this
      have hk1 : 1 ≤ |k| := by
        have := mul_le_mul_of_nonneg_left hsq1 (abs_nonneg k); linarith
      have hkp : 0 < |k| := by linarith
      have hk2 : 1 < |k| ^ 2 * β := by
        have : |k| ^ 2 * β = (|k| * Real.sqrt β) ^ 2 := by rw [mul_pow, Real.sq_sqrt hβ0]
        rw [this]; nlinarith
      have hkm2 : |k| ^ 2 ≤ |k| ^ m := pow_le_pow_right₀ hk1 hm
      have hd1 := d_sub_one_real hZ hq hK (by omega) hk1
      rw [← hd, ← hCd] at hd1
      have ham1 : ‖am‖ ≤ Cd / |k| ^ m / 2 := by
        rw [ham, norm_div, Complex.norm_two, norm_sub_rev]; linarith
      have hinv : Cd / |k| ^ m ≤ Cd * β := by
        rw [div_le_iff₀ (by positivity)]
        have : 1 ≤ β * |k| ^ m := by nlinarith
        nlinarith
      have hamc : ‖am‖ ≤ c := by rw [hc]; linarith
      have hkam : |k| * ‖am‖ ≤ Cd / 2 := by
        have hkm : |k| ≤ |k| ^ m := le_self_pow₀ hk1 (by omega)
        have h2 : |k| * (Cd / |k| ^ m / 2) ≤ Cd / 2 := by
          rw [show |k| * (Cd / |k| ^ m / 2) = Cd * (|k| / |k| ^ m) / 2 by ring]
          have : |k| / |k| ^ m ≤ 1 := by rw [div_le_one (by positivity)]; exact hkm
          have := mul_le_mul_of_nonneg_left this hCd0
          linarith
        have := mul_le_mul_of_nonneg_left ham1 (abs_nonneg k)
        linarith
      have hapc : ‖ap‖ ≤ 1 + c := by
        rw [hap_eq]
        have := norm_sub_le (1:ℂ) am
        rw [norm_one] at this; linarith
      have hX0 : ‖am‖ * ‖X0‖ ≤ σ * c := by
        have h1 : ‖am‖ * ‖X0‖ ≤ ‖am‖ * (σ * β * |k|) :=
          mul_le_mul_of_nonneg_left s0 (norm_nonneg _)
        have h2 : ‖am‖ * (σ * β * |k|) = (|k| * ‖am‖) * (σ * β) := by ring
        have h3 : (|k| * ‖am‖) * (σ * β) ≤ Cd / 2 * (σ * β) :=
          mul_le_mul_of_nonneg_right hkam (by positivity)
        have h4 : Cd / 2 * (σ * β) = σ * c := by rw [hc]; ring
        linarith
      have t1 : ‖ap‖ ^ 2 * ‖X1‖ ≤ (1 + c) ^ 2 * (σ * (1 + η)) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hapc 2) n1 (norm_nonneg _) (by positivity)
      have t2 : 2 * ‖ap‖ * (‖am‖ * ‖X0‖) ≤ 2 * (1 + c) * (σ * c) :=
        mul_le_mul (by linarith) hX0 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      have t3 : ‖am‖ ^ 2 * ‖X3‖ ≤ c ^ 2 * (σ * (1 + η)) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hamc 2) n3 (norm_nonneg _) (by positivity)
      have t5 : σ * ((1 + c) ^ 2 * (1 + η) + 2 * (1 + c) * c + c ^ 2 * (1 + η)) ≤ σ * Vb E Cd η β :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hσ
      have e5 : (1 + c) ^ 2 * (σ * (1 + η)) + 2 * (1 + c) * (σ * c) + c ^ 2 * (σ * (1 + η)) =
          σ * ((1 + c) ^ 2 * (1 + η) + 2 * (1 + c) * c + c ^ 2 * (1 + η)) := by ring
      linarith
  have hk3 : |k| ^ 3 ≤ Kc ^ 3 := pow_le_pow_left₀ (abs_nonneg k) hk 3
  have hrem' : ‖pz Mt.q (k:ℂ) 0 - d - dDer M g k‖ ≤
      c1D μ Q ^ 3 * Kc ^ 3 * (∫ t in (0:ℝ)..1, |g t|) ^ 2 := by
    refine hrem.trans ?_
    have h0 : 0 ≤ c1D μ Q ^ 3 := pow_nonneg (c1D_nonneg hZ) 3
    have : c1D μ Q ^ 3 * |k| ^ 3 ≤ c1D μ Q ^ 3 * Kc ^ 3 := mul_le_mul_of_nonneg_left hk3 h0
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  calc ‖pz Mt.q (k:ℂ) 0 - d‖ = ‖(pz Mt.q (k:ℂ) 0 - d - dDer M g k) + dDer M g k‖ := by
        rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by linarith

end PaperVerify.IM1

#print axioms PaperVerify.IM1.ell_im_zero
#print axioms PaperVerify.IM1.eps_sharp
