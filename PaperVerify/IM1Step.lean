import PaperVerify.IM1Bump

/-!
# lem:onesided：磨光阶梯函数

`gstep σ m t = Φ(t/σ) − Φ(t/σ − m)` 是 `𝟏_{[0,mσ]}` 与 `σ⁻¹φ(·/σ)` 的卷积：
* 支集在 `[σ/4, (m+1)σ]`，取值在 `[-1,1]`；
* `r` 阶导数 `≤ 2B σ^{-r}`；
* `k ≠ 0` 时 `∫₀^{(m+1)σ} g e^{2ikt} dt = φ̂(θ)(e^{imθ} − 1)/(2ik)`，`θ = 2kσ`。
-/

open Real Set MeasureTheory intervalIntegral Complex
open scoped ContDiff

namespace PaperVerify.IM1

/-- 磨光阶梯函数 -/
noncomputable def gstep (σ : ℝ) (m : ℕ) (t : ℝ) : ℝ := Phi (t / σ) - Phi (t / σ - m)

/-- `φ̂` 的被积函数 -/
noncomputable def pint (θ v : ℝ) : ℂ := (phi v : ℂ) * cexp (I * θ * v)

/-- 平移后的被积函数 -/
noncomputable def pint2 (θ : ℝ) (m : ℕ) (v : ℝ) : ℂ := cexp (I * θ * m) * pint θ (v - m)

lemma phat_eq (θ : ℝ) : phat θ = ∫ v in (0:ℝ)..1, pint θ v := rfl

lemma continuous_pint (θ : ℝ) : Continuous (pint θ) := continuous_phat_integrand θ

lemma phat_ext {a c : ℝ} (ha : a ≤ 0) (hc : 1 ≤ c) (θ : ℝ) :
    ∫ v in a..c, pint θ v = phat θ := by
  have hi : ∀ x y : ℝ, IntervalIntegrable (pint θ) volume x y :=
    fun x y => (continuous_pint θ).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi a 0) (hi 0 c),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 c)]
  have z1 : ∫ v in a..0, pint θ v = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℂ)) fun v hv => ?_]
    · simp
    · rw [uIcc_of_le ha] at hv
      show pint θ v = 0
      rw [pint, phi_eq_zero (Or.inl (by linarith [hv.2])), ofReal_zero, zero_mul]
  have z2 : ∫ v in (1:ℝ)..c, pint θ v = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℂ)) fun v hv => ?_]
    · simp
    · rw [uIcc_of_le hc] at hv
      show pint θ v = 0
      rw [pint, phi_eq_zero (Or.inr (by linarith [hv.1])), ofReal_zero, zero_mul]
  rw [z1, z2, phat_eq]; ring

variable {σ : ℝ}

lemma gstep_eq_zero_left (hσ : 0 < σ) (m : ℕ) {t : ℝ} (ht : t ≤ σ / 4) : gstep σ m t = 0 := by
  have h1 : t / σ ≤ 1 / 4 := by rw [div_le_iff₀ hσ]; linarith
  have h2 : t / σ - m ≤ 1 / 4 := by have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith
  rw [gstep, Phi_eq_zero h1, Phi_eq_zero h2, sub_zero]

lemma gstep_eq_zero_right (hσ : 0 < σ) (m : ℕ) {t : ℝ} (ht : (m + 1) * σ ≤ t) :
    gstep σ m t = 0 := by
  have h1 : m + 1 ≤ t / σ := by rw [le_div_iff₀ hσ]; exact ht
  have h2 : 3 / 4 ≤ t / σ := by have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have h3 : 3 / 4 ≤ t / σ - m := by linarith
  rw [gstep, Phi_eq_one h2, Phi_eq_one h3, sub_self]

lemma abs_gstep_le (m : ℕ) (t : ℝ) : |gstep σ m t| ≤ 1 := by
  have a := Phi_mem (t / σ); have b := Phi_mem (t / σ - m)
  rw [gstep, abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]

lemma continuous_gstep (σ : ℝ) (m : ℕ) : Continuous (gstep σ m) :=
  ((Phi_contDiff 0).continuous.comp (continuous_id.div_const σ)).sub
    ((Phi_contDiff 0).continuous.comp ((continuous_id.div_const σ).sub continuous_const))

lemma gstep_contDiff (σ : ℝ) (m n : ℕ) : ContDiff ℝ n (gstep σ m) :=
  ((Phi_contDiff n).comp (contDiff_id.div_const σ)).sub
    ((Phi_contDiff n).comp ((contDiff_id.div_const σ).sub contDiff_const))

lemma iteratedDeriv_gstep (σ : ℝ) (m r : ℕ) (t : ℝ) :
    iteratedDeriv r (gstep σ m) t =
      σ⁻¹ ^ r * (iteratedDeriv r Phi (σ⁻¹ * t) - iteratedDeriv r Phi (σ⁻¹ * t - m)) := by
  have e : gstep σ m = (fun t => Phi (σ⁻¹ * t)) - (fun t => Phi (σ⁻¹ * t - m)) := by
    funext t; simp only [gstep, Pi.sub_apply, div_eq_inv_mul]
  have h1 : ContDiff ℝ r (fun t => Phi (σ⁻¹ * t)) :=
    (Phi_contDiff r).comp (contDiff_const.mul contDiff_id)
  have hS : ContDiff ℝ r (fun u => Phi (u - m)) :=
    (Phi_contDiff r).comp (contDiff_id.sub contDiff_const)
  have h2 : ContDiff ℝ r (fun t => Phi (σ⁻¹ * t - m)) := hS.comp (contDiff_const.mul contDiff_id)
  rw [e, iteratedDeriv_sub h1.contDiffAt h2.contDiffAt,
    iteratedDeriv_comp_const_mul (f := Phi) (Phi_contDiff r) σ⁻¹,
    iteratedDeriv_comp_const_mul (f := fun u => Phi (u - m)) hS σ⁻¹,
    iteratedDeriv_comp_sub_const]
  beta_reduce
  ring

lemma abs_iteratedDeriv_gstep_le {s : ℕ} {B : ℝ}
    (hB : ∀ r ≤ s, ∀ x, |iteratedDeriv r Phi x| ≤ B) (hσ : 0 < σ) (m : ℕ) {r : ℕ} (hr : r ≤ s)
    (t : ℝ) : |iteratedDeriv r (gstep σ m) t| ≤ 2 * B * σ⁻¹ ^ r := by
  rw [iteratedDeriv_gstep, abs_mul, abs_of_pos (by positivity)]
  have h0 := abs_sub (iteratedDeriv r Phi (σ⁻¹ * t)) (iteratedDeriv r Phi (σ⁻¹ * t - m))
  have h1 := hB r hr (σ⁻¹ * t)
  have h2 := hB r hr (σ⁻¹ * t - m)
  have h3 : |iteratedDeriv r Phi (σ⁻¹ * t) - iteratedDeriv r Phi (σ⁻¹ * t - m)| ≤ 2 * B := by
    linarith
  calc σ⁻¹ ^ r * |iteratedDeriv r Phi (σ⁻¹ * t) - iteratedDeriv r Phi (σ⁻¹ * t - m)|
      ≤ σ⁻¹ ^ r * (2 * B) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 2 * B * σ⁻¹ ^ r := by ring

/-- 阶梯函数的傅里叶变换 -/
lemma fourier_gstep (hσ : 0 < σ) (m : ℕ) {k : ℝ} (hk : k ≠ 0) :
    ∫ t in (0:ℝ)..((m + 1) * σ), (gstep σ m t : ℂ) * cexp (2 * I * k * t) =
      phat (2 * k * σ) * (cexp (I * (2 * k * σ : ℝ) * m) - 1) / (2 * I * k) := by
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hσc : (σ:ℂ) ≠ 0 := by exact_mod_cast hσ0
  have hkc' : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  have hkc : (2 * I * k : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hkc'
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 2 * k * σ := ⟨_, rfl⟩
  rw [← hθ]
  -- 导数
  have hu : ∀ t, HasDerivAt (fun t => (gstep σ m t : ℂ))
      ((phi (t / σ) * (1 / σ) - phi (t / σ - m) * (1 / σ) : ℝ) : ℂ) t := by
    intro t
    have h1 := (hasDerivAt_Phi (t / σ)).comp t ((hasDerivAt_id' t).div_const σ)
    have h2 := (hasDerivAt_Phi (t / σ - m)).comp t
      (((hasDerivAt_id' t).div_const σ).sub_const (m:ℝ))
    exact (h1.sub h2).ofReal_comp
  have hv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => cexp (2 * I * k * t) / (2 * I * k))
      (cexp (2 * I * k * t)) t := by
    intro t
    have h := (((hasDerivAt_id' t).ofReal_comp).const_mul (2 * I * k)).cexp.div_const (2 * I * k)
    convert h using 1
    rw [ofReal_one, mul_one, mul_div_assoc, div_self hkc, mul_one]
  have hcu : Continuous fun t : ℝ =>
      ((phi (t / σ) * (1 / σ) - phi (t / σ - m) * (1 / σ) : ℝ) : ℂ) :=
    continuous_ofReal.comp (((continuous_phi.comp (continuous_id.div_const σ)).mul continuous_const).sub
      ((continuous_phi.comp ((continuous_id.div_const σ).sub continuous_const)).mul continuous_const))
  have hce : Continuous fun t : ℝ => cexp (2 * I * k * t) :=
    Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := (m + 1) * σ)
    (fun t _ => hu t) (fun t _ => hv t) (hcu.intervalIntegrable _ _) (hce.intervalIntegrable _ _)
  simp only [gstep_eq_zero_right hσ m le_rfl, gstep_eq_zero_left hσ m (by positivity : (0:ℝ) ≤ σ / 4),
    ofReal_zero, zero_mul, sub_zero, zero_sub] at hibp
  rw [hibp]
  -- 两个积分
  have J1 : ∫ t in (0:ℝ)..((m + 1) * σ), (phi (t / σ) : ℂ) * cexp (2 * I * k * t) =
      σ * phat θ := by
    rw [intervalIntegral.integral_congr (g := fun t => pint θ (t / σ)) fun t _ => ?_]
    · rw [intervalIntegral.integral_comp_div (pint θ) hσ0, zero_div,
        show (m + 1) * σ / σ = ((m + 1 : ℝ)) by field_simp,
        phat_ext le_rfl (by have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith), real_smul]
    · show (phi (t / σ) : ℂ) * cexp (2 * I * k * t) = pint θ (t / σ)
      rw [pint, hθ]; congr 2
      first | (push_cast; field_simp; ring) | (push_cast; field_simp)
  have J2 : ∫ t in (0:ℝ)..((m + 1) * σ), (phi (t / σ - m) : ℂ) * cexp (2 * I * k * t) =
      σ * (cexp (I * θ * m) * phat θ) := by
    rw [intervalIntegral.integral_congr (g := fun t => pint2 θ m (t / σ)) fun t _ => ?_]
    · rw [intervalIntegral.integral_comp_div (pint2 θ m) hσ0,
        zero_div, show (m + 1) * σ / σ = ((m + 1 : ℝ)) by field_simp,
        show ∫ x in (0:ℝ)..((m + 1 : ℝ)), pint2 θ m x =
          cexp (I * θ * m) * ∫ x in (0:ℝ)..((m + 1 : ℝ)), pint θ (x - m) from
          intervalIntegral.integral_const_mul _ _,
        intervalIntegral.integral_comp_sub_right (pint θ),
        phat_ext (by have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith) (by linarith), real_smul]
    · show (phi (t / σ - m) : ℂ) * cexp (2 * I * k * t) = cexp (I * θ * m) * pint θ (t / σ - m)
      rw [pint, mul_left_comm, ← Complex.exp_add, hθ]
      congr 2
      first | (push_cast; field_simp; ring) | (push_cast; field_simp)
  have hsplit : ∫ t in (0:ℝ)..((m + 1) * σ),
      ((phi (t / σ) * (1 / σ) - phi (t / σ - m) * (1 / σ) : ℝ) : ℂ) *
        (cexp (2 * I * k * t) / (2 * I * k)) =
      (σ⁻¹ / (2 * I * k)) * ((∫ t in (0:ℝ)..((m + 1) * σ), (phi (t / σ) : ℂ) * cexp (2 * I * k * t)) -
        ∫ t in (0:ℝ)..((m + 1) * σ), (phi (t / σ - m) : ℂ) * cexp (2 * I * k * t)) := by
    rw [← intervalIntegral.integral_sub
      (f := fun t : ℝ => (phi (t / σ) : ℂ) * cexp (2 * I * k * t))
      (g := fun t : ℝ => (phi (t / σ - m) : ℂ) * cexp (2 * I * k * t))
      (((continuous_ofReal.comp (continuous_phi.comp (continuous_id.div_const σ))).mul hce).intervalIntegrable _ _)
      (((continuous_ofReal.comp (continuous_phi.comp ((continuous_id.div_const σ).sub
        continuous_const))).mul hce).intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    show ((phi (t / σ) * (1 / σ) - phi (t / σ - m) * (1 / σ) : ℝ) : ℂ) *
        (cexp (2 * I * k * t) / (2 * I * k)) =
      (σ⁻¹ / (2 * I * k)) * ((phi (t / σ) : ℂ) * cexp (2 * I * k * t) -
        (phi (t / σ - m) : ℂ) * cexp (2 * I * k * t))
    first | (push_cast; field_simp; ring) | (push_cast; field_simp)
  rw [hsplit, J1, J2]
  push_cast
  first | (field_simp; ring) | field_simp

end PaperVerify.IM1

#print axioms PaperVerify.IM1.fourier_gstep
#print axioms PaperVerify.IM1.abs_iteratedDeriv_gstep_le
