import PaperVerify.IM1Fej1

/-!
# lem:onesided(ii)：Fejér 权的正弦和

`G_N(θ) = Σ_{j=1}^N (1 − j/(N+1)) sin(jθ)/j`，`F_N = (2/π)G_N`（论文的 `F_N`，权 `ω_j`）。
Fejér 核 `Φ(u) = ((Σ_{j=0}^N cos ju)² + (Σ_{j=0}^N sin ju)²)/(N+1) ≥ 0`。
* `fej_sq`：`(Σcos)² + (Σsin)² = (N+1) + 2Σ_{d=1}^N (N+1−d) cos(du)`；
* `hasDerivAt_G`：`G' = (Φ − 1)/2`；
* `fej_decay`：`0 < u ≤ π` 时 `Φ(u) ≤ π²/((N+1)u²)`；
* `FN_bound`：`|θ| ≤ π` 时 `|F_N(θ)| ≤ 1`；
* `FN_asymp`：`0 < θ ≤ π` 时 `|F_N(θ) − 1 + θ/π| ≤ π/((N+1)θ)`（eq:FNasymp）；
* `FN_lin`：`|F_N(θ)| ≤ N|θ|`。
与论文的差别：论文用 Ψ 与 Fejér 核的卷积；这里用 `G + θ/2` 的导数为 `Φ/2 ≥ 0` 及单调性比较，
不需要 Fourier 系数的计算。
-/

open Real Set MeasureTheory intervalIntegral Complex Finset Filter Topology

namespace PaperVerify.IM1

noncomputable def fCs (N : ℕ) (u : ℝ) : ℝ := ∑ j ∈ range (N + 1), Real.cos (j * u)
noncomputable def fSn (N : ℕ) (u : ℝ) : ℝ := ∑ j ∈ range (N + 1), Real.sin (j * u)

/-- Fejér 核（乘以 `2π`） -/
noncomputable def fejK (N : ℕ) (u : ℝ) : ℝ := (fCs N u ^ 2 + fSn N u ^ 2) / (N + 1)

/-- `G_N(θ)` -/
noncomputable def fejG (N : ℕ) (θ : ℝ) : ℝ :=
  ∑ d ∈ range N, (1 - ((d:ℝ) + 1) / ((N:ℝ) + 1)) * (Real.sin (((d:ℝ) + 1) * θ) / ((d:ℝ) + 1))

/-- Fejér 权 `ω_j`（下标从 0 起，对应论文的 `j + 1`） -/
noncomputable def fejW (N : ℕ) (j : ℕ) : ℝ := 2 / π * max 0 (1 - ((j:ℝ) + 1) / ((N:ℝ) + 1))

lemma fejK_nonneg (N : ℕ) (u : ℝ) : 0 ≤ fejK N u := by unfold fejK; positivity

lemma fej_sq (N : ℕ) (u : ℝ) :
    fCs N u ^ 2 + fSn N u ^ 2 =
      ((N:ℝ) + 1) + 2 * ∑ d ∈ range N, ((N:ℝ) - d) * Real.cos (((d:ℝ) + 1) * u) := by
  induction N with
  | zero => simp [fCs, fSn]
  | succ n ih =>
    have hC : fCs (n + 1) u = fCs n u + Real.cos (((n:ℝ) + 1) * u) := by
      unfold fCs; rw [Finset.sum_range_succ, Nat.cast_succ]
    have hS : fSn (n + 1) u = fSn n u + Real.sin (((n:ℝ) + 1) * u) := by
      unfold fSn; rw [Finset.sum_range_succ, Nat.cast_succ]
    have hcross : fCs n u * Real.cos (((n:ℝ) + 1) * u) + fSn n u * Real.sin (((n:ℝ) + 1) * u) =
        ∑ d ∈ range (n + 1), Real.cos (((d:ℝ) + 1) * u) := by
      unfold fCs fSn
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      have e1 : ∀ j ∈ range (n + 1), Real.cos (j * u) * Real.cos (((n:ℝ) + 1) * u) +
          Real.sin (j * u) * Real.sin (((n:ℝ) + 1) * u) =
          Real.cos ((((n - j : ℕ) : ℝ) + 1) * u) := by
        intro j hj
        have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        rw [Nat.cast_sub hjn, show ((n:ℝ) - j + 1) * u = ((n:ℝ) + 1) * u - j * u by ring,
          Real.cos_sub]
        ring
      rw [Finset.sum_congr rfl e1]
      exact Finset.sum_range_reflect (fun d => Real.cos (((d:ℝ) + 1) * u)) (n + 1)
    have hsq : Real.cos (((n:ℝ) + 1) * u) ^ 2 + Real.sin (((n:ℝ) + 1) * u) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    rw [hC, hS]
    have e2 : ∑ d ∈ range (n + 1), (((n + 1 : ℕ) : ℝ) - d) * Real.cos (((d:ℝ) + 1) * u) =
        ∑ d ∈ range n, ((n:ℝ) - d) * Real.cos (((d:ℝ) + 1) * u) +
          ∑ d ∈ range (n + 1), Real.cos (((d:ℝ) + 1) * u) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ (fun d => Real.cos (((d:ℝ) + 1) * u)),
        ← add_assoc, ← Finset.sum_add_distrib]
      push_cast
      congr 1
      · exact Finset.sum_congr rfl fun d _ => by ring
      · ring
    rw [e2]
    push_cast
    nlinarith [ih, hcross, hsq]

lemma fejG_zero (N : ℕ) : fejG N 0 = 0 := by simp [fejG]

lemma fejG_pi (N : ℕ) : fejG N π = 0 := by
  unfold fejG
  refine Finset.sum_eq_zero fun d _ => ?_
  have : Real.sin (((d:ℝ) + 1) * π) = 0 := by
    have := Real.sin_nat_mul_pi (d + 1); push_cast at this; exact this
  rw [this]; simp

lemma fejG_neg (N : ℕ) (θ : ℝ) : fejG N (-θ) = -fejG N θ := by
  unfold fejG
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [mul_neg, Real.sin_neg]; ring

lemma hasDerivAt_G (N : ℕ) (θ : ℝ) : HasDerivAt (fejG N) ((fejK N θ - 1) / 2) θ := by
  have hd : ∀ d ∈ range N, HasDerivAt
      (fun θ => (1 - ((d:ℝ) + 1) / ((N:ℝ) + 1)) * (Real.sin (((d:ℝ) + 1) * θ) / ((d:ℝ) + 1)))
      ((1 - ((d:ℝ) + 1) / ((N:ℝ) + 1)) * Real.cos (((d:ℝ) + 1) * θ)) θ := by
    intro d _
    have h := (((hasDerivAt_id' θ).const_mul ((d:ℝ) + 1)).sin.div_const ((d:ℝ) + 1)).const_mul
      (1 - ((d:ℝ) + 1) / ((N:ℝ) + 1))
    convert h using 1
    have : ((d:ℝ) + 1) ≠ 0 := by positivity
    field_simp
  have h : HasDerivAt (fejG N) (∑ d ∈ range N, (1 - ((d:ℝ) + 1) / ((N:ℝ) + 1)) *
      Real.cos (((d:ℝ) + 1) * θ)) θ := by
    have h0 := HasDerivAt.sum hd
    convert h0 using 1
    funext y; unfold fejG; rw [Finset.sum_apply]
  convert h using 1
  have hN : ((N:ℝ) + 1) ≠ 0 := by positivity
  rw [show ∑ d ∈ range N, (1 - ((d:ℝ) + 1) / ((N:ℝ) + 1)) * Real.cos (((d:ℝ) + 1) * θ) =
      (∑ d ∈ range N, ((N:ℝ) - d) * Real.cos (((d:ℝ) + 1) * θ)) / ((N:ℝ) + 1) by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun d _ => by first | (field_simp; ring) | field_simp]
  unfold fejK
  rw [fej_sq]
  set Sc := ∑ d ∈ range N, ((N:ℝ) - d) * Real.cos (((d:ℝ) + 1) * θ)
  first | (field_simp; ring) | field_simp

/-- `0 < u ≤ π` 时 `Φ(u) ≤ π²/((N+1)u²)` -/
lemma fej_decay (N : ℕ) {u : ℝ} (hu : 0 < u) (hu' : u ≤ π) :
    fejK N u ≤ π ^ 2 / (((N:ℝ) + 1) * u ^ 2) := by
  set z : ℂ := cexp (I * u) with hz
  have hre : ∀ j : ℕ, (z ^ j).re = Real.cos (j * u) := fun j => by
    rw [hz, ← Complex.exp_natCast_mul, show (j:ℂ) * (I * u) = ((j * u : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  have him : ∀ j : ℕ, (z ^ j).im = Real.sin (j * u) := fun j => by
    rw [hz, ← Complex.exp_natCast_mul, show (j:ℂ) * (I * u) = ((j * u : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im]
  have hsum : fCs N u ^ 2 + fSn N u ^ 2 = ‖∑ j ∈ range (N + 1), z ^ j‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
    unfold fCs fSn
    simp only [hre, him]; ring
  have hs : 0 < Real.sin (u / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hjor : u / π ≤ Real.sin (u / 2) := by
    have := Real.mul_le_sin (x := u / 2) (by linarith) (by linarith)
    have e : 2 / π * (u / 2) = u / π := by field_simp
    linarith
  have hz1 : ‖z - 1‖ = 2 * Real.sin (u / 2) := by
    rw [hz, norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hz1' : z ≠ 1 := by
    intro h; rw [h, sub_self, norm_zero] at hz1; linarith
  have hgeo : ‖∑ j ∈ range (N + 1), z ^ j‖ ≤ 1 / Real.sin (u / 2) := by
    rw [geom_sum_eq hz1' (N + 1), norm_div, hz1]
    have hzn : ‖z ^ (N + 1) - 1‖ ≤ 2 := by
      have : ‖z‖ = 1 := by rw [hz]; exact Complex.norm_exp_I_mul_ofReal u
      calc ‖z ^ (N + 1) - 1‖ ≤ ‖z ^ (N + 1)‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, this, one_pow, norm_one]; norm_num
    rw [div_le_div_iff₀ (by positivity) hs]
    nlinarith
  unfold fejK
  rw [hsum]
  have hN : (0:ℝ) < (N:ℝ) + 1 := by positivity
  have h2 : ‖∑ j ∈ range (N + 1), z ^ j‖ ^ 2 ≤ π ^ 2 / u ^ 2 := by
    have h3 : 1 / Real.sin (u / 2) ≤ π / u := by
      rw [div_le_div_iff₀ hs hu]
      have h5 := mul_le_mul_of_nonneg_left hjor Real.pi_pos.le
      have h6 : π * (u / π) = u := by field_simp
      linarith
    have h4 : ‖∑ j ∈ range (N + 1), z ^ j‖ ≤ π / u := hgeo.trans h3
    have := pow_le_pow_left₀ (norm_nonneg _) h4 2
    rwa [div_pow] at this
  rw [div_le_div_iff₀ hN (by positivity)]
  have := mul_le_mul_of_nonneg_right h2 (sq_nonneg u)
  rw [div_mul_cancel₀ _ (by positivity)] at this
  nlinarith

/-- `G + θ/2` 在 `[0, π]` 上单调不减 -/
lemma G_mono (N : ℕ) : MonotoneOn (fun θ => fejG N θ + θ / 2) (Icc 0 π) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 π)
    (f' := fun θ => fejK N θ / 2) ?_ ?_ ?_
  · exact (continuous_iff_continuousAt.2 fun θ =>
      ((hasDerivAt_G N θ).add ((hasDerivAt_id θ).div_const 2)).continuousAt).continuousOn
  · intro θ _
    have h := (hasDerivAt_G N θ).add ((hasDerivAt_id θ).div_const 2)
    refine (h.congr_deriv ?_).hasDerivWithinAt
    ring
  · intro θ _; exact div_nonneg (fejK_nonneg N θ) zero_le_two

lemma FN_bound_pos (N : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) : |2 / π * fejG N θ| ≤ 1 := by
  have hm := G_mono N
  have h1 := hm ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0, hπ⟩ h0
  have h2 := hm ⟨h0, hπ⟩ ⟨Real.pi_pos.le, le_rfl⟩ hπ
  simp only [fejG_zero, fejG_pi, zero_add, zero_div] at h1 h2
  have hpi := Real.pi_pos
  rw [abs_le]
  constructor
  · rw [show 2 / π * fejG N θ = 2 * fejG N θ / π by ring, le_div_iff₀ hpi]; linarith
  · rw [show 2 / π * fejG N θ = 2 * fejG N θ / π by ring, div_le_iff₀ hpi]; linarith

/-- `|F_N(θ)| ≤ 1`（`|θ| ≤ π`） -/
lemma FN_bound (N : ℕ) {θ : ℝ} (hθ : |θ| ≤ π) : |2 / π * fejG N θ| ≤ 1 := by
  rcases le_total 0 θ with h | h
  · exact FN_bound_pos N h (by rwa [abs_of_nonneg h] at hθ)
  · have := FN_bound_pos N (neg_nonneg.2 h) (by rwa [abs_of_nonpos h] at hθ)
    rwa [fejG_neg, mul_neg, abs_neg] at this

/-- eq:FNasymp -/
lemma FN_asymp (N : ℕ) {θ : ℝ} (h0 : 0 < θ) (hπ : θ ≤ π) :
    |2 / π * fejG N θ - (1 - θ / π)| ≤ π / (((N:ℝ) + 1) * θ) := by
  have hpi := Real.pi_pos
  have hN : (0:ℝ) < (N:ℝ) + 1 := by positivity
  set c := π ^ 2 / (2 * ((N:ℝ) + 1)) with hc
  -- `H(u) = G(u) + u/2 + c/u` 在 `[θ, π]` 上单调不增
  have hanti : AntitoneOn (fun u => fejG N u + u / 2 + c / u) (Icc θ π) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc θ π)
      (f' := fun u => fejK N u / 2 - c / u ^ 2) ?_ ?_ ?_
    · refine ContinuousOn.add ?_ (continuousOn_const.div continuousOn_id fun u hu =>
        ne_of_gt (show (0:ℝ) < u by linarith [hu.1]))
      exact (continuous_iff_continuousAt.2 fun u =>
        ((hasDerivAt_G N u).add ((hasDerivAt_id u).div_const 2)).continuousAt).continuousOn
    · intro u hu
      rw [interior_Icc] at hu
      have hu0 : u ≠ 0 := by linarith [hu.1]
      have h := ((hasDerivAt_G N u).add ((hasDerivAt_id u).div_const 2)).add
        ((hasDerivAt_inv hu0).const_mul c)
      refine (h.congr_deriv ?_).hasDerivWithinAt.congr (fun v _ => ?_) ?_
      · first | (field_simp; ring) | field_simp
      · simp only [Pi.add_apply, id_eq, div_eq_mul_inv]
      · simp only [Pi.add_apply, id_eq, div_eq_mul_inv]
    · intro u hu
      rw [interior_Icc] at hu
      have hu0 : 0 < u := by linarith [hu.1]
      have hd := fej_decay N hu0 hu.2.le
      have : fejK N u / 2 ≤ c / u ^ 2 := by
        rw [hc, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        rw [le_div_iff₀ (by positivity)] at hd
        nlinarith
      linarith
  have hmono := G_mono N
  have h1 := hanti ⟨le_rfl, hπ⟩ ⟨hπ, le_rfl⟩ hπ
  have h2 := hmono ⟨h0.le, hπ⟩ ⟨hpi.le, le_rfl⟩ hπ
  simp only [fejG_pi, zero_add] at h1 h2
  -- `0 ≤ π/2 − θ/2 − G(θ) ≤ c/θ − c/π`
  have hc0 : 0 ≤ c := by positivity
  have hcπ : 0 ≤ c / π := by positivity
  rw [abs_le]
  constructor
  · have : 2 / π * fejG N θ - (1 - θ / π) = (2 * fejG N θ + θ - π) / π := by
      first | (field_simp; ring) | field_simp
    rw [this, le_div_iff₀ hpi]
    have hcθ : c / θ * 2 = π / (((N:ℝ) + 1) * θ) * π := by
      rw [hc]; first | (field_simp; ring) | field_simp
    linarith
  · have : 2 / π * fejG N θ - (1 - θ / π) = (2 * fejG N θ + θ - π) / π := by
      first | (field_simp; ring) | field_simp
    rw [this, div_le_iff₀ hpi]
    have : 0 ≤ π / (((N:ℝ) + 1) * θ) * π := by positivity
    linarith

/-- `|F_N(θ)| ≤ N|θ|` -/
lemma FN_lin (N : ℕ) (θ : ℝ) : |2 / π * fejG N θ| ≤ N * |θ| := by
  unfold fejG
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb : ∀ d ∈ range N, |2 / π * ((1 - ((d:ℝ) + 1) / ((N:ℝ) + 1)) *
      (Real.sin (((d:ℝ) + 1) * θ) / ((d:ℝ) + 1)))| ≤ |θ| := by
    intro d hd
    have hdN : (d:ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hd
    have hc1 : |2 / π * (1 - ((d:ℝ) + 1) / ((N:ℝ) + 1))| ≤ 1 := by
      have h1 : 0 ≤ 1 - ((d:ℝ) + 1) / ((N:ℝ) + 1) := by
        rw [sub_nonneg, div_le_one (by positivity)]; linarith
      have h2 : 1 - ((d:ℝ) + 1) / ((N:ℝ) + 1) ≤ 1 := by
        have : 0 ≤ ((d:ℝ) + 1) / ((N:ℝ) + 1) := by positivity
        linarith
      have h3 : 2 / π ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
      rw [abs_of_nonneg (by positivity)]
      calc 2 / π * (1 - ((d:ℝ) + 1) / ((N:ℝ) + 1)) ≤ 1 * 1 :=
            mul_le_mul h3 h2 h1 zero_le_one
        _ = 1 := by ring
    have hs : |Real.sin (((d:ℝ) + 1) * θ) / ((d:ℝ) + 1)| ≤ |θ| := by
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < (d:ℝ) + 1), div_le_iff₀ (by positivity)]
      refine (Real.abs_sin_le_abs).trans ?_
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (d:ℝ) + 1)]; linarith
    rw [← mul_assoc, abs_mul]
    calc |2 / π * (1 - ((d:ℝ) + 1) / ((N:ℝ) + 1))| *
          |Real.sin (((d:ℝ) + 1) * θ) / ((d:ℝ) + 1)| ≤ 1 * |θ| :=
          mul_le_mul hc1 hs (abs_nonneg _) zero_le_one
      _ = |θ| := one_mul _
  refine (Finset.sum_le_sum hb).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- `F_w = F_N`（`w = ω`） -/
lemma FNw_fej (N : ℕ) (θ : ℝ) : FNw (fejW N) N θ = 2 / π * fejG N θ := by
  unfold FNw fejG fejW
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdN : (d:ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hd
  have h1 : 0 ≤ 1 - ((d:ℝ) + 1) / ((N:ℝ) + 1) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  rw [max_eq_right h1]; ring

lemma fejW_le (N : ℕ) (j : ℕ) : |fejW N j| ≤ 1 := by
  unfold fejW
  have h0 : 0 ≤ max 0 (1 - ((j:ℝ) + 1) / ((N:ℝ) + 1)) := le_max_left _ _
  have h1 : max 0 (1 - ((j:ℝ) + 1) / ((N:ℝ) + 1)) ≤ 1 := by
    refine max_le zero_le_one ?_
    have : 0 ≤ ((j:ℝ) + 1) / ((N:ℝ) + 1) := by positivity
    linarith
  have h3 : 2 / π ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
  rw [abs_of_nonneg (by positivity)]
  calc 2 / π * max 0 (1 - ((j:ℝ) + 1) / ((N:ℝ) + 1)) ≤ 1 * 1 :=
        mul_le_mul h3 h1 h0 zero_le_one
    _ = 1 := by ring

end PaperVerify.IM1

#print axioms PaperVerify.IM1.fej_sq
#print axioms PaperVerify.IM1.FN_bound
#print axioms PaperVerify.IM1.FN_asymp
#print axioms PaperVerify.IM1.FN_lin
