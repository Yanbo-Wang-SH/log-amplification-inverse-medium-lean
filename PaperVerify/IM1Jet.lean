import PaperVerify.IM1Sharp

/-!
# 入口处的零阶跃：`|q(t)| ≤ R t^s`

`q ∈ C^s`、`q = 0`（`x < 0`）时，`q` 在 `0` 处直到 `s` 阶的导数都为零，
于是 `|q(t)| ≤ ‖q^{(s)}‖_∞ t^s`（`t ≥ 0`）。用于 lem:intermediate(i)。
-/

open Set Filter Topology

namespace PaperVerify.IM1

/-- 在 `x < 0` 处为零的函数，其各阶导数在 `x < 0` 处为零 -/
lemma iteratedDeriv_eq_zero_of_neg {f : ℝ → ℝ} (h0 : ∀ x < 0, f x = 0) :
    ∀ n : ℕ, ∀ x < 0, iteratedDeriv n f x = 0
  | 0, x, hx => by simpa using h0 x hx
  | n + 1, x, hx => by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv n f =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact iteratedDeriv_eq_zero_of_neg h0 n y hy
    rw [hev.deriv_eq]
    simp

/-- 零阶跃：`n ≤ s` 阶导数在 `0` 处为零 -/
lemma jet_zero {f : ℝ → ℝ} {s : ℕ} (hf : ContDiff ℝ s f) (h0 : ∀ x < 0, f x = 0) {n : ℕ}
    (hn : n ≤ s) : iteratedDeriv n f 0 = 0 := by
  have hc : Continuous (iteratedDeriv n f) := hf.continuous_iteratedDeriv n (by exact_mod_cast hn)
  have hcl : IsClosed {y : ℝ | iteratedDeriv n f y = 0} := isClosed_eq hc continuous_const
  have h0m : (0:ℝ) ∈ closure (Iio (0:ℝ)) := by rw [closure_Iio]; exact Set.mem_Iic.2 le_rfl
  exact closure_minimal (s := Iio (0:ℝ)) (t := {y : ℝ | iteratedDeriv n f y = 0})
    (fun y hy => iteratedDeriv_eq_zero_of_neg h0 n y hy) hcl h0m

/-- **`|f(t)| ≤ R t^s`**：`f ∈ C^s`，`x < 0` 处为零，`|f^{(s)}| ≤ R` -/
theorem abs_le_pow_of_jet {f : ℝ → ℝ} {s : ℕ} {R : ℝ} (hf : ContDiff ℝ s f)
    (h0 : ∀ x < 0, f x = 0) (hR : ∀ x, |iteratedDeriv s f x| ≤ R) :
    ∀ t, 0 ≤ t → |f t| ≤ R * t ^ s := by
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR 0)
  have key : ∀ j, j ≤ s → ∀ t, 0 ≤ t → |iteratedDeriv (s - j) f t| ≤ R * t ^ j := by
    intro j
    induction j with
    | zero => intro _ t _; simpa using hR t
    | succ j ih =>
      intro hj t ht
      have ih' := ih (by omega)
      set g := iteratedDeriv (s - (j + 1)) f with hg
      have hgd : Differentiable ℝ g :=
        hf.differentiable_iteratedDeriv (s - (j + 1)) (by exact_mod_cast (by omega : s - (j + 1) < s))
      have hderiv : deriv g = iteratedDeriv (s - j) f := by
        rw [hg, ← iteratedDeriv_succ]
        congr 1
        omega
      have hg0 : g 0 = 0 := jet_zero hf h0 (by omega)
      have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (f' := deriv g) (a := 0) (b := t)
        (C := R * t ^ j) (fun x _ => (hgd x).hasDerivAt.hasDerivWithinAt) (fun x hx => by
          rw [hderiv, Real.norm_eq_abs]
          refine (ih' x hx.1).trans ?_
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2.le j) hR0) t ⟨ht, le_rfl⟩
      rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs] at hmv
      rw [pow_succ, ← mul_assoc]
      exact hmv
  intro t ht
  simpa using key s le_rfl t ht

end PaperVerify.IM1

#print axioms PaperVerify.IM1.abs_le_pow_of_jet
