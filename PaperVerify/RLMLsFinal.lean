import PaperVerify.RLMTailPhys

/-! # paper2, **Theorem thm:ls** (linearized stability), complete

For every admissible medium `q` (`Med`) there are `C_s, C` such that for every admissible
perturbation `h` (`Pert`; `C²` on `[0,1]`, `h = h' = 0` at `0, 1`) with `|h|, |h'|, |h''| ≤ S`
on `[0,1]` and every `k_n ≥ 1`:
`‖h‖_{L²(0,1)} ≤ C_s (∫_1^{k_n} |DF(q)h(k)|² k⁻² dk)^{1/2} + C k_n^{-3/2} S`.
(The `k⁻²`-weighted band integral is the part of `‖DF_n(q)h‖²_{Y_n}` over `[1,k_n]`.) -/

open MeasureTheory Set Filter Topology intervalIntegral Complex

namespace PaperVerify.RLM

namespace Med

variable (M : Med)

theorem thm_ls : ∃ Cs C : ℝ, 0 ≤ Cs ∧ 0 ≤ C ∧ ∀ (P : Pert) (S : ℝ),
    (∀ x ∈ Icc (0:ℝ) 1, |P.h x| ≤ S ∧ |P.h1 x| ≤ S ∧ |P.h2 x| ≤ S) → ∀ kn : ℝ, 1 ≤ kn →
    Real.sqrt (∫ x in (0:ℝ)..1, P.h x ^ 2) ≤
      Cs * Real.sqrt (∫ k in (1:ℝ)..kn, ‖DF M.q P.h k‖ ^ 2 / k ^ 2) + C * kn ^ (-(3:ℝ) / 2) * S := by
  obtain ⟨l0, K, hl0, hl1, hK, hls⟩ := M.thm_ls_of_tail
  obtain ⟨Kt, hKt0, hKt⟩ := M.DF_tail
  set c := K / (1 - l0)
  have hc : 0 ≤ c := div_nonneg hK (by linarith)
  refine ⟨Real.sqrt c, Real.sqrt c * Kt, Real.sqrt_nonneg _, by positivity, fun P S hS kn hkn => ?_⟩
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS 0 ⟨le_rfl, zero_le_one⟩).1
  have hkn0 : 0 < kn := by linarith
  have htail : ∀ k, kn ≤ k → ‖DF M.q P.h k‖ ≤ Kt * S / k := by
    intro k hk
    have hk0 : 0 < k := by linarith
    have := hKt P S hS k hk0.ne'
    rwa [abs_of_pos hk0] at this
  have h1 := hls P.h P.hc P.h0 kn (Kt * S) hkn htail
  set J := ∫ k in (1:ℝ)..kn, ‖DF M.q P.h k‖ ^ 2 / k ^ 2
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg hkn fun k _ => by positivity
  have hl : 0 < 1 - l0 := by linarith
  have h2 : ∫ x in (0:ℝ)..1, P.h x ^ 2 ≤ c * J + c * ((Kt * S) ^ 2 * kn ^ (-3 : ℝ)) := by
    rw [← mul_add, div_mul_eq_mul_div, le_div_iff₀ hl]; linarith
  have hk3 : Real.sqrt (kn ^ (-3 : ℝ)) = kn ^ (-(3:ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hkn0.le]; norm_num
  calc Real.sqrt (∫ x in (0:ℝ)..1, P.h x ^ 2)
      ≤ Real.sqrt (c * J + c * ((Kt * S) ^ 2 * kn ^ (-3 : ℝ))) := Real.sqrt_le_sqrt h2
    _ ≤ Real.sqrt (c * J) + Real.sqrt (c * ((Kt * S) ^ 2 * kn ^ (-3 : ℝ))) := by
        have ha : 0 ≤ c * J := by positivity
        have hb : 0 ≤ c * ((Kt * S) ^ 2 * kn ^ (-3 : ℝ)) := by positivity
        rw [Real.sqrt_le_left (by positivity)]
        have := Real.sq_sqrt ha; have := Real.sq_sqrt hb
        nlinarith [Real.sqrt_nonneg (c * J), Real.sqrt_nonneg (c * ((Kt * S) ^ 2 * kn ^ (-3 : ℝ))),
          mul_nonneg (Real.sqrt_nonneg (c * J)) (Real.sqrt_nonneg (c * ((Kt * S) ^ 2 * kn ^ (-3 : ℝ))))]
    _ = Real.sqrt c * Real.sqrt J + Real.sqrt c * Kt * kn ^ (-(3:ℝ) / 2) * S := by
        rw [Real.sqrt_mul hc, Real.sqrt_mul hc, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
          hk3]
        ring

end Med

end PaperVerify.RLM
