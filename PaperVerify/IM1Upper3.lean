import PaperVerify.IM1Upper2

/-!
# thm:small 的上界（合并形式）

对任一容许对及其截断解：`‖q_K − q̃_K‖_{L^p} ≤ C δ (D + min(p, H))`（`2 ≤ p < ∞`），
`‖q_K − q̃_K‖_∞ ≤ C δ (D + H)`。常数与 `K, δ, p` 无关；不需要内部条件。
-/

open Complex Real MeasureTheory Set Filter Topology intervalIntegral
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen PaperVerify.Chen.Obs

namespace PaperVerify.IM1

/-- thm:small 上界的常数 -/
noncomputable def CsmQ (μ R : ℝ) (m : ℕ) : ℝ :=
  max (CupQ μ R m) (max (LamQ μ R m) (3 / 2 * Cu0 μ R m))

/-- **thm:small，上界** -/
theorem upper_small {n0 Mq K0 a δ : ℝ} {m : ℕ} {q0 q qt : ℝ → ℝ}
    (h : InQ n0 Mq (m + 1) q0 q) (ht : InQ n0 Mq (m + 1) q0 qt) (hn0 : 0 < n0) (hm : 4 ≤ m)
    (hq0 : ContDiff ℝ ((m + 1 : ℕ)) q0) (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0)
    (ha : kQ n0 (Mq + K0) (Mq + K0) m ≤ a) (ha2 : 2 ≤ a) (hδ0 : 0 < δ) (hδe : δ ≤ Real.exp (-2))
    (hδk : δ ≤ 1 / kQ n0 (Mq + K0) (Mq + K0) m ^ (m - 1))
    (T Tt : TS a) (hd : ∀ k, T.d k = dq q k) (hdt : ∀ k, Tt.d k = dq qt k)
    (hδ : ∀ k ∈ Icc (-a) a, ‖dq q k - dq qt k‖ ≤ δ) :
    (∀ p : ℝ, 2 ≤ p → (∫ x in (0:ℝ)..1, |T.q x - Tt.q x| ^ p) ^ (1 / p) ≤
        CsmQ n0 (Mq + K0) m * δ * (Damp (m + 1) a δ + min p (Hamp a δ))) ∧
    ∀ x ∈ Icc (0:ℝ) 1, |T.q x - Tt.q x| ≤ CsmQ n0 (Mq + K0) m * δ * (Damp (m + 1) a δ + Hamp a δ) := by
  have haA : Obs.a1 n0 (Mq + K0) (Mq + K0) m ≤ a :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ha
  have hD1 : 1 ≤ Damp (m + 1) a δ := Damp_ge_one (by linarith)
  have he2 : Real.exp (-2) < 1 := by
    have := Real.exp_lt_exp.2 (show (-2:ℝ) < 0 by norm_num); rwa [Real.exp_zero] at this
  have hδ1 : δ < 1 := lt_of_le_of_lt hδe he2
  have hH0 : 0 ≤ Hamp a δ :=
    le_min (Real.log_nonneg (by linarith)) (Real.log_nonneg (one_le_one_div hδ0 hδ1.le))
  have hsup := upper_sup_small h ht hn0 hm hq0 hK0 ha hδ0 hδe hδk T Tt hd hdt hδ
  have hC1 : CupQ n0 (Mq + K0) m ≤ CsmQ n0 (Mq + K0) m := le_max_left _ _
  have hC2 : max (LamQ n0 (Mq + K0) m) (3 / 2 * Cu0 n0 (Mq + K0) m) ≤ CsmQ n0 (Mq + K0) m :=
    le_max_right _ _
  have hCu1 : (1:ℝ) ≤ Cu0 n0 (Mq + K0) m := le_max_right _ _
  have hC0 : 0 ≤ CsmQ n0 (Mq + K0) m :=
    le_trans (by linarith) ((le_max_right (LamQ n0 (Mq + K0) m) _).trans hC2)
  have hsup' : ∀ x ∈ Icc (0:ℝ) 1, |T.q x - Tt.q x| ≤
      CsmQ n0 (Mq + K0) m * δ * (Damp (m + 1) a δ + Hamp a δ) := by
    intro x hx
    refine (hsup x hx).trans ?_
    have h1 := mul_le_mul_of_nonneg_right hC2 hδ0.le
    have h2 : 1 + Hamp a δ ≤ Damp (m + 1) a δ + Hamp a δ := by linarith
    calc max (LamQ n0 (Mq + K0) m) (3 / 2 * Cu0 n0 (Mq + K0) m) * δ * (1 + Hamp a δ) ≤
        CsmQ n0 (Mq + K0) m * δ * (1 + Hamp a δ) := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (mul_nonneg hC0 hδ0.le)
  refine ⟨fun p hp => ?_, hsup'⟩
  rcases le_total p (Hamp a δ) with hpH | hpH
  · rw [min_eq_left hpH]
    have hL := upper_Lp_small h ht hn0 hm hq0 hK0 haA ha2 hδ0 hp T Tt hd hdt hδ
    refine hL.trans ?_
    have := mul_le_mul_of_nonneg_right hC1 hδ0.le
    calc CupQ n0 (Mq + K0) m * δ * (p + Damp (m + 1) a δ) ≤
        CsmQ n0 (Mq + K0) m * δ * (p + Damp (m + 1) a δ) :=
          mul_le_mul_of_nonneg_right this (by linarith)
      _ = _ := by ring
  · rw [min_eq_right hpH]
    exact Lp_le_sup (T.cq.sub Tt.cq) (by positivity) (by linarith) hsup'

end PaperVerify.IM1

#print axioms PaperVerify.IM1.upper_small
