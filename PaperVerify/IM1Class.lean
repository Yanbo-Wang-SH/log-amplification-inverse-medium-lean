import PaperVerify.IM1Defs

/-!
# IM1 v11：类 `𝒬(n₀,s,M)` 与旧开发库的类 `Med.InZ` 之间的桥接

`q ∈ 𝒬(n₀,s,M)`（`s = m + 1`）给出旧开发库的介质 `Med`，它属于 `Med.InZ n₀ (M + K₀)`，
各阶导数以 `M + K₀` 为界，其中 `K₀ = ‖q₀‖_{C^s}`。于是 `TsExist9` 的无条件定理对 v11 的类成立：
`prop_obs`（prop:obs 的存在性与 `q_K` 的误差）、`cor_bias`（cor:bias）。
-/

open Set
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen

namespace PaperVerify.IM1

variable {n0 Mq K0 : ℝ} {s : ℕ} {q0 q : ℝ → ℝ}

/-- `q ∈ 𝒬` 的各阶导数以 `M + ‖q₀‖_{C^s}` 为界 -/
theorem InQ.deriv_bound (h : InQ n0 Mq s q0 q) (hq0 : ContDiff ℝ (s : ℕ) q0)
    (hK0 : ∀ j ≤ s, ∀ x, |iteratedDeriv j q0 x| ≤ K0) :
    ∀ j ≤ s, ∀ x, |iteratedDeriv j q x| ≤ Mq + K0 := by
  intro j hj x
  have key := iteratedDeriv_add (x := x) (((h.1.sub hq0).contDiffAt).of_le (by exact_mod_cast hj))
    (hq0.contDiffAt.of_le (by exact_mod_cast hj))
  have e : ((fun y => q y - q0 y) + q0) = q := by funext y; simp
  rw [e] at key
  rw [key]
  exact (abs_add_le _ _).trans (add_le_add (h.2.2.1 j hj x) (hK0 j hj x))

/-- 由 `q ∈ 𝒬`（`s ≥ 3`）得到旧开发库的介质 `Med` -/
noncomputable def toMed (h : InQ n0 Mq s q0 q) (hn0 : 0 < n0) (hs : 3 ≤ s) : Med where
  q := q
  q1 := deriv q
  q2 := iteratedDeriv 2 q
  q3 := iteratedDeriv 3 q
  μ0 := n0
  hμ0 := hn0
  hd := fun x => ((h.1.differentiable (by exact_mod_cast (by omega : s ≠ 0))) x).hasDerivAt
  hc1 := h.1.continuous_deriv (by exact_mod_cast (by omega : 1 ≤ s))
  h0 := fun t ht => by
    by_cases hc : t ∈ Icc (0:ℝ) 1
    · have hcl : IsClosed {y : ℝ | q y = 0} := isClosed_eq h.1.continuous continuous_const
      have hend : t = 0 ∨ t = 1 := by
        rcases hc with ⟨a', b'⟩
        rcases eq_or_lt_of_le a' with e0 | e0
        · exact Or.inl e0.symm
        · rcases eq_or_lt_of_le b' with e1 | e1
          · exact Or.inr e1
          · exact absurd ⟨e0, e1⟩ ht
      rcases hend with rfl | rfl
      · have h0m : (0:ℝ) ∈ closure (Iio (0:ℝ)) := by rw [closure_Iio]; exact Set.mem_Iic.2 le_rfl
        exact closure_minimal (s := Iio (0:ℝ)) (t := {y : ℝ | q y = 0})
          (fun y hy => h.2.1 y (fun hh => by linarith [hh.1, Set.mem_Iio.1 hy])) hcl h0m
      · have h1m : (1:ℝ) ∈ closure (Ioi (1:ℝ)) := by rw [closure_Ioi]; exact Set.mem_Ici.2 le_rfl
        exact closure_minimal (s := Ioi (1:ℝ)) (t := {y : ℝ | q y = 0})
          (fun y hy => h.2.1 y (fun hh => by linarith [hh.2, Set.mem_Ioi.1 hy])) hcl h1m
    · exact h.2.1 t hc
  hμ := h.2.2.2
  hd2 := fun x _ => by
    have hd : Differentiable ℝ (iteratedDeriv 1 q) :=
      h.1.differentiable_iteratedDeriv 1 (by exact_mod_cast (by omega : 1 < s))
    have key := (hd x).hasDerivAt
    have e : deriv (iteratedDeriv 1 q) = iteratedDeriv 2 q := (iteratedDeriv_succ (n := 1) (f := q)).symm
    rw [e, iteratedDeriv_one] at key
    exact key
  hd3 := fun x _ => by
    have hd : Differentiable ℝ (iteratedDeriv 2 q) :=
      h.1.differentiable_iteratedDeriv 2 (by exact_mod_cast (by omega : 2 < s))
    have key := (hd x).hasDerivAt
    have e : deriv (iteratedDeriv 2 q) = iteratedDeriv 3 q := (iteratedDeriv_succ (n := 2) (f := q)).symm
    rw [e] at key
    exact key
  hc2 := (h.1.continuous_iteratedDeriv 2 (by exact_mod_cast (by omega : 2 ≤ s))).continuousOn
  hc3 := (h.1.continuous_iteratedDeriv 3 (by exact_mod_cast hs)).continuousOn
  hm2 := (h.1.continuous_iteratedDeriv 2 (by exact_mod_cast (by omega : 2 ≤ s))).measurable

@[simp] lemma toMed_q (h : InQ n0 Mq s q0 q) (hn0 : 0 < n0) (hs : 3 ≤ s) : (toMed h hn0 hs).q = q := rfl

/-- `𝒬(n₀,s,M) ⊂ Med.InZ n₀ (M + K₀)` -/
theorem toMed_InZ (h : InQ n0 Mq s q0 q) (hn0 : 0 < n0) (hs : 3 ≤ s) (hq0 : ContDiff ℝ (s : ℕ) q0)
    (hK0 : ∀ j ≤ s, ∀ x, |iteratedDeriv j q0 x| ≤ K0) : (toMed h hn0 hs).InZ n0 (Mq + K0) := by
  have hb := h.deriv_bound hq0 hK0
  have b0 : ∀ x, |q x| ≤ Mq + K0 := fun x => by
    have := hb 0 (Nat.zero_le _) x
    rwa [iteratedDeriv_zero] at this
  refine ⟨hn0, (abs_nonneg _).trans (b0 0), h.2.2.2, fun x _ => b0 x, fun x _ => ?_,
    fun x _ => hb 2 (by omega) x, fun x _ => hb 3 hs x⟩
  have := hb 1 (by omega) x
  rwa [iteratedDeriv_one] at this

variable {m : ℕ} {a : ℝ}

/-- **prop:obs（v11 的类，存在性与介质的误差）**：`q ∈ 𝒬(n₀,m+1,M)`，`m ≥ 4`，`K = a` 充分大时，
以 `d_q` 为数据的截断系统有解，且 `|q_K - q| ≤ c a^{1-m} = c K^{2-s}`。 -/
theorem prop_obs (h : InQ n0 Mq (m + 1) q0 q) (hn0 : 0 < n0) (hm : 4 ≤ m)
    (hq0 : ContDiff ℝ ((m + 1 : ℕ)) q0) (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0)
    (ha : max (Obs.a0 n0 (Mq + K0) (Mq + K0) m) (Ex.a6 n0 (Mq + K0) (Mq + K0) m) ≤ a) :
    ∃ T : TS a, (∀ k, T.d k = dq q k) ∧ ∀ x ∈ Icc (0:ℝ) 1,
      |T.q x - q x| ≤ Obs.cH n0 (Mq + K0) (Mq + K0) m / a ^ (m - 1) := by
  obtain ⟨T, hT, hb⟩ := Ex.prop24_exists (toMed_InZ h hn0 (by omega) hq0 hK0)
    (by exact_mod_cast h.1) (h.deriv_bound hq0 hK0) hm ha
  exact ⟨T, fun k => hT k, fun x hx => (hb x hx).1⟩

/-- **cor:bias（v11 的类）** -/
theorem cor_bias {qt : ℝ → ℝ} (h : InQ n0 Mq (m + 1) q0 q) (ht : InQ n0 Mq (m + 1) q0 qt)
    (hn0 : 0 < n0) (hm : 4 ≤ m)
    (hq0 : ContDiff ℝ ((m + 1 : ℕ)) q0) (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0)
    (ha : max (Obs.a1 n0 (Mq + K0) (Mq + K0) m) (Ex.a6 n0 (Mq + K0) (Mq + K0) m) ≤ a) :
    ∀ x ∈ Icc (0:ℝ) 1, |q x - qt x| ≤
      Lam (Obs.bC n0 (Mq + K0)) (Obs.c1C n0 (Mq + K0) (Mq + K0) m) (Obs.c2C n0 (Mq + K0) (Mq + K0) m)
          (Obs.c5C n0 (Mq + K0) (Mq + K0) m) (1 + (Mq + K0) + Obs.cH n0 (Mq + K0) (Mq + K0) m) *
        Nk (fun k : ℝ => dq q k - dq qt k) a +
      2 * Obs.cH n0 (Mq + K0) (Mq + K0) m * a ^ ((1:ℝ) - m) := by
  intro x hx
  have hs : 3 ≤ m + 1 := by omega
  have key := Ex.stab_uncond (M := toMed h hn0 hs) (Mt := toMed ht hn0 hs)
    (toMed_InZ h hn0 hs hq0 hK0) (toMed_InZ ht hn0 hs hq0 hK0)
    (by exact_mod_cast h.1) (h.deriv_bound hq0 hK0) (by exact_mod_cast ht.1) (ht.deriv_bound hq0 hK0)
    hm ha x hx
  simp only [toMed_q] at key
  unfold dq
  exact key

end PaperVerify.IM1

#print axioms PaperVerify.IM1.toMed_InZ
#print axioms PaperVerify.IM1.prop_obs
#print axioms PaperVerify.IM1.cor_bias
