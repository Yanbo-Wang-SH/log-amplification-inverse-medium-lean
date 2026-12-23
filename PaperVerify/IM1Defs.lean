import PaperVerify.TsExist9
import PaperVerify.BaoClassQ
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# IM1 v11：第 2 节的定义

类 `𝒬(n₀,s,M)`、内部条件、数据 `d_q`、重建映射 `𝓡_K`（关系形式）、最坏情形模 `W_p` 与 `L`、`D`、`H`。
只有定义，没有定理。

记号：v11 的 `s`、`K` 对应旧 Lean 的 `m + 1`、`a`（`k0`）。
-/

open Set MeasureTheory
open scoped ENNReal

namespace PaperVerify.IM1

/-- v11 的类 `𝒬(n₀,s,M)`：`q ∈ C^s(ℝ)`，支集在 `[0,1]`，`‖q - q₀‖_{C^s} ≤ M`，`1 + q ≥ n₀`。
与旧的 `Bao.InQ n0 Mq m q0 q` 在 `s = m + 1` 时是同一个条件。 -/
def InQ (n0 Mq : ℝ) (s : ℕ) (q0 q : ℝ → ℝ) : Prop :=
  ContDiff ℝ (s : ℕ) q ∧ (∀ x, x ∉ Icc (0:ℝ) 1 → q x = 0) ∧
    (∀ j ≤ s, ∀ x, |iteratedDeriv j (fun y => q y - q0 y) x| ≤ Mq) ∧ ∀ x, n0 ≤ 1 + q x

/-- 对类的参数的常设假定：`n₀ ∈ (0,1)`，`s ≥ 5`，`M > 0`，`q₀ ∈ C_0^s([0,1])`，`1 + q₀ ≥ n₀`。 -/
structure ClassData (n0 Mq : ℝ) (s : ℕ) (q0 : ℝ → ℝ) : Prop where
  n0_pos : 0 < n0
  n0_lt : n0 < 1
  s_ge : 5 ≤ s
  M_pos : 0 < Mq
  q0_smooth : ContDiff ℝ (s : ℕ) q0
  q0_supp : ∀ x, x ∉ Icc (0:ℝ) 1 → q0 x = 0
  q0_lb : ∀ x, n0 ≤ 1 + q0 x

/-- 严格容许：`‖q - q₀‖_{C^s} < M` 且 `min (1 + q) > n₀`。 -/
def StrictlyAdmissible (n0 Mq : ℝ) (s : ℕ) (q0 q : ℝ → ℝ) : Prop :=
  InQ n0 Mq s q0 q ∧ ∃ M' < Mq, ∃ n' > n0,
    (∀ j ≤ s, ∀ x, |iteratedDeriv j (fun y => q y - q0 y) x| ≤ M') ∧ ∀ x, n' ≤ 1 + q x

/-- 内部条件 (eq:interior)：存在 `q₁ ∈ 𝒬`、`c₀ > 0`，`‖q₁ - q₀‖_{C^s} ≤ M/2`，`1 + q₁ ≥ n₀ + c₀`。 -/
def Interior (n0 Mq : ℝ) (s : ℕ) (q0 : ℝ → ℝ) : Prop :=
  ∃ q1 : ℝ → ℝ, ∃ c0 > 0, InQ n0 Mq s q0 q1 ∧
    (∀ j ≤ s, ∀ x, |iteratedDeriv j (fun y => q1 y - q0 y) x| ≤ Mq / 2) ∧ ∀ x, n0 + c0 ≤ 1 + q1 x

/-- 数据 `d_q(k) = p₊(0,k)`。 -/
noncomputable def dq (q : ℝ → ℝ) (k : ℝ) : ℂ := Chen.pz q (k : ℂ) 0

/-- `q_K = 𝓡_K(d)`（关系形式）：`qK` 是某个以 `d` 为数据的截断系统解的介质分量（在 `[0,1]` 上）。 -/
def IsObs (K : ℝ) (d : ℝ → ℂ) (qK : ℝ → ℝ) : Prop :=
  ∃ T : Bao.TS K, (∀ k, T.d k = d k) ∧ ∀ x ∈ Icc (0:ℝ) 1, T.q x = qK x

/-- `W_p(K,δ)` 定义中取上确界的集合。 -/
def WpSet (n0 Mq : ℝ) (s : ℕ) (q0 : ℝ → ℝ) (K δ : ℝ) (p : ℝ≥0∞) : Set ℝ :=
  {r | ∃ q qt qK qtK : ℝ → ℝ, InQ n0 Mq s q0 q ∧ InQ n0 Mq s q0 qt ∧
      (∀ k ∈ Icc (0:ℝ) K, ‖dq q k - dq qt k‖ ≤ δ) ∧ IsObs K (dq q) qK ∧ IsObs K (dq qt) qtK ∧
      r = (eLpNorm (fun x => qK x - qtK x) p (volume.restrict (Ioc (0:ℝ) 1))).toReal}

/-- 最坏情形模 `W_p(K,δ)`，`2 ≤ p ≤ ∞`。 -/
noncomputable def Wp (n0 Mq : ℝ) (s : ℕ) (q0 : ℝ → ℝ) (K δ : ℝ) (p : ℝ≥0∞) : ℝ :=
  sSup (WpSet n0 Mq s q0 K δ p)

/-- `L = 1 + log⁺ (1/(δ K^s))`。 -/
noncomputable def Lamp (s : ℕ) (K δ : ℝ) : ℝ := 1 + max 0 (Real.log (1 / (δ * K ^ s)))

/-- `D = 1 + log min{K, L}`。 -/
noncomputable def Damp (s : ℕ) (K δ : ℝ) : ℝ := 1 + Real.log (min K (Lamp s K δ))

/-- `H = min{log K, log(1/δ)}`（`δ < 1`）。 -/
noncomputable def Hamp (K δ : ℝ) : ℝ := min (Real.log K) (Real.log (1 / δ))

end PaperVerify.IM1
