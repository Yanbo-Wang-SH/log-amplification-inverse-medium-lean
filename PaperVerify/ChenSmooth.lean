import PaperVerify.ChenAnal
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Uniform `Cʳ` bounds: `Bd r K f` (all derivatives of order `≤ r` bounded by `K`)

Closure under `+`, `·` (Leibniz), `deriv`, and the ODE trick `f' = F(f)` used for
`ρ = (1+q)^{-1/2}` (`ρ' = -q'ρ³/2`).
-/

open Complex Set Filter Topology

namespace PaperVerify.Chen

/-- all derivatives of order `≤ r` bounded by `K` -/
def Bd (r : ℕ) (K : ℝ) (f : ℝ → ℂ) : Prop :=
  ContDiff ℝ r f ∧ ∀ i ≤ r, ∀ x, ‖iteratedDeriv i f x‖ ≤ K

namespace Bd

variable {r : ℕ} {K L : ℝ} {f g : ℝ → ℂ}

lemma nonneg (h : Bd r K f) : 0 ≤ K := (norm_nonneg _).trans (h.2 0 (Nat.zero_le _) 0)

lemma le (h : Bd r K f) (x : ℝ) : ‖f x‖ ≤ K := by simpa using h.2 0 (Nat.zero_le _) x

lemma mono (h : Bd r K f) {r' : ℕ} {K' : ℝ} (hr : r' ≤ r) (hK : K ≤ K') : Bd r' K' f :=
  ⟨h.1.of_le (by exact_mod_cast hr), fun i hi x => (h.2 i (hi.trans hr) x).trans hK⟩

lemma const (c : ℂ) (r : ℕ) : Bd r ‖c‖ (fun _ => c) := by
  refine ⟨contDiff_const, fun i _ x => ?_⟩
  rw [iteratedDeriv_const]; split_ifs <;> simp

lemma add (hf : Bd r K f) (hg : Bd r L g) : Bd r (K + L) (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1, fun i hi x => ?_⟩
  have e := iteratedDeriv_add (x := x) (hf.1.contDiffAt.of_le (by exact_mod_cast hi))
    (hg.1.contDiffAt.of_le (by exact_mod_cast hi))
  rw [show (fun x => f x + g x) = f + g from rfl, e]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 i hi x) (hg.2 i hi x))

lemma neg (hf : Bd r K f) : Bd r K (fun x => -f x) :=
  ⟨hf.1.neg, fun i hi x => by rw [iteratedDeriv_fun_neg, norm_neg]; exact hf.2 i hi x⟩

lemma sub (hf : Bd r K f) (hg : Bd r L g) : Bd r (K + L) (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Leibniz -/
lemma mul (hf : Bd r K f) (hg : Bd r L g) : Bd r (2 ^ r * K * L) (fun x => f x * g x) := by
  refine ⟨hf.1.mul hg.1, fun i hi x => ?_⟩
  have h := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) hf.1 hg.1 x (n := i) (by exact_mod_cast hi)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  refine h.trans ?_
  have hK := hf.nonneg
  have hL := hg.nonneg
  calc ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j f x‖ *
        ‖iteratedFDeriv ℝ (i - j) g x‖
      ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * K * L := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        gcongr
        · exact hf.2 j (hj'.trans hi) x
        · exact hg.2 (i - j) ((Nat.sub_le _ _).trans hi) x
    _ = 2 ^ i * K * L := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 2
        exact_mod_cast Nat.sum_range_choose i
    _ ≤ 2 ^ r * K * L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hi) hK) hL

lemma deriv (h : Bd (r + 1) K f) : Bd r K (deriv f) := by
  refine ⟨(contDiff_succ_iff_deriv.1 h.1).2.2, fun i hi x => ?_⟩
  rw [← iteratedDeriv_succ']
  exact h.2 (i + 1) (by omega) x

lemma of_deriv (hc : ContDiff ℝ (r + 1) f) {K0 K1 : ℝ} (h0 : ∀ x, ‖f x‖ ≤ K0) (h1 : Bd r K1 (_root_.deriv f)) :
    Bd (r + 1) (max K0 K1) f := by
  refine ⟨hc, fun i hi x => ?_⟩
  rcases i with _ | i
  · simpa using (h0 x).trans (le_max_left _ _)
  · rw [iteratedDeriv_succ']; exact (h1.2 i (by omega) x).trans (le_max_right _ _)

lemma const_mul (hf : Bd r K f) (c : ℂ) : Bd r (‖c‖ * K) (fun x => c * f x) := by
  refine ⟨contDiff_const.mul hf.1, fun i hi x => ?_⟩
  rw [iteratedDeriv_const_mul c (hf.1.contDiffAt.of_le (by exact_mod_cast hi)), norm_mul]
  exact mul_le_mul_of_nonneg_left (hf.2 i hi x) (norm_nonneg _)

lemma pow3 (hf : Bd r K f) : Bd r (2 ^ r * K * (2 ^ r * K * K)) (fun x => f x ^ 3) := by
  have := hf.mul (hf.mul hf)
  simpa [pow_succ, pow_zero, mul_assoc] using this

end Bd

/-- real functions: `Bd` for `x ↦ (g x : ℂ)` -/
lemma Bd.ofReal {r : ℕ} {K : ℝ} {g : ℝ → ℝ} (hg : ContDiff ℝ r g)
    (hb : ∀ i ≤ r, ∀ x, |iteratedDeriv i g x| ≤ K) : Bd r K (fun x => (g x : ℂ)) := by
  refine ⟨ofRealCLM.contDiff.comp hg, fun i hi x => ?_⟩
  have h := ofRealCLM.norm_iteratedFDeriv_comp_left (f := g) (x := x) (n := i) hg.contDiffAt
    (by exact_mod_cast hi)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  have hL : ‖(ofRealCLM : ℝ →L[ℝ] ℂ)‖ = 1 := Complex.ofRealCLM_norm
  rw [hL, one_mul] at h
  exact h.trans (by rw [Real.norm_eq_abs]; exact hb i hi x)

section rho

/-- `ρ = 1/√(1+q)` -/
noncomputable def rhoR (q : ℝ → ℝ) (x : ℝ) : ℝ := 1 / Real.sqrt (1 + q x)

/-- the recursive bound for the derivatives of `ρ` -/
noncomputable def Krho (n0 K : ℝ) : ℕ → ℝ
  | 0 => 1 / Real.sqrt n0
  | j + 1 => max (1 / Real.sqrt n0)
      (1 / 2 * (2 ^ j * K * (2 ^ j * Krho n0 K j * (2 ^ j * Krho n0 K j * Krho n0 K j))))

variable {q : ℝ → ℝ} {m : ℕ} {n0 K : ℝ} (hq : ContDiff ℝ (m + 1) q)
  (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i q x| ≤ K) (hn : 0 < n0) (hlb : ∀ x, n0 ≤ 1 + q x)
include hq hn hlb

lemma rhoR_contDiff : ContDiff ℝ (m + 1) (rhoR q) := by
  have hs : ContDiff ℝ (m + 1) fun x => Real.sqrt (1 + q x) :=
    (contDiff_const.add hq).sqrt fun x => by linarith [hlb x]
  exact contDiff_const.div hs fun x => (Real.sqrt_pos.2 (by linarith [hlb x])).ne'

lemma rhoR_le (x : ℝ) : |rhoR q x| ≤ 1 / Real.sqrt n0 := by
  unfold rhoR
  rw [abs_of_pos (one_div_pos.2 (Real.sqrt_pos.2 (by linarith [hlb x])))]
  exact one_div_le_one_div_of_le (Real.sqrt_pos.2 hn) (Real.sqrt_le_sqrt (hlb x))

lemma hasDerivAt_rhoR (x : ℝ) :
    HasDerivAt (rhoR q) (-(deriv q x * rhoR q x ^ 3 / 2)) x := by
  have hpos : 0 < 1 + q x := by linarith [hlb x]
  have hd : HasDerivAt q (deriv q x) x :=
    (hq.differentiable (by simp)).differentiableAt.hasDerivAt
  have hs := (hd.const_add 1).sqrt hpos.ne'
  have h := (hasDerivAt_const x (1:ℝ)).div hs (Real.sqrt_pos.2 hpos).ne'
  refine h.congr_deriv ?_
  simp only [rhoR]
  have h1 := Real.sq_sqrt hpos.le
  have h2 : Real.sqrt (1 + q x) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  field_simp
  ring

include hK

lemma qd_Bd : Bd m K (fun x => ((deriv q x : ℝ) : ℂ)) := by
  refine Bd.ofReal (contDiff_succ_iff_deriv.1 hq).2.2 fun i hi x => ?_
  rw [← iteratedDeriv_succ']; exact hK (i + 1) (by omega) x

lemma rho_Bd : ∀ j ≤ m, Bd j (Krho n0 K j) (fun x => (rhoR q x : ℂ)) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨(ofRealCLM.contDiff.comp (rhoR_contDiff hq hn hlb)).of_le (by simp), fun i hi x => ?_⟩
    obtain rfl : i = 0 := by omega
    simpa [Krho] using rhoR_le hq hn hlb x
  | succ j ih =>
    intro hj
    have hIH := ih (by omega)
    have hc : ContDiff ℝ (j + 1) (fun x => (rhoR q x : ℂ)) :=
      (ofRealCLM.contDiff.comp (rhoR_contDiff hq hn hlb)).of_le (by exact_mod_cast (by omega : j + 1 ≤ m + 1))
    have hderiv : deriv (fun x => (rhoR q x : ℂ)) =
        fun x => (-(1 / 2) : ℂ) * (((deriv q x : ℝ) : ℂ) * (rhoR q x : ℂ) ^ 3) := by
      funext x
      rw [((hasDerivAt_rhoR hq hn hlb x).ofReal_comp).deriv]; push_cast; ring
    have h1 : Bd j (‖(-(1 / 2) : ℂ)‖ * (2 ^ j * K * (2 ^ j * Krho n0 K j * (2 ^ j * Krho n0 K j * Krho n0 K j))))
        (fun x => (-(1 / 2) : ℂ) * (((deriv q x : ℝ) : ℂ) * (rhoR q x : ℂ) ^ 3)) :=
      (((qd_Bd hq hK hn hlb).mono (by omega) le_rfl).mul hIH.pow3).const_mul _
    rw [← hderiv] at h1
    have := Bd.of_deriv hc (K0 := 1 / Real.sqrt n0) (fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact rhoR_le hq hn hlb x) h1
    refine this.mono le_rfl (le_of_eq ?_)
    simp only [Krho]; congr 1
    rw [show ‖(-(1 / 2) : ℂ)‖ = 1 / 2 by rw [norm_neg, norm_div, norm_one, Complex.norm_ofNat]]

end rho

end PaperVerify.Chen
