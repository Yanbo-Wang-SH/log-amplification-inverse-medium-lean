import PaperVerify.ChenReal

/-!
# The impedance `p₋` via the reflected medium

`q̃(x) = q(1-x)`; `p₋(x,k) = p̃₊(1-x,k)` solves `p₋' = -ik(1+q) + ik p₋²`, `p₋(0) = 1`, and inherits
Proposition 2.1 (a)–(c) from `p̃₊` (with `p₋ = ν - iq'/(4(1+q)k) + O(k⁻²)`).
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory
open PaperVerify.RLM
open scoped ComplexConjugate

namespace PaperVerify.Chen

lemma mem_refl {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 1 - x ∈ Icc (0:ℝ) 1 :=
  ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- the reflected medium `q(1-x)` -/
noncomputable def Med.refl (M : Med) : Med where
  q := fun x => M.q (1 - x)
  q1 := fun x => -M.q1 (1 - x)
  q2 := fun x => M.q2 (1 - x)
  q3 := fun x => -M.q3 (1 - x)
  μ0 := M.μ0
  hμ0 := M.hμ0
  hd := fun x => (M.hd (1 - x)).comp_const_sub 1 x
  hc1 := (M.hc1.comp (continuous_const.sub continuous_id)).neg
  h0 := fun t ht => M.h0 (1 - t) fun h => ht ⟨by linarith [h.2], by linarith [h.1]⟩
  hμ := fun x => M.hμ (1 - x)
  hd2 := fun x hx => by
    exact ((M.hd2 (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩).comp_const_sub 1 x).neg.congr_deriv
      (neg_neg _)
  hd3 := fun x hx => (M.hd3 (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩).comp_const_sub 1 x
  hc2 := M.hc2.comp (continuous_const.sub continuous_id).continuousOn fun x hx => mem_refl hx
  hc3 := (M.hc3.comp (continuous_const.sub continuous_id).continuousOn fun x hx => mem_refl hx).neg
  hm2 := M.hm2.comp (measurable_const.sub measurable_id)

lemma _root_.PaperVerify.RLM.Med.InZ.refl {M : Med} {μ Q : ℝ} (hZ : M.InZ μ Q) : (Med.refl M).InZ μ Q where
  hμ := hZ.hμ
  hQ := hZ.hQ
  lb := fun x => hZ.lb (1 - x)
  b0 := fun x hx => hZ.b0 _ (mem_refl hx)
  b1 := fun x hx => by simpa [Med.refl] using hZ.b1 _ (mem_refl hx)
  b2 := fun x hx => hZ.b2 _ (mem_refl hx)
  b3 := fun x hx => by simpa [Med.refl] using hZ.b3 _ (mem_refl hx)

/-- `p₋(x,k) = p̃₊(1-x,k)` -/
noncomputable def pm (M : Med) (k : ℂ) (x : ℝ) : ℂ := pz (Med.refl M).q k (1 - x)

@[simp] lemma pm_zero (M : Med) (k : ℂ) : pm M k 0 = 1 := by simp [pm, UHP.pz_one]

lemma nu_refl (M : Med) (x : ℝ) : nu (Med.refl M).q (1 - x) = nu M.q x := by
  simp [nu, Med.refl]

section pm

variable {M : Med} {μ Q : ℝ} (hZ : M.InZ μ Q)
include hZ

/-- the Riccati equation for `p₋` -/
theorem hasDerivAt_pm {k : ℂ} (hk : 0 ≤ k.im) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (pm M k) (-(I * k * ((1 + M.q x : ℝ) : ℂ)) + I * k * pm M k x ^ 2) x := by
  have hZr := hZ.refl
  have h1x : 1 - x ∈ Icc (0:ℝ) 1 := mem_refl (Ioo_subset_Icc_self hx)
  have hψ := psi_ne_zero (Med.refl M).qc (UHP.hN hZr) (UHP.hqN hZr) (UHP.hpos hZr) hk h1x
  have h := (hasDerivAt_pz (Med.refl M).qc (UHP.hN hZr) (UHP.hqN hZr) k (by linarith [hx.1]) hψ).comp_const_sub 1 x
  refine h.congr_deriv ?_
  simp only [pm, Med.refl, sub_sub_cancel]; ring

theorem pm_bound_real (k : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖pm M k x‖ ≤ Med.Ebar μ Q ∧ μ / Med.Ebar μ Q ≤ (pm M k x).re :=
  pz_bound_real hZ.refl k (mem_refl hx)

theorem pm_deriv_bound_real (k : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖-(I * k * ((1 + M.q x : ℝ) : ℂ)) + I * k * pm M k x ^ 2‖ ≤
      Med.Hbar μ Q * (Med.Nbar Q + Med.Ebar μ Q) := by
  have h := deriv_bound_real hZ.refl k (mem_refl hx)
  rw [← norm_neg]
  convert h using 2
  simp only [pm, Med.refl, sub_sub_cancel]; ring

theorem pm_osc_bound_real (k : ℝ) {t x : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    ‖cexp (2 * I * k * ∫ τ in t..x, pm M k τ)‖ ≤ Med.Ebar μ Q ^ 2 / μ := by
  have h := osc_bound_real hZ.refl k (mem_refl hx) (mem_refl ht)
  have e : ∫ τ in t..x, pm M k τ = ∫ τ in (1 - x)..(1 - t), pz (Med.refl M).q k τ := by
    simp only [pm]; rw [intervalIntegral.integral_comp_sub_left (fun τ => pz (Med.refl M).q k τ)]
  rwa [e]

/-- **Proposition 2.1 (c)** for `p₋`: `p₋ = ν - iq'/(4(1+q)k) + O(k⁻²)` -/
theorem pm_expansion_real {k : ℝ} (hk1 : 1 ≤ |k|) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖pm M k x - ((nu M.q x : ℂ) - I * M.q1 x / (4 * (1 + M.q x) * k))‖ ≤ c3r μ Q / k ^ 2 := by
  have h := expansion_real hZ.refl hk1 (mem_refl hx)
  convert h using 3
  · rfl
  · rw [nu_refl]; simp only [Med.refl, sub_sub_cancel]; push_cast; ring

end pm

end PaperVerify.Chen
