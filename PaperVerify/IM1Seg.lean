import PaperVerify.IM1Lp

/-!
# thm:small Step 2：尖峰对与线段

* `InQ_seg`：`q₁, q₁ + g ∈ 𝒬` ⇒ `q₁ + ug ∈ 𝒬`（`0 ≤ u ≤ 1`，类的凸性）；
* `spike_segment`：prop:Linf 的尖峰对写成线段 `q_u = q₁ + u h_w`，相邻参数的数据距离
  `|d_{q_v} − d_{q_u}| ≤ |v − u|δ`（lem:datah 只用两介质的一致界和差的形状），
  端点之差 `h_w` 满足 `‖h_w‖_p ≥ cδ min(p, log(1/δ))`；
* `trunc_lower`：截断解与精确介质之差 `≤ c_H/K^{m−1}`，故
  `‖T_a.q − T_b.q‖_p ≥ ‖q_a − q_b‖_p − 2c_H/K^{m−1}`。
-/

open Complex Set MeasureTheory intervalIntegral
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen PaperVerify.Chen.Obs
open scoped ENNReal

namespace PaperVerify.IM1

lemma InQ_seg {n0 Mq : ℝ} {s : ℕ} {q0 q1 g : ℝ → ℝ} (hq0 : ContDiff ℝ s q0)
    (h1 : InQ n0 Mq s q0 q1) (h2 : InQ n0 Mq s q0 (fun x => q1 x + g x)) {u : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) : InQ n0 Mq s q0 (fun x => q1 x + u * g x) := by
  have hg : ContDiff ℝ s g := by
    have := h2.1.sub h1.1
    simpa using this
  refine ⟨h1.1.add (contDiff_const.mul hg), fun x hx => ?_, fun j hj x => ?_, fun x => ?_⟩
  · show q1 x + u * g x = 0
    have a := h1.2.1 x hx
    have b : q1 x + g x = 0 := h2.2.1 x hx
    rw [a] at b ⊢; rw [zero_add] at b; rw [b]; ring
  · have f1 : ContDiff ℝ j (fun y => q1 y - q0 y) := (h1.1.sub hq0).of_le (by exact_mod_cast hj)
    have f2 : ContDiff ℝ j (fun y => (q1 y + g y) - q0 y) :=
      (h2.1.sub hq0).of_le (by exact_mod_cast hj)
    rw [show (fun y => (q1 y + u * g y) - q0 y) =
        (fun y => (1 - u) * (q1 y - q0 y)) + (fun y => u * ((q1 y + g y) - q0 y)) by
        funext y; simp only [Pi.add_apply]; ring,
      iteratedDeriv_add (contDiff_const.mul f1).contDiffAt (contDiff_const.mul f2).contDiffAt,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
    have a := h1.2.2.1 j hj x
    have b := h2.2.2.1 j hj x
    have hu0 := hu.1
    have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
    calc _ ≤ |(1 - u) * iteratedDeriv j (fun y => q1 y - q0 y) x| +
          |u * iteratedDeriv j (fun y => (q1 y + g y) - q0 y) x| := abs_add_le _ _
      _ ≤ (1 - u) * Mq + u * Mq := by
          rw [abs_mul, abs_mul, abs_of_nonneg hu1, abs_of_nonneg hu0]
          exact add_le_add (mul_le_mul_of_nonneg_left a hu1) (mul_le_mul_of_nonneg_left b hu0)
      _ = Mq := by ring
  · show n0 ≤ 1 + (q1 x + u * g x)
    have a := h1.2.2.2 x
    have b : n0 ≤ 1 + (q1 x + g x) := h2.2.2.2 x
    have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
    nlinarith [mul_le_mul_of_nonneg_left a hu1, mul_le_mul_of_nonneg_left b hu.1]

/-- 尖峰线段 -/
theorem spike_segment {n0 Mq K0 Kχ a0 xs : ℝ} {m : ℕ} {q0 χ : ℝ → ℝ}
    (hn0 : 0 < n0) (hMq : 0 < Mq) (hm : 2 ≤ m)
    (hq0 : ContDiff ℝ ((m + 1 : ℕ)) q0) (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0)
    (hI : Interior n0 Mq (m + 1) q0)
    (hχ : ContDiff ℝ ((m + 1 : ℕ)) χ) (hχ1 : ∀ x, |x - xs| ≤ a0 → χ x = 1)
    (hχb : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i χ x| ≤ Kχ)
    (hχs : ∀ i ≤ m + 1, ∀ x, x ∉ Icc (0:ℝ) 1 → iteratedDeriv i χ x = 0)
    (hχ0 : ∀ x, 0 ≤ χ x) (hχle : ∀ x, χ x ≤ 1) (hKχ : 0 < Kχ)
    (ha0 : 0 < a0) (ha1 : a0 < 1 / 2) (hxa : 0 ≤ xs - a0) (hxb : xs + a0 ≤ 1) :
    ∃ c > 0, ∃ δb > 0, ∀ δ, 0 < δ → δ < δb → ∃ q1 g : ℝ → ℝ, Continuous g ∧
      (∀ u ∈ Icc (0:ℝ) 1, InQ n0 Mq (m + 1) q0 (fun x => q1 x + u * g x)) ∧
      (∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, ∀ k : ℝ,
        ‖dq (fun x => q1 x + v * g x) k - dq (fun x => q1 x + u * g x) k‖ ≤ |v - u| * δ) ∧
      (∀ p : ℝ, 2 ≤ p →
        c * δ * min p (Real.log (1 / δ)) ≤ (∫ x in (0:ℝ)..1, |g x| ^ p) ^ (1 / p)) := by
  obtain ⟨q1, c0, hc0, hq1, hq1M, hq1n⟩ := hI
  set R := Mq + K0 with hR
  set Cs := max 1 (Cstar a0 (bC n0 R) (c1D n0 R) (c2D n0 R) Kχ) with hCsdef
  have hCs : 1 ≤ Cs := le_max_left _ _
  have hCs0 : 0 < Cs := by linarith
  have hCchi : 0 < Cchi m Kχ := by unfold Cchi; positivity
  set K := 2 * Cchi m Kχ / Mq with hKdef
  have hK : 0 < K := by positivity
  obtain ⟨δb, hδb, hsm⟩ := exists_delta_bar (m := m) hK hCs ha0 hc0
  have hcc : 0 < cchi a0 := lt_min (by have := c1s_pos; positivity) (Real.sqrt_pos.2 (by linarith))
  refine ⟨cchi a0 / (2 * ((m:ℝ) + 1) * Cs), div_pos hcc (by positivity), δb, hδb, fun δ hδ hδb' => ?_⟩
  obtain ⟨hs1, hs2, hs3⟩ := hsm δ hδ hδb'
  set w := wch K Cs δ m with hwdef
  have hL := fun (p : ℝ) (hp : 2 ≤ p) => thm_Linf_Q hχ hχ1 hχb hχs hχ0 hχle hKχ hMq ha0 ha1 hxa hxb
    hCs hδ hs1 hs2 hs3 hq0 hq1.1 hq1.2.1 hq1M hq1n hp
  have hqt : InQ n0 Mq (m + 1) q0 (fun x => q1 x + hspike χ (δ / Cs) w xs x) := (hL 2 le_rfl).1
  have hw : 0 < w := Real.rpow_pos_of_pos (by positivity) _
  have hwχ : w ≤ a0 * Real.exp (-4) := by
    have := Real.rpow_le_rpow (by positivity) hs2 (by positivity : (0:ℝ) ≤ 1 / ((m:ℝ) + 1))
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel (by positivity), Real.rpow_one] at this
  have he4 : Real.exp (-4) ≤ 1 := by
    have := Real.exp_le_exp.2 (show (-4:ℝ) ≤ 0 by norm_num); rwa [Real.exp_zero] at this
  have hw2 : w ≤ 1 / 2 := by nlinarith [Real.exp_pos (-4)]
  have hs3' : 3 ≤ m + 1 := by omega
  have hχd : Differentiable ℝ χ := hχ.differentiable (by exact_mod_cast (Nat.succ_ne_zero m))
  have hχc1 : Continuous (deriv χ) := hχ.continuous_deriv (by exact_mod_cast (by omega : 1 ≤ m + 1))
  have hχD : ∀ x, |deriv χ x| ≤ Kχ := fun x => by
    have := hχb 1 (by omega) x
    rwa [iteratedDeriv_one] at this
  have hχe := zero_at_ends hχ.continuous (fun x hx => by
    have := hχs 0 (Nat.zero_le _) x hx
    simpa using this)
  set g : ℝ → ℝ := hspike χ (δ / Cs) w xs with hg
  have hgc : Continuous g :=
    (continuous_const.mul hχ.continuous).mul ((cont_Lw hw).comp (continuous_id.sub continuous_const))
  have hseg : ∀ u ∈ Icc (0:ℝ) 1, InQ n0 Mq (m + 1) q0 (fun x => q1 x + u * g x) :=
    fun u hu => InQ_seg hq0 hq1 hqt hu
  have hdist : ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, u ≤ v → ∀ k : ℝ,
      ‖dq (fun x => q1 x + v * g x) k - dq (fun x => q1 x + u * g x) k‖ ≤ (v - u) * δ := by
    intro u hu v hv huv k
    have hZ := toMed_InZ (hseg u hu) hn0 hs3' hq0 hK0
    have hZt := toMed_InZ (hseg v hv) hn0 hs3' hq0 hK0
    have hd := data_diff_spike (Kχ := Kχ) (δ' := (v - u) * (δ / Cs)) (w := w) hZ hZt
      (fun x => by
        show q1 x + v * g x = (q1 x + u * g x) + hspike χ ((v - u) * (δ / Cs)) w xs x
        rw [hg]; unfold hspike; ring)
      hχd hχc1 hχ0 hχle hχ1 hχD hχe.1 hχe.2 hw hw2 (mul_nonneg (by linarith) (div_pos hδ hCs0).le) ha0 (by linarith) hxa hxb k
    refine hd.trans ?_
    have hC : Cstar a0 (bC n0 R) (c1D n0 R) (c2D n0 R) Kχ ≤ Cs := le_max_right _ _
    calc Cstar a0 (bC n0 R) (c1D n0 R) (c2D n0 R) Kχ * ((v - u) * (δ / Cs))
        ≤ Cs * ((v - u) * (δ / Cs)) :=
          mul_le_mul_of_nonneg_right hC (mul_nonneg (by linarith) (div_pos hδ hCs0).le)
      _ = (v - u) * δ := by field_simp
  refine ⟨q1, g, hgc, hseg, fun u hu v hv k => ?_, fun p hp => (hL p hp).2⟩
  rcases le_total u v with h | h
  · rw [abs_of_nonneg (by linarith)]; exact hdist u hu v hv h k
  · rw [norm_sub_rev, abs_of_nonpos (by linarith), neg_sub]; exact hdist v hv u hu h k

/-- 截断解之差与精确介质之差的比较 -/
theorem trunc_lower {n0 Mq K0 a : ℝ} {m : ℕ} {q0 qa qb : ℝ → ℝ}
    (ha' : InQ n0 Mq (m + 1) q0 qa) (hb' : InQ n0 Mq (m + 1) q0 qb)
    (hn0 : 0 < n0) (hm : 4 ≤ m) (hq0 : ContDiff ℝ ((m + 1 : ℕ)) q0)
    (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0)
    (ha : Obs.a1 n0 (Mq + K0) (Mq + K0) m ≤ a) (Ta Tb : TS a)
    (hda : ∀ k, Ta.d k = dq qa k) (hdb : ∀ k, Tb.d k = dq qb k) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    (eLpNorm (fun x => qa x - qb x) p μ01).toReal -
        2 * (cH n0 (Mq + K0) (Mq + K0) m / a ^ (m - 1)) ≤
      (eLpNorm (fun x => Ta.q x - Tb.q x) p μ01).toReal := by
  have hca : Continuous qa := ha'.1.continuous
  have hcb : Continuous qb := hb'.1.continuous
  have h1 := trunc_close ha' hn0 hm hq0 hK0 ha Ta hda
  have h2 := trunc_close hb' hn0 hm hq0 hK0 ha Tb hdb
  have hC0 : 0 ≤ cH n0 (Mq + K0) (Mq + K0) m / a ^ (m - 1) :=
    (abs_nonneg _).trans (h1 0 ⟨le_rfl, zero_le_one⟩)
  have hE := eLpNorm_le_sup (f := fun x => (qa x - qb x) - (Ta.q x - Tb.q x))
    ((hca.sub hcb).sub (Ta.cq.sub Tb.cq)) (C := 2 * (cH n0 (Mq + K0) (Mq + K0) m / a ^ (m - 1)))
    (by linarith) (fun x hx => by
      have a1 := h1 x hx; have a2 := h2 x hx
      rw [abs_le] at a1 a2 ⊢; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]) p
  have hr := eLpNorm_rev_tri (f := fun x => qa x - qb x)
    (g := fun x => (qa x - qb x) - (Ta.q x - Tb.q x)) (hca.sub hcb) ((hca.sub hcb).sub (Ta.cq.sub Tb.cq)) hp
  rw [show ((fun x => qa x - qb x) - fun x => (qa x - qb x) - (Ta.q x - Tb.q x)) =
    fun x => Ta.q x - Tb.q x by funext x; simp] at hr
  linarith

end PaperVerify.IM1

#print axioms PaperVerify.IM1.spike_segment
#print axioms PaperVerify.IM1.trunc_lower
