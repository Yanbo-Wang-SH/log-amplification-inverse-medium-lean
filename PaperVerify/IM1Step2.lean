import PaperVerify.IM1Seg

/-!
# thm:small Step 2：尖峰给出的下界 `W_p ≥ cδ min(p, H)`

* `δ ≥ δ₀ = Θ/K^{m−1}`：直接用尖峰对（prop:Linf），截断误差 `2c_H/K^{m−1} ≤ (c/2)δ`；
* `δ < δ₀`：取 `δ₀` 处的尖峰线段，分成 `n = ⌈δ₀/δ⌉` 段，每段数据距离 `≤ δ`；
  由三角不等式（伸缩和）有一段的 `L^p` 距离 `≥ (1/n)·(c/2)δ₀ min(p, log K) ≥ (c/4)δ min(p, log K)`。
-/

open Complex Set MeasureTheory intervalIntegral
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen PaperVerify.Chen.Obs
open scoped ENNReal

namespace PaperVerify.IM1

/-- 端点：截断解之差的下界 -/
lemma endpoint_lower {n0 Mq K0 a c δ1 p : ℝ} {m : ℕ} {q0 q1 g : ℝ → ℝ}
    (h0 : InQ n0 Mq (m + 1) q0 (fun x => q1 x + 0 * g x))
    (h1 : InQ n0 Mq (m + 1) q0 (fun x => q1 x + 1 * g x)) (hgc : Continuous g)
    (hn0 : 0 < n0) (hm : 4 ≤ m) (hq0 : ContDiff ℝ ((m + 1 : ℕ)) q0)
    (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0)
    (ha : Obs.a1 n0 (Mq + K0) (Mq + K0) m ≤ a) (Ta Tb : TS a)
    (hda : ∀ k, Ta.d k = dq (fun x => q1 x + 1 * g x) k)
    (hdb : ∀ k, Tb.d k = dq (fun x => q1 x + 0 * g x) k) (hp : 2 ≤ p)
    (hc : 0 < c) (hδ1 : 0 < δ1) (hδe : δ1 ≤ Real.exp (-1))
    (hlow : c * δ1 * min p (Real.log (1 / δ1)) ≤ (∫ x in (0:ℝ)..1, |g x| ^ p) ^ (1 / p))
    (herr : 2 * (cH n0 (Mq + K0) (Mq + K0) m / a ^ (m - 1)) ≤ c / 2 * δ1) :
    c / 2 * δ1 * min p (Real.log (1 / δ1)) ≤
      (eLpNorm (fun x => Ta.q x - Tb.q x) (ENNReal.ofReal p) μ01).toReal := by
  have hp1 : (1:ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have ht := trunc_lower h1 h0 hn0 hm hq0 hK0 ha Ta Tb hda hdb _ hp1
  simp only [one_mul, zero_mul, add_zero, add_sub_cancel_left] at ht
  rw [eLpNorm_toReal_eq hgc (by linarith)] at ht
  have hlog : 1 ≤ Real.log (1 / δ1) := by
    rw [Real.le_log_iff_exp_le (by positivity), one_div]
    rw [le_inv_comm₀ (Real.exp_pos 1) hδ1, ← Real.exp_neg]; exact hδe
  have hmin : 1 ≤ min p (Real.log (1 / δ1)) := le_min (by linarith) hlog
  have : c / 2 * δ1 ≤ c / 2 * δ1 * min p (Real.log (1 / δ1)) := by
    have h0' : 0 ≤ c / 2 * δ1 := by positivity
    nlinarith
  linarith

set_option maxHeartbeats 2000000 in
theorem step2_lower {n0 Mq K0 Kχ a0 xs : ℝ} {m : ℕ} {q0 χ : ℝ → ℝ}
    (hn0 : 0 < n0) (hMq : 0 < Mq) (hm : 4 ≤ m)
    (hq0 : ContDiff ℝ ((m + 1 : ℕ)) q0) (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0)
    (hI : Interior n0 Mq (m + 1) q0)
    (hχ : ContDiff ℝ ((m + 1 : ℕ)) χ) (hχ1 : ∀ x, |x - xs| ≤ a0 → χ x = 1)
    (hχb : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i χ x| ≤ Kχ)
    (hχs : ∀ i ≤ m + 1, ∀ x, x ∉ Icc (0:ℝ) 1 → iteratedDeriv i χ x = 0)
    (hχ0 : ∀ x, 0 ≤ χ x) (hχle : ∀ x, χ x ≤ 1) (hKχ : 0 < Kχ)
    (ha0 : 0 < a0) (ha1 : a0 < 1 / 2) (hxa : 0 ≤ xs - a0) (hxb : xs + a0 ≤ 1) :
    ∃ Kst δst c : ℝ, 0 < δst ∧ 0 < c ∧ ∀ K : ℝ, Kst ≤ K → ∀ δ : ℝ, 0 < δ → δ ≤ δst →
      ∀ p : ℝ, 2 ≤ p → ∃ q qt : ℝ → ℝ, InQ n0 Mq (m + 1) q0 q ∧ InQ n0 Mq (m + 1) q0 qt ∧
        (∀ k : ℝ, ‖dq q k - dq qt k‖ ≤ δ) ∧ ∃ T Tt : TS K, (∀ k, T.d k = dq q k) ∧
          (∀ k, Tt.d k = dq qt k) ∧
          c * δ * min p (Hamp K δ) ≤
            (eLpNorm (fun x => T.q x - Tt.q x) (ENNReal.ofReal p) μ01).toReal := by
  obtain ⟨c, hc, δb, hδb, hseg⟩ := spike_segment hn0 hMq (by omega) hq0 hK0 hI hχ hχ1 hχb hχs
    hχ0 hχle hKχ ha0 ha1 hxa hxb
  set R := Mq + K0 with hR
  set cHc := cH n0 R R m with hcH
  set Θ := max 1 (4 * cHc / c) with hΘ
  have hΘ1 : 1 ≤ Θ := le_max_left _ _
  set e1 := Real.exp (-1) with he1
  have he1p : 0 < e1 := Real.exp_pos _
  have he1lt : e1 < 1 := by
    rw [he1]; have := Real.exp_lt_exp.2 (show (-1:ℝ) < 0 by norm_num); rwa [Real.exp_zero] at this
  set aT := max (Obs.a1 n0 R R m) (max (Obs.a0 n0 R R m) (Ex.a6 n0 R R m)) with haT
  refine ⟨max (max 1 aT) (max (Θ / e1) (2 * Θ / δb)), min (δb / 2) e1, c / 4,
    lt_min (by linarith) he1p, by linarith, fun K hK δ hδ hδst p hp => ?_⟩
  have hK1 : 1 ≤ K := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
  have hKa : aT ≤ K := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have hKa1 : Obs.a1 n0 R R m ≤ K := (le_max_left _ _).trans hKa
  have hKa0 : max (Obs.a0 n0 R R m) (Ex.a6 n0 R R m) ≤ K := (le_max_right _ _).trans hKa
  have hKe : Θ / e1 ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hKb : 2 * Θ / δb ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  have hK0p : 0 < K := by linarith
  have hδb2 : δ < δb := lt_of_le_of_lt (hδst.trans (min_le_left _ _)) (by linarith)
  have hδe : δ ≤ e1 := hδst.trans (min_le_right _ _)
  -- `δ₀ = Θ/K^{m−1}`
  set δ0 := Θ / K ^ (m - 1) with hδ0
  have hKm : K ≤ K ^ (m - 1) := le_self_pow₀ hK1 (by omega)
  have hKm2 : K ≤ K ^ (m - 2) := le_self_pow₀ hK1 (by omega)
  have hKmp : 0 < K ^ (m - 1) := by positivity
  have hδ0p : 0 < δ0 := by positivity
  have hδ0K : δ0 ≤ Θ / K := div_le_div_of_nonneg_left (by linarith) hK0p hKm
  have hδ0e : δ0 ≤ e1 := hδ0K.trans (by rw [div_le_iff₀ hK0p]; rw [div_le_iff₀ he1p] at hKe; linarith)
  have hδ0b : δ0 < δb := by
    have : Θ / K ≤ δb / 2 := by
      rw [div_le_iff₀ hK0p]; rw [div_le_iff₀ hδb] at hKb; linarith
    linarith
  have herr : ∀ δ1, δ0 ≤ δ1 → 2 * (cH n0 (Mq + K0) (Mq + K0) m / K ^ (m - 1)) ≤ c / 2 * δ1 := by
    intro δ1 h
    rw [← hR, ← hcH]
    have h1 : 4 * cHc / c ≤ Θ := le_max_right _ _
    rw [div_le_iff₀ hc] at h1
    have : 2 * (cHc / K ^ (m - 1)) = 2 * cHc / K ^ (m - 1) := by ring
    rw [this, div_le_iff₀ hKmp]
    have h2 : Θ ≤ δ1 * K ^ (m - 1) := by rw [hδ0, div_le_iff₀ hKmp] at h; linarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hc.le]
  have hHlog : Hamp K δ ≤ Real.log (1 / δ) := min_le_right _ _
  have hHK : Hamp K δ ≤ Real.log K := min_le_left _ _
  rcases le_or_gt δ0 δ with hreg | hreg
  · -- 情形一：`δ ≥ δ₀`
    obtain ⟨q1, g, hgc, hQ, hdist, hlow⟩ := hseg δ hδ hδb2
    have hQ0 := hQ 0 ⟨le_rfl, zero_le_one⟩
    have hQ1 := hQ 1 ⟨zero_le_one, le_rfl⟩
    obtain ⟨Ta, hTa, -⟩ := prop_obs hQ1 hn0 hm hq0 hK0 hKa0
    obtain ⟨Tb, hTb, -⟩ := prop_obs hQ0 hn0 hm hq0 hK0 hKa0
    refine ⟨_, _, hQ1, hQ0, fun k => ?_, Ta, Tb, hTa, hTb, ?_⟩
    · have := hdist 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ k
      simpa using this
    · have hE := endpoint_lower hQ0 hQ1 hgc hn0 hm hq0 hK0 hKa1 Ta Tb hTa hTb hp hc hδ hδe
        (hlow p hp) (herr δ hreg)
      have hmin : min p (Hamp K δ) ≤ min p (Real.log (1 / δ)) := min_le_min le_rfl hHlog
      have h0 : 0 ≤ min p (Hamp K δ) := by
        apply le_min (by linarith)
        exact le_min (Real.log_nonneg hK1)
          (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
      have : c / 4 * δ * min p (Hamp K δ) ≤ c / 2 * δ * min p (Real.log (1 / δ)) := by
        have := mul_le_mul_of_nonneg_left hmin (mul_nonneg (by linarith : (0:ℝ) ≤ c / 2) hδ.le)
        have h2 : c / 4 * δ * min p (Hamp K δ) ≤ c / 2 * δ * min p (Hamp K δ) := by
          have : c / 4 * δ ≤ c / 2 * δ := by nlinarith
          exact mul_le_mul_of_nonneg_right this h0
        linarith
      linarith
  · -- 情形二：`δ < δ₀`，线段分割
    obtain ⟨q1, g, hgc, hQ, hdist, hlow⟩ := hseg δ0 hδ0p hδ0b
    set n : ℕ := ⌈δ0 / δ⌉₊ with hn
    have hrat : 1 < δ0 / δ := by rw [lt_div_iff₀ hδ]; linarith
    have hn1 : δ0 / δ ≤ n := Nat.le_ceil _
    have hn2 : (n : ℝ) < δ0 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have hnpos : 0 < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
    have hnR : (0:ℝ) < n := by exact_mod_cast hnpos
    set u : ℕ → ℝ := fun i => min 1 ((i : ℝ) / n) with hu
    have huI : ∀ i, u i ∈ Icc (0:ℝ) 1 := fun i =>
      ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩
    have hQu : ∀ i, InQ n0 Mq (m + 1) q0 (fun x => q1 x + u i * g x) := fun i => hQ _ (huI i)
    have hTex : ∀ i, ∃ T : TS K, ∀ k, T.d k = dq (fun x => q1 x + u i * g x) k := fun i => by
      obtain ⟨T, hT, -⟩ := prop_obs (hQu i) hn0 hm hq0 hK0 hKa0
      exact ⟨T, hT⟩
    choose T hT using hTex
    have hu0 : u 0 = 0 := by simp [hu]
    have hun : u n = 1 := by simp [hu, div_self hnR.ne']
    -- 端点
    have hQ0 : InQ n0 Mq (m + 1) q0 (fun x => q1 x + 0 * g x) := by
      have := hQu 0; rwa [hu0] at this
    have hQ1 : InQ n0 Mq (m + 1) q0 (fun x => q1 x + 1 * g x) := by
      have := hQu n; rwa [hun] at this
    have hT0 : ∀ k, (T 0).d k = dq (fun x => q1 x + 0 * g x) k := by
      have := hT 0; rwa [hu0] at this
    have hTn : ∀ k, (T n).d k = dq (fun x => q1 x + 1 * g x) k := by
      have := hT n; rwa [hun] at this
    have hE := endpoint_lower hQ0 hQ1 hgc hn0 hm hq0 hK0 hKa1 (T n) (T 0) hTn hT0 hp hc hδ0p hδ0e
      (hlow p hp) (herr δ0 le_rfl)
    have hp1 : (1:ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    have htel := eLpNorm_telescope (g := fun i => (T i).q) (fun i => (T i).cq) hp1 n
    obtain ⟨i, hi, hile⟩ := exists_ge_avg hnpos (hE.trans htel)
    -- 选中的一段
    have hui : u i = (i : ℝ) / n := min_eq_right (by rw [div_le_one hnR]; exact_mod_cast hi.le)
    have hui1 : u (i + 1) = ((i : ℝ) + 1) / n := by
      simp only [hu]; push_cast
      exact min_eq_right (by rw [div_le_one hnR]; exact_mod_cast hi)
    refine ⟨_, _, hQu (i + 1), hQu i, fun k => ?_, T (i + 1), T i, hT (i + 1), hT i, ?_⟩
    · refine (hdist (u i) (huI i) (u (i + 1)) (huI (i + 1)) k).trans ?_
      rw [hui, hui1, show ((i : ℝ) + 1) / n - i / n = 1 / n by ring, abs_of_pos (div_pos one_pos hnR),
        div_mul_eq_mul_div, one_mul, div_le_iff₀ hnR]
      rw [div_le_iff₀ hδ] at hn1; linarith
    · -- `(c/2)δ₀ min(p, log(1/δ₀)) / n ≥ (c/4)δ min(p, H)`
      refine le_trans ?_ hile
      have hlogd : Real.log K ≤ Real.log (1 / δ0) := by
        apply Real.log_le_log hK0p
        rw [hδ0, one_div_div, le_div_iff₀ (by linarith)]
        have : Θ ≤ K ^ (m - 2) := by
          rw [div_le_iff₀ he1p] at hKe
          have : Θ ≤ K := by nlinarith [he1p, he1lt]
          linarith
        calc K * Θ ≤ K * K ^ (m - 2) := mul_le_mul_of_nonneg_left this hK0p.le
          _ = K ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
      have h0 : 0 ≤ min p (Hamp K δ) := by
        apply le_min (by linarith)
        exact le_min (Real.log_nonneg hK1)
          (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
      have hmin : min p (Hamp K δ) ≤ min p (Real.log (1 / δ0)) :=
        min_le_min le_rfl (hHK.trans hlogd)
      have hnδ : (n : ℝ) * δ ≤ 2 * δ0 := by
        rw [lt_div_iff₀ hδ] at hrat
        have := hn2; rw [show δ0 / δ + 1 = (δ0 + δ) / δ by field_simp, lt_div_iff₀ hδ] at this
        linarith
      rw [le_div_iff₀ hnR]
      calc c / 4 * δ * min p (Hamp K δ) * n = c / 4 * ((n : ℝ) * δ) * min p (Hamp K δ) := by ring
        _ ≤ c / 4 * (2 * δ0) * min p (Hamp K δ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnδ (by linarith)) h0
        _ = c / 2 * δ0 * min p (Hamp K δ) := by ring
        _ ≤ c / 2 * δ0 * min p (Real.log (1 / δ0)) :=
            mul_le_mul_of_nonneg_left hmin (mul_nonneg (by linarith) hδ0p.le)

end PaperVerify.IM1

#print axioms PaperVerify.IM1.step2_lower
