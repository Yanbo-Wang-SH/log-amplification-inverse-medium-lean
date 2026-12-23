import PaperVerify.IM1Lead5

/-!
# cor:threshold（v13 新增）

`T_η(K) = sup({0} ∪ {0 < r ≤ δ_* : W₂(K,δ) ≥ ηδ log K，对所有 0 < δ ≤ r})`（`Tth`）。
`0 < η < 𝔄₂` 时：`K` 充分大有 `0 < T_η(K) < K^{−s}`，且
`log log(1/(K^s T_η(K))) / log K → η/𝔄₂`。
与论文一致：取 `r_±(K) = K^{−s} exp(−K^{β_±})`（`rK`），由定理 2 的联合极限得
`r₊ ≤ T_η ≤ r₋`。这里 `δ_*` 可取任意正数（论文取 thm:small 的 `δ_*`）。
-/

open Complex Real MeasureTheory Set Filter Topology intervalIntegral
open PaperVerify.RLM PaperVerify.Bao PaperVerify.Chen PaperVerify.Chen.Obs
open scoped ENNReal

namespace PaperVerify.IM1

variable {n0 Mq K0 : ℝ} {m : ℕ} {q0 : ℝ → ℝ}

/-- 阈值集合 -/
def Tset (n0 Mq : ℝ) (m : ℕ) (q0 : ℝ → ℝ) (δst η K : ℝ) : Set ℝ :=
  {r | 0 < r ∧ r ≤ δst ∧ ∀ δ, 0 < δ → δ ≤ r →
    η * δ * Real.log K ≤ Wp n0 Mq (m + 1) q0 K δ (ENNReal.ofReal 2)}

/-- `T_η(K)` -/
noncomputable def Tth (n0 Mq : ℝ) (m : ℕ) (q0 : ℝ → ℝ) (δst η K : ℝ) : ℝ :=
  sSup ({0} ∪ Tset n0 Mq m q0 δst η K)

/-- `r_β(K) = K^{−s} e^{−K^β}` -/
noncomputable def rK (m : ℕ) (β K : ℝ) : ℝ := 1 / K ^ (m + 1) * Real.exp (-(K ^ β))

lemma rK_pos {β K : ℝ} (hK : 0 < K) : 0 < rK m β K := by unfold rK; positivity

lemma rK_mul {β K : ℝ} (hK : 0 < K) : rK m β K * K ^ (m + 1) = Real.exp (-(K ^ β)) := by
  unfold rK; field_simp

lemma rK_lt {β K : ℝ} (hK : 0 < K) : rK m β K < 1 / K ^ (m + 1) := by
  unfold rK
  have : Real.exp (-(K ^ β)) < 1 := Real.exp_lt_one_iff.2 (by linarith [Real.rpow_pos_of_pos hK β])
  have h0 : 0 < 1 / K ^ (m + 1) := by positivity
  nlinarith

/-- `δ ≤ r_β(K)` ⇒ `D ≥ 1 + β log K` -/
lemma Damp_ge_rK {β K δ : ℝ} (hK : 1 ≤ K) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hδ : 0 < δ)
    (hδr : δ ≤ rK m β K) : 1 + β * Real.log K ≤ Damp (m + 1) K δ := by
  have hK0 : 0 < K := by linarith
  have hKs : 0 < K ^ (m + 1) := by positivity
  have hKb : 0 < K ^ β := Real.rpow_pos_of_pos hK0 β
  have h1 : δ * K ^ (m + 1) ≤ rK m β K * K ^ (m + 1) := mul_le_mul_of_nonneg_right hδr hKs.le
  rw [rK_mul hK0] at h1
  have h2 : Real.exp (K ^ β) ≤ 1 / (δ * K ^ (m + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (K ^ β)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    linarith [show Real.exp (K ^ β) * (δ * K ^ (m + 1)) = δ * K ^ (m + 1) * Real.exp (K ^ β) by ring]
  have h3 : K ^ β ≤ Real.log (1 / (δ * K ^ (m + 1))) := by
    rw [← Real.log_exp (K ^ β)]; exact Real.log_le_log (Real.exp_pos _) h2
  have hL : 1 + K ^ β ≤ Lamp (m + 1) K δ := by
    unfold Lamp; linarith [le_max_right 0 (Real.log (1 / (δ * K ^ (m + 1))))]
  have hKK : K ^ β ≤ K := by
    have := Real.rpow_le_rpow_of_exponent_le hK hβ1; rwa [Real.rpow_one] at this
  have hmin : K ^ β ≤ min K (Lamp (m + 1) K δ) := le_min hKK (by linarith)
  have hlog : Real.log (K ^ β) ≤ Real.log (min K (Lamp (m + 1) K δ)) := Real.log_le_log hKb hmin
  rw [Real.log_rpow hK0] at hlog
  show 1 + β * Real.log K ≤ 1 + Real.log (min K (Lamp (m + 1) K δ))
  linarith

lemma Damp_rK_le {β K : ℝ} (hK : 1 ≤ K) (hβ0 : 0 ≤ β) :
    Damp (m + 1) K (rK m β K) ≤ 1 + Real.log 2 + β * Real.log K := by
  have hK0 : 0 < K := by linarith
  have hKs : 0 < K ^ (m + 1) := by positivity
  have hKb1 : 1 ≤ K ^ β := Real.one_le_rpow hK hβ0
  have hL : Lamp (m + 1) K (rK m β K) = 1 + K ^ β := by
    unfold Lamp
    have : 1 / (rK m β K * K ^ (m + 1)) = Real.exp (K ^ β) := by
      rw [rK_mul hK0, one_div, ← Real.exp_neg, neg_neg]
    rw [this, Real.log_exp, max_eq_right (by linarith)]
  have hmin : min K (Lamp (m + 1) K (rK m β K)) ≤ 2 * K ^ β := by
    rw [hL]; exact (min_le_right _ _).trans (by linarith)
  have hpos : 0 < min K (Lamp (m + 1) K (rK m β K)) := by rw [hL]; exact lt_min hK0 (by linarith)
  have hlog := Real.log_le_log hpos hmin
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hK0] at hlog
  show 1 + Real.log (min K (Lamp (m + 1) K (rK m β K))) ≤ 1 + Real.log 2 + β * Real.log K
  linarith

/-- `r₊ ≤ T_η(K) ≤ r₋`（`K` 充分大） -/
theorem thresh_core (cd : ClassData n0 Mq (m + 1) q0) (hint : Interior n0 Mq (m + 1) q0) (hm : 4 ≤ m)
    (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0) {δst η : ℝ} (hδst : 0 < δst)
    (hη : 0 < η) {βm βp : ℝ} (hβm0 : 0 < βm) (hβm : βm * Ap cd 2 < η) (hβp : η < βp * Ap cd 2)
    (hβp1 : βp ≤ 1) :
    ∃ K2 : ℝ, ∀ K, K2 ≤ K → rK m βp K ≤ Tth n0 Mq m q0 δst η K ∧ Tth n0 Mq m q0 δst η K ≤ rK m βm K := by
  obtain ⟨hA, -, hlim⟩ := thm_lead cd hint hm hK0 (p := 2) le_rfl
  set A := Ap cd 2 with hAd
  have hβp0 : 0 < βp := by
    by_contra h; push_neg at h; nlinarith
  have hβmp : βm < βp := by
    by_contra h; push_neg at h
    have := mul_le_mul_of_nonneg_right h hA.le; linarith
  obtain ⟨ε', hε'd⟩ : ∃ e, e = min (A / 2) (min ((βp * A - η) / (2 * βp)) ((η - βm * A) / (2 * βm))) :=
    ⟨_, rfl⟩
  have hε' : 0 < ε' := by
    rw [hε'd]
    exact lt_min (by linarith) (lt_min (div_pos (by linarith) (by linarith)) (div_pos (by linarith) (by linarith)))
  have hεA : ε' ≤ A / 2 := by rw [hε'd]; exact min_le_left _ _
  have hεp : ε' * βp ≤ (βp * A - η) / 2 := by
    have : ε' ≤ (βp * A - η) / (2 * βp) := by rw [hε'd]; exact (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by linarith)] at this; linarith
  have hεm : ε' * βm ≤ (η - βm * A) / 2 := by
    have : ε' ≤ (η - βm * A) / (2 * βm) := by rw [hε'd]; exact (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at this; linarith
  have hlow : η ≤ (A - ε') * βp := by nlinarith
  have hgap : 0 < η - (A + ε') * βm := by nlinarith
  obtain ⟨K1, D1, hKD⟩ := hlim ε' hε'
  set cf := (A + ε') * (1 + Real.log 2) / (η - (A + ε') * βm) + 1 with hcf
  refine ⟨max (max K1 (max 2 (1 / δst))) (max (Real.exp ((D1 - 1) / βm)) (Real.exp cf)), fun K hK => ?_⟩
  have hKK1 : K1 ≤ K := (le_max_left _ _).trans ((le_max_left _ _).trans hK)
  have hK2 : 2 ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hK))
  have hKδ : 1 / δst ≤ K := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hK))
  have hKD1 : Real.exp ((D1 - 1) / βm) ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans hK)
  have hKcf : Real.exp cf ≤ K := (le_max_right _ _).trans ((le_max_right _ _).trans hK)
  have hK0' : 0 < K := by linarith
  have hK1 : (1:ℝ) ≤ K := by linarith
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hlD1 : (D1 - 1) / βm ≤ Real.log K := by
    rw [← Real.exp_le_exp, Real.exp_log hK0']; exact hKD1
  have hlcf : cf ≤ Real.log K := by
    rw [← Real.exp_le_exp, Real.exp_log hK0']; exact hKcf
  have hD1m : D1 ≤ 1 + βm * Real.log K := by
    rw [div_le_iff₀ hβm0] at hlD1; linarith
  have hβlog : βm * Real.log K ≤ βp * Real.log K := mul_le_mul_of_nonneg_right hβmp.le hlogK
  -- 集合有上界、非空
  set S := ({0} ∪ Tset n0 Mq m q0 δst η K : Set ℝ) with hS
  have hbdd : BddAbove S := ⟨δst, by
    rintro x (hx | hx)
    · rw [Set.mem_singleton_iff.1 hx]; exact hδst.le
    · exact hx.2.1⟩
  have hne : S.Nonempty := ⟨0, Or.inl rfl⟩
  constructor
  · -- `r₊ ∈ Tset`
    have hmem : rK m βp K ∈ Tset n0 Mq m q0 δst η K := by
      refine ⟨rK_pos hK0', ?_, fun δ hδ hδr => ?_⟩
      · have a1 := (rK_lt (m := m) (β := βp) hK0').le
        have a2 : 1 / K ^ (m + 1) ≤ 1 / K :=
          one_div_le_one_div_of_le hK0' (le_self_pow₀ hK1 (by omega))
        have a3 : 1 / K ≤ δst := by
          rw [div_le_iff₀ hK0']; rw [div_le_iff₀ hδst] at hKδ; linarith
        linarith
      · have hD := Damp_ge_rK hK1 hβp0.le hβp1 hδ hδr
        have hDD : D1 ≤ Damp (m + 1) K δ := by linarith
        have h := hKD K δ hKK1 hδ hDD
        have hDp : 0 < Damp (m + 1) K δ := by nlinarith
        have hδD : 0 < δ * Damp (m + 1) K δ := mul_pos hδ hDp
        have h2 : (A - ε') * (δ * Damp (m + 1) K δ) ≤ Wp n0 Mq (m + 1) q0 K δ (ENNReal.ofReal 2) := by
          rw [← le_div_iff₀ hδD]; linarith [(abs_le.1 h).1]
        have h3 : η * δ * Real.log K ≤ (A - ε') * (δ * (βp * Real.log K)) := by
          have := mul_le_mul_of_nonneg_right hlow (mul_nonneg hδ.le hlogK)
          nlinarith
        have h4 : (A - ε') * (δ * (βp * Real.log K)) ≤ (A - ε') * (δ * Damp (m + 1) K δ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hδ.le) (by linarith)
        linarith
    exact le_csSup hbdd (Or.inr hmem)
  · -- `T ≤ r₋`
    refine csSup_le hne ?_
    rintro x (hx | hx)
    · rw [Set.mem_singleton_iff.1 hx]; exact (rK_pos hK0').le
    · by_contra hlt
      push_neg at hlt
      set r := rK m βm K with hr
      have hr0 : 0 < r := rK_pos hK0'
      have hge := hx.2.2 r hr0 hlt.le
      have hD := Damp_ge_rK hK1 hβm0.le (hβmp.le.trans hβp1) hr0 le_rfl
      have hDD : D1 ≤ Damp (m + 1) K r := by linarith
      have h := hKD K r hKK1 hr0 hDD
      have hDp : 0 < Damp (m + 1) K r := by nlinarith
      have hδD : 0 < r * Damp (m + 1) K r := mul_pos hr0 hDp
      have h2 : Wp n0 Mq (m + 1) q0 K r (ENNReal.ofReal 2) ≤ (A + ε') * (r * Damp (m + 1) K r) := by
        rw [← div_le_iff₀ hδD]; linarith [(abs_le.1 h).2]
      have hDu := Damp_rK_le (m := m) hK1 hβm0.le
      have h3 : (A + ε') * (r * Damp (m + 1) K r) ≤ (A + ε') * (r * (1 + Real.log 2 + βm * Real.log K)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDu hr0.le) (by linarith)
      have h4 : (A + ε') * (1 + Real.log 2 + βm * Real.log K) < η * Real.log K := by
        have a1 : (A + ε') * (1 + Real.log 2) / (η - (A + ε') * βm) < Real.log K := by linarith
        rw [div_lt_iff₀ hgap] at a1
        nlinarith
      have h5 : (A + ε') * (r * (1 + Real.log 2 + βm * Real.log K)) < η * r * Real.log K := by
        have := mul_lt_mul_of_pos_left h4 hr0
        nlinarith
      linarith

/-- `r₊ ≤ T ≤ r₋` ⇒ `β₋ ≤ log log(1/(K^s T))/log K ≤ β₊` -/
lemma loglog_bounds {βm βp K T : ℝ} (hK : 1 < K) (hβm0 : 0 < βm)
    (h1 : rK m βp K ≤ T) (h2 : T ≤ rK m βm K) :
    βm ≤ Real.log (Real.log (1 / (K ^ (m + 1) * T))) / Real.log K ∧
      Real.log (Real.log (1 / (K ^ (m + 1) * T))) / Real.log K ≤ βp := by
  have hK0 : 0 < K := by linarith
  have hlK : 0 < Real.log K := Real.log_pos hK
  have hKs : 0 < K ^ (m + 1) := by positivity
  have hT : 0 < T := lt_of_lt_of_le (rK_pos hK0) h1
  have hKT : 0 < K ^ (m + 1) * T := by positivity
  have e : ∀ β, 1 / (K ^ (m + 1) * rK m β K) = Real.exp (K ^ β) := fun β => by
    rw [mul_comm, rK_mul hK0, one_div, ← Real.exp_neg, neg_neg]
  have a1 : Real.exp (K ^ βm) ≤ 1 / (K ^ (m + 1) * T) := by
    rw [← e βm]
    exact one_div_le_one_div_of_le hKT (mul_le_mul_of_nonneg_left h2 hKs.le)
  have a2 : 1 / (K ^ (m + 1) * T) ≤ Real.exp (K ^ βp) := by
    rw [← e βp]
    exact one_div_le_one_div_of_le (mul_pos hKs (rK_pos hK0)) (mul_le_mul_of_nonneg_left h1 hKs.le)
  have b1 : K ^ βm ≤ Real.log (1 / (K ^ (m + 1) * T)) := by
    rw [← Real.log_exp (K ^ βm)]; exact Real.log_le_log (Real.exp_pos _) a1
  have b2 : Real.log (1 / (K ^ (m + 1) * T)) ≤ K ^ βp := by
    rw [← Real.log_exp (K ^ βp)]; exact Real.log_le_log (by positivity) a2
  have hKb : 0 < K ^ βm := Real.rpow_pos_of_pos hK0 βm
  have c1 : βm * Real.log K ≤ Real.log (Real.log (1 / (K ^ (m + 1) * T))) := by
    rw [← Real.log_rpow hK0]; exact Real.log_le_log hKb b1
  have c2 : Real.log (Real.log (1 / (K ^ (m + 1) * T))) ≤ βp * Real.log K := by
    rw [← Real.log_rpow hK0]; exact Real.log_le_log (by linarith) b2
  exact ⟨by rw [le_div_iff₀ hlK]; exact c1, by rw [div_le_iff₀ hlK]; exact c2⟩

/-- **cor:threshold** -/
theorem cor_threshold (cd : ClassData n0 Mq (m + 1) q0) (hint : Interior n0 Mq (m + 1) q0) (hm : 4 ≤ m)
    (hK0 : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j q0 x| ≤ K0) {δst η : ℝ} (hδst : 0 < δst)
    (hη : 0 < η) (hηA : η < Ap cd 2) :
    (∃ K2 : ℝ, ∀ K, K2 ≤ K → 0 < Tth n0 Mq m q0 δst η K ∧ Tth n0 Mq m q0 δst η K < 1 / K ^ (m + 1)) ∧
    Tendsto (fun K => Real.log (Real.log (1 / (K ^ (m + 1) * Tth n0 Mq m q0 δst η K))) / Real.log K)
      atTop (𝓝 (η / Ap cd 2)) := by
  have hA := (thm_lead cd hint hm hK0 (p := 2) le_rfl).1
  set A := Ap cd 2 with hAd
  set c := η / A with hc
  have hc0 : 0 < c := div_pos hη hA
  have hc1 : c < 1 := by rw [hc, div_lt_one hA]; exact hηA
  have hcA : c * A = η := by rw [hc]; field_simp
  constructor
  · obtain ⟨K2, hK2⟩ := thresh_core cd hint hm hK0 hδst hη (βm := c / 2) (βp := (c + 1) / 2)
      (by positivity) (by nlinarith) (by nlinarith) (by linarith)
    refine ⟨max K2 1, fun K hK => ?_⟩
    have hK0' : 0 < K := by linarith [le_max_right K2 1]
    obtain ⟨a1, a2⟩ := hK2 K ((le_max_left _ _).trans hK)
    exact ⟨lt_of_lt_of_le (rK_pos hK0') a1, lt_of_le_of_lt a2 (rK_lt hK0')⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    set βm := max (c - ε / 2) (c / 2) with hβmd
    set βp := min (c + ε / 2) ((c + 1) / 2) with hβpd
    have hβm0 : 0 < βm := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hβmc : βm < c := max_lt (by linarith) (by linarith)
    have hβpc : c < βp := lt_min (by linarith) (by linarith)
    have hβp1 : βp ≤ 1 := (min_le_right _ _).trans (by linarith)
    obtain ⟨K2, hK2⟩ := thresh_core cd hint hm hK0 hδst hη hβm0
      (by nlinarith) (by nlinarith) hβp1
    refine ⟨max K2 2, fun K hK => ?_⟩
    obtain ⟨a1, a2⟩ := hK2 K ((le_max_left _ _).trans hK)
    obtain ⟨b1, b2⟩ := loglog_bounds (by linarith [le_max_right K2 2]) hβm0 a1 a2
    rw [Real.dist_eq, abs_lt]
    have : c - ε / 2 ≤ βm := le_max_left _ _
    have : βp ≤ c + ε / 2 := min_le_left _ _
    constructor <;> linarith

end PaperVerify.IM1

#print axioms PaperVerify.IM1.thresh_core
#print axioms PaperVerify.IM1.cor_threshold
