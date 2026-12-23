import PaperVerify.BaoLp

/-!
# Bao paper, §3.4: optimality in the admissible class (the logarithmic spike)

`h_w(x) = δ' χ(x) L_w(x - x_*)`, `L_w(y) = ½ log(y² + w²)`.
Lemma `hsize`: value at `x_*`, `L^∞` bound, and `‖h_w‖_{L^p} ≥ c δ' min(p, log 1/w)`.
-/

open MeasureTheory Set Filter Topology intervalIntegral
open scoped Real

namespace PaperVerify.Bao

/-- `L_w(y) = ½ log(y² + w²)` -/
noncomputable def Lw (w y : ℝ) : ℝ := Real.log (y ^ 2 + w ^ 2) / 2

/-- the spike `h_w(x) = δ' χ(x) L_w(x - x_*)` -/
noncomputable def hspike (χ : ℝ → ℝ) (δ' w xs : ℝ) (x : ℝ) : ℝ := δ' * χ x * Lw w (x - xs)

lemma cont_Lw {w : ℝ} (hw : 0 < w) : Continuous (Lw w) := by
  unfold Lw
  exact ((continuous_pow 2).add continuous_const).log
    (fun y => (add_pos_of_nonneg_of_pos (sq_nonneg y) (pow_pos hw 2)).ne') |>.div_const _

lemma Lw_zero {w : ℝ} (hw : 0 < w) : Lw w 0 = Real.log w := by
  unfold Lw
  rw [zero_pow two_ne_zero, zero_add, Real.log_pow]; push_cast; ring

lemma Lw_lower {w y : ℝ} (hw : 0 < w) : Real.log w ≤ Lw w y := by
  unfold Lw
  have : Real.log (w ^ 2) ≤ Real.log (y ^ 2 + w ^ 2) :=
    Real.log_le_log (by positivity) (by nlinarith [sq_nonneg y])
  rw [Real.log_pow] at this; push_cast at this; linarith

lemma Lw_upper {w y : ℝ} (hw : 0 < w) (hw2 : w ≤ 1 / 2) (hy : |y| ≤ 1) :
    Lw w y ≤ Real.log (5 / 4) / 2 := by
  unfold Lw
  have hy2 : y ^ 2 ≤ 1 := by nlinarith [sq_abs y, abs_nonneg y]
  have : y ^ 2 + w ^ 2 ≤ 5 / 4 := by nlinarith
  have := Real.log_le_log (by positivity) this
  linarith

section spike
variable {χ : ℝ → ℝ} {δ' w xs a0 : ℝ}

/-- `|h_w(x_*)| = δ' log(1/w)` -/
lemma hspike_at (hχ : χ xs = 1) (hw : 0 < w) (hw1 : w ≤ 1) (hδ : 0 ≤ δ') :
    |hspike χ δ' w xs xs| = δ' * Real.log (1 / w) := by
  unfold hspike
  rw [hχ, sub_self, Lw_zero hw, mul_one, abs_mul, abs_of_nonneg hδ,
    abs_of_nonpos (Real.log_nonpos hw.le hw1), one_div, Real.log_inv]

/-- `‖h_w‖_∞ ≤ δ'(log(1/w) + C)` -/
lemma hspike_sup (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1) (hw : 0 < w) (hw2 : w ≤ 1 / 2)
    (hδ : 0 ≤ δ') {x : ℝ} (hx : |x - xs| ≤ 1) :
    |hspike χ δ' w xs x| ≤ δ' * (Real.log (1 / w) + Real.log (5 / 4) / 2) := by
  unfold hspike
  have h1 := Lw_lower (y := x - xs) hw
  have h2 := Lw_upper hw hw2 hx
  have hl : 0 ≤ Real.log (5 / 4) := Real.log_nonneg (by norm_num)
  have hlw : Real.log (1 / w) = -Real.log w := by rw [one_div, Real.log_inv]
  have hlw0 : 0 ≤ Real.log (1 / w) := Real.log_nonneg (by rw [le_div_iff₀ hw]; linarith)
  have habs : |Lw w (x - xs)| ≤ Real.log (1 / w) + Real.log (5 / 4) / 2 := by
    rw [abs_le]; constructor <;> linarith
  rw [abs_mul, abs_mul, abs_of_nonneg hδ, abs_of_nonneg (hχ0 x)]
  calc δ' * χ x * |Lw w (x - xs)| ≤ δ' * 1 * (Real.log (1 / w) + Real.log (5 / 4) / 2) := by
        gcongr; exact hχ1 x
    _ = _ := by ring

end spike

section spike2
variable {χ : ℝ → ℝ} {δ' w xs a0 : ℝ}

lemma cont_hspike (hχ : Continuous χ) (hw : 0 < w) : Continuous (hspike χ δ' w xs) :=
  (continuous_const.mul hχ).mul ((cont_Lw hw).comp (continuous_id.sub continuous_const))

/-- `L_w(y) ≤ ½ log(2 y²)` for `w ≤ y` -/
lemma Lw_le_of {y : ℝ} (hw : 0 < w) (hwy : w ≤ y) : Lw w y ≤ Real.log (2 * y ^ 2) / 2 := by
  unfold Lw
  have hy : 0 < y := by linarith
  have := Real.log_le_log (by positivity) (show y ^ 2 + w ^ 2 ≤ 2 * y ^ 2 by nlinarith)
  linarith

/-- lower bound on a block: `|h_w| ≥ δ' s` on `[x_*+u, x_*+v]` when `w ≤ u`, `v ≤ a₀`, `2v² ≤ e^{-2s}` -/
lemma block_lower (hχ : Continuous χ) (hχ1 : ∀ x, |x - xs| ≤ a0 → χ x = 1) (hw : 0 < w)
    (hδ : 0 ≤ δ') {u v s p : ℝ} (hp : 0 < p) (hs : 0 ≤ s) (hwu : w ≤ u) (huv : u ≤ v) (hva : v ≤ a0)
    (hv : 2 * v ^ 2 ≤ Real.exp (-(2 * s))) (h0 : 0 ≤ xs + u) (h1 : xs + v ≤ 1) :
    (δ' * s) ^ p * (v - u) ≤ ∫ x in (0:ℝ)..1, |hspike χ δ' w xs x| ^ p := by
  have hc : Continuous fun x => |hspike χ δ' w xs x| ^ p :=
    (cont_hspike hχ hw).abs.rpow_const fun _ => Or.inr hp.le
  have hmono := intervalIntegral.integral_mono_interval (a := xs + u) (b := xs + v) (c := 0) (d := 1)
    (μ := volume) h0 (by linarith) h1 (ae_of_all _ fun x => Real.rpow_nonneg (abs_nonneg _) p)
    (hc.intervalIntegrable _ _)
  refine le_trans ?_ hmono
  have := intervalIntegral.integral_mono_on (a := xs + u) (b := xs + v) (by linarith)
    (intervalIntegrable_const (c := (δ' * s) ^ p)) (hc.intervalIntegrable (μ := volume) _ _) fun x hx => by
      have hy1 : w ≤ x - xs := by linarith [hx.1]
      have hy2 : x - xs ≤ v := by linarith [hx.2]
      have hyp : 0 < x - xs := by linarith
      have hχx : χ x = 1 := hχ1 x (by rw [abs_of_pos hyp]; linarith)
      have hL : Lw w (x - xs) ≤ -s := by
        refine (Lw_le_of hw hy1).trans ?_
        have h2 : 2 * (x - xs) ^ 2 ≤ Real.exp (-(2 * s)) :=
          le_trans (by nlinarith) hv
        have := Real.log_le_log (by positivity) h2
        rw [Real.log_exp] at this
        linarith
      have habs : δ' * s ≤ |hspike χ δ' w xs x| := by
        unfold hspike; rw [hχx, mul_one, abs_mul, abs_of_nonneg hδ]
        exact mul_le_mul_of_nonneg_left (by rw [abs_of_nonpos (by linarith)]; linarith) hδ
      exact Real.rpow_le_rpow (by positivity) habs hp.le
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  calc (δ' * s) ^ p * (v - u) = (xs + v - (xs + u)) * (δ' * s) ^ p := by ring
    _ ≤ _ := this

/-- monotonicity of `L^p` norms on `[0,1]` -/
lemma Lp_mono {f : ℝ → ℝ} (hf : Continuous f) {r p : ℝ} (hr : 1 ≤ r) (hrp : r ≤ p) :
    (∫ x in (0:ℝ)..1, |f x| ^ r) ^ (1 / r) ≤ (∫ x in (0:ℝ)..1, |f x| ^ p) ^ (1 / p) := by
  have hr0 : 0 < r := by linarith
  have hp0 : 0 < p := by linarith
  set g := fun x => |f x| ^ r
  have hg : Continuous g := hf.abs.rpow_const fun _ => Or.inr hr0.le
  have hg0 : ∀ x, 0 ≤ g x := fun x => Real.rpow_nonneg (abs_nonneg _) r
  have hq : 1 ≤ p / r := by rw [le_div_iff₀ hr0]; linarith
  have hconv : ConvexOn ℝ (Ici 0) fun t : ℝ => t ^ (p / r) := convexOn_rpow hq
  haveI : IsProbabilityMeasure (volume.restrict (Ioc (0:ℝ) 1)) := ⟨by simp⟩
  have hj := ConvexOn.map_integral_le (μ := volume.restrict (Ioc (0:ℝ) 1)) (f := g) hconv
    (continuous_id.rpow_const fun _ => Or.inr (by positivity)).continuousOn isClosed_Ici
    (ae_of_all _ hg0) (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((hg.rpow_const fun _ => Or.inr (by positivity)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have e : ∀ x, g x ^ (p / r) = |f x| ^ p := fun x => by
    simp only [g]; rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; field_simp
  simp only [Function.comp, e] at hj
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  have hG0 : 0 ≤ ∫ x in Ioc (0:ℝ) 1, g x := setIntegral_nonneg measurableSet_Ioc fun x _ => hg0 x
  calc (∫ x in Ioc (0:ℝ) 1, g x) ^ (1 / r) = ((∫ x in Ioc (0:ℝ) 1, g x) ^ (p / r)) ^ (1 / p) := by
        rw [← Real.rpow_mul hG0]; congr 1; field_simp
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hG0 _) hj (by positivity)

end spike2

/-- `c₁ = e^{-1}(1 - e^{-1})/√2` -/
noncomputable def c1s : ℝ := Real.exp (-1) * ((1 - Real.exp (-1)) / Real.sqrt 2)

lemma c1s_pos : 0 < c1s := by
  unfold c1s
  have : Real.exp (-1) < 1 := (by have := Real.exp_lt_exp.2 (show (-1:ℝ) < 0 by norm_num); rwa [Real.exp_zero] at this)
  have : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  positivity

section spike3
variable {χ : ℝ → ℝ} {δ' w xs a0 : ℝ}

lemma sqrt2_facts : 0 < Real.sqrt 2 ∧ Real.sqrt 2 ^ 2 = 2 ∧ 1 ≤ Real.sqrt 2 :=
  ⟨Real.sqrt_pos.2 two_pos, Real.sq_sqrt two_pos.le, Real.one_le_sqrt.2 one_le_two⟩

/-- the middle range `t_a ≤ p ≤ t_w - 1`: `‖h_w‖_p ≥ c₁ δ' p` -/
lemma hspike_mid (hχ : Continuous χ) (hχ1 : ∀ x, |x - xs| ≤ a0 → χ x = 1) (hw : 0 < w)
    (hδ : 0 ≤ δ') (hxa : 0 ≤ xs) (hxb : xs + a0 ≤ 1) {p : ℝ} (hp : 1 ≤ p)
    (hβ : Real.exp (-p) / Real.sqrt 2 ≤ a0) (hα : w ≤ Real.exp (-(p + 1)) / Real.sqrt 2) :
    c1s * δ' * p ≤ (∫ x in (0:ℝ)..1, |hspike χ δ' w xs x| ^ p) ^ (1 / p) := by
  obtain ⟨hs2, hs2sq, hs21⟩ := sqrt2_facts
  have hp0 : 0 < p := by linarith
  set α := Real.exp (-(p + 1)) / Real.sqrt 2
  set β := Real.exp (-p) / Real.sqrt 2
  have hαβ : α ≤ β := div_le_div_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hs2.le
  have hββ : 2 * β ^ 2 ≤ Real.exp (-(2 * p)) := by
    simp only [β]; rw [div_pow, hs2sq, ← Real.exp_nat_mul]; push_cast
    rw [show (2:ℝ) * -p = -(2 * p) by ring]; field_simp
    all_goals norm_num
  have hb := block_lower hχ hχ1 hw hδ hp0 hp0.le hα hαβ hβ hββ (by positivity) (by linarith)
  have hd : β - α = Real.exp (-p) * ((1 - Real.exp (-1)) / Real.sqrt 2) := by
    simp only [α, β]; rw [show -(p + 1) = -p + -1 by ring, Real.exp_add]; field_simp
  rw [hd] at hb
  have hκ1 : (1 - Real.exp (-1)) / Real.sqrt 2 ≤ 1 := by
    rw [div_le_one hs2]; linarith [Real.exp_pos (-1)]
  have hκ0 : 0 < (1 - Real.exp (-1)) / Real.sqrt 2 := by
    have : Real.exp (-1) < 1 := (by have := Real.exp_lt_exp.2 (show (-1:ℝ) < 0 by norm_num); rwa [Real.exp_zero] at this)
    positivity
  have hip : 0 ≤ 1 / p := by positivity
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hb hip)
  set κ := (1 - Real.exp (-1)) / Real.sqrt 2
  have eA : ((δ' * p) ^ p) ^ (1 / p) = δ' * p := by
    rw [one_div, Real.rpow_rpow_inv (by positivity) hp0.ne']
  have eB : (Real.exp (-p)) ^ (1 / p) = Real.exp (-1) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; field_simp
  rw [Real.mul_rpow (x := (δ' * p) ^ p) (y := Real.exp (-p) * κ) (by positivity) (by positivity),
    Real.mul_rpow (x := Real.exp (-p)) (y := κ) (by positivity) hκ0.le, eA, eB]
  have h3 : κ ≤ κ ^ (1 / p) := by
    conv_lhs => rw [← Real.rpow_one κ]
    exact Real.rpow_le_rpow_of_exponent_ge hκ0 hκ1 (by rw [div_le_one hp0]; exact hp)
  unfold c1s
  have : 0 ≤ δ' * p * Real.exp (-1) := by positivity
  calc Real.exp (-1) * κ * δ' * p = δ' * p * Real.exp (-1) * κ := by ring
    _ ≤ δ' * p * Real.exp (-1) * κ ^ (1 / p) := mul_le_mul_of_nonneg_left h3 this
    _ = δ' * p * (Real.exp (-1) * κ ^ (1 / p)) := by ring

end spike3

/-- the constant `c_χ` of Lemma hsize -/
noncomputable def cchi (a0 : ℝ) : ℝ := min (c1s / 2) (Real.sqrt (a0 / 2))

section spike4
variable {χ : ℝ → ℝ} {δ' w xs a0 : ℝ}

/-- **Lemma hsize** (`L^p` lower bound): for `w ≤ w_χ = a₀e^{-4}` and `2 ≤ p < ∞`,
`‖h_w‖_{L^p} ≥ c_χ δ' min(p, log 1/w)`. -/
theorem hsize_Lp (hχ : Continuous χ) (hχ1 : ∀ x, |x - xs| ≤ a0 → χ x = 1) (ha0 : 0 < a0)
    (ha1 : a0 < 1 / 2) (hxa : 0 ≤ xs) (hxb : xs + a0 ≤ 1) (hw : 0 < w) (hwχ : w ≤ a0 * Real.exp (-4))
    (hδ : 0 ≤ δ') {p : ℝ} (hp : 2 ≤ p) :
    cchi a0 * δ' * min p (Real.log (1 / w)) ≤ (∫ x in (0:ℝ)..1, |hspike χ δ' w xs x| ^ p) ^ (1 / p) := by
  obtain ⟨hs2, hs2sq, hs21⟩ := sqrt2_facts
  have hc : Continuous (hspike χ δ' w xs) := cont_hspike hχ hw
  have he4 : Real.exp (-4) < 1 := by
    have := Real.exp_lt_exp.2 (show (-4:ℝ) < 0 by norm_num); rwa [Real.exp_zero] at this
  have hwa : w < a0 := by nlinarith [Real.exp_pos (-4)]
  have hlogw : Real.log (1 / w) = -Real.log w := by rw [one_div, Real.log_inv]
  -- `log(1/w) ≥ log(1/a₀) + 4 ≥ 4`
  have hL4 : 4 + Real.log (1 / a0) ≤ Real.log (1 / w) := by
    have := Real.log_le_log hw hwχ
    rw [Real.log_mul ha0.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    rw [hlogw, one_div, Real.log_inv]; linarith
  have hla : 0 < Real.log (1 / a0) := Real.log_pos (by rw [lt_div_iff₀ ha0]; linarith)
  have hl2 : Real.log (Real.sqrt 2) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos hs2
    have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left two_pos.le]; norm_num
    linarith
  have hl20 : 0 ≤ Real.log (Real.sqrt 2) := Real.log_nonneg hs21
  set ta := -(Real.log (2 * a0 ^ 2)) / 2
  have hta0 : 0 < ta := by
    have : Real.log (2 * a0 ^ 2) < 0 := Real.log_neg (by positivity) (by nlinarith)
    simp only [ta]; linarith
  have hc1 : 0 < c1s := c1s_pos
  have hmin0 : 0 ≤ min p (Real.log (1 / w)) := le_min (by linarith) (by linarith)
  by_cases hβ : Real.exp (-p) / Real.sqrt 2 ≤ a0
  · by_cases hα : w ≤ Real.exp (-(p + 1)) / Real.sqrt 2
    · -- middle range
      have := hspike_mid hχ hχ1 hw hδ hxa hxb (by linarith) hβ hα
      have h1 : cchi a0 ≤ c1s / 2 := min_le_left _ _
      have h2 : min p (Real.log (1 / w)) ≤ p := min_le_left _ _
      have h3 : cchi a0 * δ' * min p (Real.log (1 / w)) ≤ (c1s / 2) * δ' * p :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 hδ) h2 hmin0 (by positivity)
      have h4 : (c1s / 2) * δ' * p ≤ c1s * δ' * p := by
        nlinarith [mul_nonneg hc1.le (mul_nonneg hδ (by linarith : (0:ℝ) ≤ p))]
      linarith
    · -- `p > t_w - 1`: compare with `r = log(1/(√2 w)) - 1`
      push Not at hα
      set r := -Real.log (Real.sqrt 2 * w) - 1
      have hlr : Real.log (Real.sqrt 2 * w) = Real.log (Real.sqrt 2) + Real.log w :=
        Real.log_mul hs2.ne' hw.ne'
      have hr2 : 2 ≤ r := by simp only [r]; rw [hlr]; linarith
      have hrhalf : Real.log (1 / w) / 2 ≤ r := by simp only [r]; rw [hlr]; linarith
      have hαr : w ≤ Real.exp (-(r + 1)) / Real.sqrt 2 := by
        simp only [r]; rw [show -(-Real.log (Real.sqrt 2 * w) - 1 + 1) = Real.log (Real.sqrt 2 * w) by ring,
          Real.exp_log (by positivity)]
        field_simp; exact le_rfl
      have hβr : Real.exp (-r) / Real.sqrt 2 ≤ a0 := by
        simp only [r]
        rw [show -(-Real.log (Real.sqrt 2 * w) - 1) = Real.log (Real.sqrt 2 * w) + 1 by ring,
          Real.exp_add, Real.exp_log (by positivity)]
        have he1 : Real.exp 1 ≤ Real.exp 4 := Real.exp_le_exp.2 (by norm_num)
        have h4 : Real.exp (-4) * Real.exp 4 = 1 := by rw [← Real.exp_add]; simp
        rw [div_le_iff₀ hs2]
        have : w * Real.exp 1 ≤ a0 := by
          calc w * Real.exp 1 ≤ a0 * Real.exp (-4) * Real.exp 4 :=
                mul_le_mul hwχ he1 (Real.exp_pos _).le (by positivity)
            _ = a0 := by rw [mul_assoc, h4, mul_one]
        nlinarith [Real.exp_pos 1]
      have hrp : r ≤ p := by
        have h := Real.log_lt_log (by positivity) (show Real.exp (-(p + 1)) < Real.sqrt 2 * w by
          rw [div_lt_iff₀ hs2] at hα; linarith)
        rw [Real.log_exp] at h
        simp only [r]; linarith
      have hmid := hspike_mid hχ hχ1 hw hδ hxa hxb (by linarith) hβr hαr
      have hmono := Lp_mono hc (by linarith : (1:ℝ) ≤ r) hrp
      have h1 : cchi a0 ≤ c1s / 2 := min_le_left _ _
      have h2 : min p (Real.log (1 / w)) ≤ Real.log (1 / w) := min_le_right _ _
      have hc0 : 0 ≤ cchi a0 := le_min (by positivity) (by positivity)
      calc cchi a0 * δ' * min p (Real.log (1 / w)) ≤ (c1s / 2) * δ' * Real.log (1 / w) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1 hδ) h2 hmin0 (by positivity)
        _ ≤ c1s * δ' * r := by
            have := mul_le_mul_of_nonneg_left hrhalf (mul_nonneg hc1.le hδ); nlinarith
        _ ≤ _ := hmid.trans hmono
  · -- `p < t_a`: compare with `L²`
    push Not at hβ
    have hpta : p < ta := by
      have h := Real.log_lt_log (by positivity) (show 2 * a0 ^ 2 < Real.exp (-(2 * p)) by
        have : a0 * Real.sqrt 2 < Real.exp (-p) := by rwa [lt_div_iff₀ hs2] at hβ
        have h3 : (a0 * Real.sqrt 2) ^ 2 < Real.exp (-p) ^ 2 := pow_lt_pow_left₀ this (by positivity) two_ne_zero
        rw [mul_pow, hs2sq, ← Real.exp_nat_mul] at h3; push_cast at h3
        rw [show (2:ℝ) * -p = -(2 * p) by ring] at h3; linarith)
      rw [Real.log_exp] at h
      simp only [ta]; linarith
    have hblk := block_lower hχ hχ1 hw hδ (p := 2) (s := ta) (u := w) (v := a0) two_pos hta0.le le_rfl
      hwa.le le_rfl (by simp only [ta]; rw [show -(2 * (-Real.log (2 * a0 ^ 2) / 2)) = Real.log (2 * a0 ^ 2)
        by ring, Real.exp_log (by positivity)]) (by linarith) hxb
    have hmono := Lp_mono hc one_le_two hp
    have h5 : Real.exp (-4) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith [Real.add_one_le_exp (4:ℝ)])
    have hw2 : a0 / 2 ≤ a0 - w := by nlinarith [Real.exp_pos (-4)]
    have hL2 : δ' * ta * Real.sqrt (a0 / 2) ≤ (∫ x in (0:ℝ)..1, |hspike χ δ' w xs x| ^ (2:ℝ)) ^ (1 / (2:ℝ)) := by
      have h3 : (δ' * ta) ^ (2:ℝ) * (a0 / 2) ≤ ∫ x in (0:ℝ)..1, |hspike χ δ' w xs x| ^ (2:ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left hw2 (by positivity)) hblk
      have h4 := Real.rpow_le_rpow (by positivity) h3 (by norm_num : (0:ℝ) ≤ 1 / 2)
      have e5 : ((δ' * ta) ^ (2:ℝ)) ^ (1 / (2:ℝ)) = δ' * ta := by
        rw [one_div, Real.rpow_rpow_inv (by positivity) two_ne_zero]
      have e6 : (a0 / 2) ^ (1 / (2:ℝ)) = Real.sqrt (a0 / 2) := (Real.sqrt_eq_rpow _).symm
      rw [Real.mul_rpow (by positivity) (by positivity), e5, e6] at h4
      exact h4
    have h1 : cchi a0 ≤ Real.sqrt (a0 / 2) := min_le_right _ _
    have h2 : min p (Real.log (1 / w)) ≤ p := min_le_left _ _
    calc cchi a0 * δ' * min p (Real.log (1 / w)) ≤ Real.sqrt (a0 / 2) * δ' * p :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 hδ) h2 hmin0 (by positivity)
      _ ≤ Real.sqrt (a0 / 2) * δ' * ta :=
          mul_le_mul_of_nonneg_left hpta.le (by positivity)
      _ = δ' * ta * Real.sqrt (a0 / 2) := by ring
      _ ≤ _ := hL2.trans hmono

end spike4

/-- `L_w(y) ≥ log|y|` -/
lemma Lw_ge_log {w y : ℝ} (hw : 0 < w) (hy : y ≠ 0) : Real.log y ≤ Lw w y := by
  unfold Lw
  have h1 : Real.log (y ^ 2) ≤ Real.log (y ^ 2 + w ^ 2) :=
    Real.log_le_log (by positivity) (by nlinarith [sq_nonneg w])
  rw [Real.log_pow] at h1; push_cast at h1; linarith

/-- **Lemma hsize** (`L¹` bound): `‖h_w‖_{L¹(0,1)} ≤ 4δ'` -/
theorem hsize_L1 {χ : ℝ → ℝ} {δ' w xs : ℝ} (hχ : Continuous χ) (hχ0 : ∀ x, 0 ≤ χ x)
    (hχ1 : ∀ x, χ x ≤ 1) (hw : 0 < w) (hw2 : w ≤ 1 / 2) (hδ : 0 ≤ δ') (hx0 : 0 ≤ xs) (hx1 : xs ≤ 1) :
    ∫ x in (0:ℝ)..1, |hspike χ δ' w xs x| ≤ 4 * δ' := by
  have hc : Continuous fun x => |hspike χ δ' w xs x| := (cont_hspike hχ hw).abs
  have hl54 : Real.log (5 / 4) / 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 5 / 4 by norm_num); linarith
  have hli : IntervalIntegrable (fun x => Real.log (x - xs)) volume 0 1 := by
    have := (intervalIntegral.intervalIntegrable_log' (a := 0 - xs) (b := 1 - xs)).comp_sub_right xs
    simpa only [sub_add_cancel] using this
  have hgi : IntervalIntegrable (fun x => δ' * (1 - Real.log (x - xs))) volume 0 1 :=
    (intervalIntegrable_const.sub hli).const_mul δ'
  have h1 : ∫ x in (0:ℝ)..1, |hspike χ δ' w xs x| ≤ ∫ x in (0:ℝ)..1, δ' * (1 - Real.log (x - xs)) := by
    refine intervalIntegral.integral_mono_ae_restrict zero_le_one (hc.intervalIntegrable _ _) hgi ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      (Set.countable_singleton xs).ae_notMem (volume.restrict (Icc (0:ℝ) 1))] with x hxI hx
    have hy : x - xs ≠ 0 := sub_ne_zero.2 hx
    have hyabs : |x - xs| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hxI.1, hxI.2]
    have hlog0 : Real.log (x - xs) ≤ 0 := by
      rw [← Real.log_abs]; exact Real.log_nonpos (abs_nonneg _) hyabs
    have hL1 := Lw_ge_log hw hy
    have hL2 := Lw_upper hw hw2 hyabs
    unfold hspike
    rw [abs_mul, abs_mul, abs_of_nonneg hδ, abs_of_nonneg (hχ0 x)]
    have habs : |Lw w (x - xs)| ≤ 1 - Real.log (x - xs) := by rw [abs_le]; constructor <;> linarith
    calc δ' * χ x * |Lw w (x - xs)| ≤ δ' * 1 * (1 - Real.log (x - xs)) := by
          gcongr; exact hχ1 x
      _ = _ := by ring
  refine h1.trans ?_
  rw [intervalIntegral.integral_const_mul]
  have h2 : ∫ x in (0:ℝ)..1, (1 - Real.log (x - xs)) ≤ 4 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hli,
      intervalIntegral.integral_comp_sub_right (fun x => Real.log x) xs, integral_log]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    -- `(1-xs)log(1-xs) + xs log xs ≥ -2`
    have xlogx : ∀ t : ℝ, 0 ≤ t → -1 ≤ t * Real.log t := fun t ht => by
      rcases eq_or_lt_of_le ht with h | h
      · rw [← h]; simp
      · have h1 := Real.one_sub_inv_le_log_of_pos h
        have h2 : t * (1 - t⁻¹) = t - 1 := by field_simp
        nlinarith
    have ha := xlogx (1 - xs) (by linarith)
    have hb : (0 - xs) * Real.log (0 - xs) ≤ 1 := by
      rw [zero_sub, Real.log_neg_eq_log]
      have := xlogx xs hx0; linarith
    linarith
  nlinarith

end PaperVerify.Bao
