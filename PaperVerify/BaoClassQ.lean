import PaperVerify.BaoAsym
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Bao paper, §3.4: the admissible class `Q` and `q̃ = q₁ + h_w ∈ Q`

* `|L_w^{(j)}(y)| ≤ (j-1)! w^{-j}` (`L_w^{(j)} = (-1)^{j-1}(j-1)! Re (y+iw)^{-j}`);
* `|h_w^{(j)}| ≤ C_χ δ' w^{-(m+1)}` for `j ≤ m+1` (Leibniz);
* with `w = (2C_χδ'/M)^{1/(m+1)}`, `q̃ = q₁ + h_w ∈ Q` (Theorem Linf).
-/

open MeasureTheory Set Filter Topology Complex intervalIntegral
open scoped Real Nat

namespace PaperVerify.Bao

/-- `κ^{(n)}(y) = Re((-1)^n n! (y+iw)^{-(n+1)})` -/
lemma iteratedDeriv_kap {w : ℝ} (hw : 0 < w) (n : ℕ) :
    iteratedDeriv n (kap w) = fun y : ℝ => (((-1) ^ n * (n ! : ℂ)) * ((y : ℂ) + I * w) ^ (-((n:ℤ) + 1))).re := by
  have hz : ∀ y : ℝ, (y : ℂ) + I * w ≠ 0 := fun y h => by
    have := congrArg Complex.im h; simp at this; linarith
  induction n with
  | zero =>
    funext y
    simp only [iteratedDeriv_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, CharP.cast_eq_zero,
      zero_add, zpow_neg, zpow_one]
    rw [Complex.inv_re, Complex.normSq_apply]
    simp [kap]; ring
  | succ n ih =>
    funext y
    rw [iteratedDeriv_succ, ih]
    set c : ℂ := (-1) ^ n * (n ! : ℂ)
    have hF : HasDerivAt (fun y : ℝ => c * ((y : ℂ) + I * w) ^ (-((n:ℤ) + 1)))
        (c * ((((-((n:ℤ) + 1)) : ℤ) : ℂ) * ((y : ℂ) + I * w) ^ (-((n:ℤ) + 1) - 1))) y := by
      have h1 := hasDerivAt_zpow (-((n:ℤ) + 1)) ((y : ℂ) + I * w) (Or.inl (hz y))
      have h2 : HasDerivAt (fun z : ℂ => (z + I * w) ^ (-((n:ℤ) + 1)))
          ((((-((n:ℤ) + 1)) : ℤ) : ℂ) * ((y : ℂ) + I * w) ^ (-((n:ℤ) + 1) - 1)) ((y : ℂ)) :=
        HasDerivAt.comp_add_const (y : ℂ) (I * w) h1
      exact (h2.comp_ofReal).const_mul c
    have hR : HasDerivAt (fun y : ℝ => (c * ((y : ℂ) + I * w) ^ (-((n:ℤ) + 1))).re)
        (c * ((((-((n:ℤ) + 1)) : ℤ) : ℂ) * ((y : ℂ) + I * w) ^ (-((n:ℤ) + 1) - 1))).re y :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hF
    rw [hR.deriv]
    congr 1
    simp only [c]
    rw [show -((n:ℤ) + 1) - 1 = -(((n + 1 : ℕ) : ℤ) + 1) by push_cast; ring]
    push_cast [Nat.factorial_succ]
    ring

/-- `|κ^{(n)}| ≤ n! w^{-(n+1)}` -/
lemma abs_iteratedDeriv_kap_le {w : ℝ} (hw : 0 < w) (n : ℕ) (y : ℝ) :
    |iteratedDeriv n (kap w) y| ≤ n ! / w ^ (n + 1) := by
  rw [iteratedDeriv_kap hw n]
  refine (Complex.abs_re_le_norm _).trans ?_
  have hz : w ≤ ‖(y : ℂ) + I * w‖ := by
    have := Complex.abs_im_le_norm ((y : ℂ) + I * w)
    simp at this; rwa [abs_of_pos hw] at this
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast,
    norm_zpow, zpow_neg, ← zpow_natCast]
  rw [div_eq_mul_inv]
  gcongr
  rw [show ((n:ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast]
  exact pow_le_pow_left₀ hw.le hz _

/-- `|L_w^{(j)}| ≤ (j-1)! w^{-j}` for `j ≥ 1` -/
lemma abs_iteratedDeriv_Lw_le {w : ℝ} (hw : 0 < w) (n : ℕ) (y : ℝ) :
    |iteratedDeriv (n + 1) (Lw w) y| ≤ n ! / w ^ (n + 1) := by
  have hd : deriv (Lw w) = kap w := funext fun y => (hasDerivAt_Lw hw y).deriv
  rw [iteratedDeriv_succ', hd]
  exact abs_iteratedDeriv_kap_le hw n y

lemma contDiff_Lw {w : ℝ} (hw : 0 < w) (N : ℕ) : ContDiff ℝ N (Lw w) := by
  unfold Lw
  exact (((contDiff_id.pow 2).add contDiff_const).log fun y =>
    (add_pos_of_nonneg_of_pos (sq_nonneg y) (pow_pos hw 2)).ne').div_const 2

/-- the constant `C_χ` of the `C^{m+1}` bound -/
noncomputable def Cchi (m : ℕ) (Kχ : ℝ) : ℝ := 2 ^ (m + 1) * (2 * ((m + 1)! : ℝ)) * Kχ

/-- **Lemma hsize** (`C^{m+1}` bound): `|h_w^{(j)}| ≤ C_χ δ' w^{-(m+1)}` for `j ≤ m+1` -/
theorem hspike_Cm {χ : ℝ → ℝ} {δ' w xs Kχ : ℝ} {m : ℕ} (hχ : ContDiff ℝ (m + 1 : ℕ) χ)
    (hχb : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i χ x| ≤ Kχ)
    (hχs : ∀ i ≤ m + 1, ∀ x, x ∉ Icc (0:ℝ) 1 → iteratedDeriv i χ x = 0)
    (hw : 0 < w) (hw2 : w ≤ 1 / 2) (hδ : 0 ≤ δ') (hx0 : 0 ≤ xs) (hx1 : xs ≤ 1)
    {j : ℕ} (hj : j ≤ m + 1) (x : ℝ) :
    |iteratedDeriv j (hspike χ δ' w xs) x| ≤ Cchi m Kχ * δ' / w ^ (m + 1) := by
  have hK : 0 ≤ Kχ := (abs_nonneg _).trans (hχb 0 (Nat.zero_le _) 0)
  have hw1 : w ≤ 1 := by linarith
  set T := 2 * ((m + 1)! : ℝ) / w ^ (m + 1)
  have hT0 : 0 ≤ T := by positivity
  have hL : ContDiff ℝ (m + 1 : ℕ) fun y => Lw w (y - xs) :=
    (contDiff_Lw hw (m + 1)).comp (contDiff_id.sub contDiff_const)
  have hfun : hspike χ δ' w xs = fun y => δ' * (χ y * Lw w (y - xs)) := by
    funext y; unfold hspike; ring
  rw [hfun, iteratedDeriv_const_mul δ' ((hχ.mul hL).contDiffAt.of_le (by exact_mod_cast hj)),
    abs_mul, abs_of_nonneg hδ]
  -- Leibniz
  have hlb := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) hχ hL x (n := j) (by exact_mod_cast hj)
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hlb
  simp only [iteratedDeriv_comp_sub_const] at hlb
  -- each term
  have hterm : ∀ i ∈ Finset.range (j + 1), ((j.choose i : ℕ) : ℝ) * |iteratedDeriv i χ x| *
      |iteratedDeriv (j - i) (Lw w) (x - xs)| ≤ ((j.choose i : ℕ) : ℝ) * (Kχ * T) := by
    intro i hi
    have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · refine mul_le_mul (hχb i (hij.trans hj) x) ?_ (abs_nonneg _) hK
      rcases Nat.eq_zero_or_pos (j - i) with h0 | hpos
      · rw [h0, iteratedDeriv_zero]
        have hy : |x - xs| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
        have h1 := Lw_lower (y := x - xs) hw
        have h2 := Lw_upper hw hw2 hy
        have hl54 : Real.log (5 / 4) / 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 5 / 4 by norm_num); linarith
        have hlw : -Real.log w ≤ 1 / w := by
          have := Real.log_le_sub_one_of_pos (inv_pos.2 hw)
          rw [Real.log_inv] at this; rw [one_div]; linarith
        have hwp : 1 / w ≤ 1 / w ^ (m + 1) := by
          apply one_div_le_one_div_of_le (by positivity)
          calc w ^ (m + 1) ≤ w ^ 1 := pow_le_pow_of_le_one hw.le hw1 (by omega)
            _ = w := pow_one w
        have h1w : 1 ≤ 1 / w ^ (m + 1) := by
          rw [le_div_iff₀ (by positivity), one_mul]; exact pow_le_one₀ hw.le hw1
        have hfac : (1:ℝ) ≤ ((m + 1)! : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
        have : |Lw w (x - xs)| ≤ 2 / w ^ (m + 1) := by
          rw [abs_le]; constructor
          · have : 1 / w ^ (m + 1) ≤ 2 / w ^ (m + 1) := by
              apply div_le_div_of_nonneg_right (by norm_num) (by positivity)
            have e : 2 / w ^ (m + 1) = 1 / w ^ (m + 1) + 1 / w ^ (m + 1) := by ring
            linarith
          · have e : 2 / w ^ (m + 1) = 1 / w ^ (m + 1) + 1 / w ^ (m + 1) := by ring
            linarith
        calc |Lw w (x - xs)| ≤ 2 / w ^ (m + 1) := this
          _ ≤ T := by
            simp only [T]; rw [mul_div_assoc]
            have h3 : 1 / w ^ (m + 1) ≤ ((m + 1)! : ℝ) / w ^ (m + 1) :=
              div_le_div_of_nonneg_right hfac (by positivity)
            have e : 2 / w ^ (m + 1) = 2 * (1 / w ^ (m + 1)) := by ring
            linarith
      · obtain ⟨r, hr⟩ : ∃ r, j - i = r + 1 := ⟨j - i - 1, by omega⟩
        rw [hr]
        refine (abs_iteratedDeriv_Lw_le hw r (x - xs)).trans ?_
        have hr1 : r + 1 ≤ m + 1 := by omega
        have hf : ((r ! : ℕ) : ℝ) ≤ 2 * ((m + 1)! : ℝ) := by
          have : r ! ≤ (m + 1)! := Nat.factorial_le (by omega)
          have h' : ((r ! : ℕ) : ℝ) ≤ ((m + 1)! : ℝ) := by exact_mod_cast this
          have : (0:ℝ) ≤ ((m + 1)! : ℝ) := by positivity
          linarith
        have hwp : w ^ (m + 1) ≤ w ^ (r + 1) := pow_le_pow_of_le_one hw.le hw1 hr1
        exact div_le_div₀ (by positivity) hf (by positivity) hwp
    · rw [hχs i (hij.trans hj) x hx, abs_zero, zero_mul]; positivity
  have hsum : ∑ i ∈ Finset.range (j + 1), ((j.choose i : ℕ) : ℝ) * (Kχ * T) = 2 ^ j * (Kχ * T) := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
  have h2 : (2:ℝ) ^ j ≤ 2 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) hj
  calc δ' * |iteratedDeriv j (fun y => χ y * Lw w (y - xs)) x|
      ≤ δ' * (2 ^ j * (Kχ * T)) :=
        mul_le_mul_of_nonneg_left (hlb.trans ((Finset.sum_le_sum hterm).trans (le_of_eq hsum))) hδ
    _ ≤ δ' * (2 ^ (m + 1) * (Kχ * T)) := by gcongr
    _ = Cchi m Kχ * δ' / w ^ (m + 1) := by simp only [T, Cchi]; field_simp

/-- the admissible class `Q(n₀, m, M)` (the `C^{m+1}` norm taken as the largest sup norm of the
derivatives of order `≤ m+1`) -/
def InQ (n0 Mq : ℝ) (m : ℕ) (q0 q : ℝ → ℝ) : Prop :=
  ContDiff ℝ (m + 1 : ℕ) q ∧ (∀ x, x ∉ Icc (0:ℝ) 1 → q x = 0) ∧
    (∀ j ≤ m + 1, ∀ x, |iteratedDeriv j (fun y => q y - q0 y) x| ≤ Mq) ∧ ∀ x, n0 ≤ 1 + q x

/-- `q̃ = q₁ + h_w ∈ Q` when `q₁` is an interior point (eq:interior), `‖h_w‖_{C^{m+1}} ≤ M/2`,
`‖h_w‖_∞ ≤ c₀` and `χ` vanishes outside `[0,1]` -/
theorem mem_Q {n0 Mq c0 : ℝ} {m : ℕ} {q0 q1 h : ℝ → ℝ} (hq0 : ContDiff ℝ (m + 1 : ℕ) q0)
    (hq1 : ContDiff ℝ (m + 1 : ℕ) q1) (hq1s : ∀ x, x ∉ Icc (0:ℝ) 1 → q1 x = 0)
    (hq1M : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j (fun y => q1 y - q0 y) x| ≤ Mq / 2)
    (hq1n : ∀ x, n0 + c0 ≤ 1 + q1 x)
    (hh : ContDiff ℝ (m + 1 : ℕ) h) (hhs : ∀ x, x ∉ Icc (0:ℝ) 1 → h x = 0)
    (hhM : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j h x| ≤ Mq / 2) (hh0 : ∀ x, |h x| ≤ c0) :
    InQ n0 Mq m q0 (fun x => q1 x + h x) := by
  refine ⟨hq1.add hh, fun x hx => by simp [hq1s x hx, hhs x hx], fun j hj x => ?_, fun x => ?_⟩
  · have e : (fun y => q1 y + h y - q0 y) = (fun y => q1 y - q0 y) + h := by funext y; simp; ring
    rw [e, iteratedDeriv_add (((hq1.sub hq0).contDiffAt).of_le (by exact_mod_cast hj))
      (hh.contDiffAt.of_le (by exact_mod_cast hj))]
    have := hq1M j hj x; have := hhM j hj x
    refine (abs_add_le _ _).trans ?_
    linarith
  · have := hq1n x; have := (abs_le.1 (hh0 x)).1
    linarith

lemma contDiff_hspike {χ : ℝ → ℝ} {δ' w xs : ℝ} {N : ℕ} (hχ : ContDiff ℝ N χ) (hw : 0 < w) :
    ContDiff ℝ N (hspike χ δ' w xs) :=
  (contDiff_const.mul hχ).mul ((contDiff_Lw hw N).comp (contDiff_id.sub contDiff_const))

/-- with `w = (Kδ')^{1/(m+1)}`, `K = 2C_χ/M`: `C_χ δ' w^{-(m+1)} = M/2` -/
lemma wch_pow {K Cs δ : ℝ} {m : ℕ} (hK : 0 < K) (hCs : 0 < Cs) (hδ : 0 < δ) :
    wch K Cs δ m ^ (m + 1) = K * (δ / Cs) := by
  unfold wch
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  push_cast
  rw [one_div_mul_cancel (by positivity), Real.rpow_one]

/-- **Theorem Linf with admissibility**: for `δ` satisfying the explicit smallness conditions,
`q̃ = q₁ + h_w ∈ Q`, `w = (2C_χδ'/M)^{1/(m+1)}`, `δ' = δ/C_*`, and `‖q̃ - q₁‖_{L^p} ≥ cδ min(p, log 1/δ)` -/
theorem thm_Linf_Q {χ : ℝ → ℝ} {xs a0 Cs δ p Kχ n0 Mq c0 : ℝ} {m : ℕ} {q0 q1 : ℝ → ℝ}
    (hχ : ContDiff ℝ (m + 1 : ℕ) χ) (hχ1 : ∀ x, |x - xs| ≤ a0 → χ x = 1)
    (hχb : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i χ x| ≤ Kχ)
    (hχs : ∀ i ≤ m + 1, ∀ x, x ∉ Icc (0:ℝ) 1 → iteratedDeriv i χ x = 0)
    (hχ0 : ∀ x, 0 ≤ χ x) (hχle : ∀ x, χ x ≤ 1) (hKχ : 0 < Kχ) (hMq : 0 < Mq)
    (ha0 : 0 < a0) (ha1 : a0 < 1 / 2) (hxa : 0 ≤ xs - a0) (hxb : xs + a0 ≤ 1) (hCs : 1 ≤ Cs) (hδ : 0 < δ)
    (hs1 : (2 * Cchi m Kχ / Mq) ^ 2 * (δ / Cs) ≤ 1)
    (hs2 : 2 * Cchi m Kχ / Mq * (δ / Cs) ≤ (a0 * Real.exp (-4)) ^ ((m:ℝ) + 1))
    (hs3 : δ / Cs * (Real.log (1 / wch (2 * Cchi m Kχ / Mq) Cs δ m) + Real.log (5 / 4) / 2) ≤ c0)
    (hq0 : ContDiff ℝ (m + 1 : ℕ) q0) (hq1 : ContDiff ℝ (m + 1 : ℕ) q1)
    (hq1s : ∀ x, x ∉ Icc (0:ℝ) 1 → q1 x = 0)
    (hq1M : ∀ j ≤ m + 1, ∀ x, |iteratedDeriv j (fun y => q1 y - q0 y) x| ≤ Mq / 2)
    (hq1n : ∀ x, n0 + c0 ≤ 1 + q1 x) (hp : 2 ≤ p) :
    InQ n0 Mq m q0 (fun x => q1 x + hspike χ (δ / Cs) (wch (2 * Cchi m Kχ / Mq) Cs δ m) xs x) ∧
    cchi a0 / (2 * ((m:ℝ) + 1) * Cs) * δ * min p (Real.log (1 / δ)) ≤
      (∫ x in (0:ℝ)..1, |hspike χ (δ / Cs) (wch (2 * Cchi m Kχ / Mq) Cs δ m) xs x| ^ p) ^ (1 / p) := by
  set K := 2 * Cchi m Kχ / Mq
  have hCchi : 0 < Cchi m Kχ := by unfold Cchi; positivity
  have hK : 0 < K := by positivity
  have hd : 0 < δ / Cs := by positivity
  set w := wch K Cs δ m
  have hw : 0 < w := Real.rpow_pos_of_pos (by positivity) _
  have hwχ : w ≤ a0 * Real.exp (-4) := by
    have := Real.rpow_le_rpow (by positivity) hs2 (by positivity : (0:ℝ) ≤ 1 / ((m:ℝ) + 1))
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel (by positivity), Real.rpow_one] at this
  have he4 : Real.exp (-4) ≤ 1 := by
    have := Real.exp_le_exp.2 (show (-4:ℝ) ≤ 0 by norm_num); rwa [Real.exp_zero] at this
  have hw2 : w ≤ 1 / 2 := by nlinarith [Real.exp_pos (-4)]
  refine ⟨mem_Q hq0 hq1 hq1s hq1M hq1n (contDiff_hspike hχ hw) (fun x hx => ?_) (fun j hj x => ?_)
    (fun x => ?_), thm_Linf hχ.continuous hχ1 ha0 ha1 hxa hxb hK hCs hδ hs1
      hs2 hp⟩
  · have : χ x = 0 := by have := hχs 0 (Nat.zero_le _) x hx; simpa using this
    simp [hspike, this]
  · refine (hspike_Cm hχ hχb hχs hw hw2 hd.le (by linarith) (by linarith) hj x).trans (le_of_eq ?_)
    rw [wch_pow hK (by linarith) hδ]
    simp only [K]; field_simp
  · by_cases hx : x ∈ Icc (0:ℝ) 1
    · exact (hspike_sup hχ0 hχle hw hw2 hd.le (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2])).trans hs3
    · have : χ x = 0 := by have := hχs 0 (Nat.zero_le _) x hx; simpa using this
      simp only [hspike, this, mul_zero, zero_mul, abs_zero]
      have hl1 : 0 ≤ Real.log (1 / w) := Real.log_nonneg (by rw [le_div_iff₀ hw]; linarith)
      have hl2 : 0 ≤ Real.log (5 / 4) := Real.log_nonneg (by norm_num)
      exact le_trans (by positivity) hs3

/-- the smallness conditions of `thm_Linf_Q` hold for all `δ ∈ (0, δ̄)` -/
theorem exists_delta_bar {K Cs a0 c0 : ℝ} {m : ℕ} (hK : 0 < K) (hCs : 1 ≤ Cs) (ha0 : 0 < a0) (hc0 : 0 < c0) :
    ∃ δb > 0, ∀ δ, 0 < δ → δ < δb →
      K ^ 2 * (δ / Cs) ≤ 1 ∧ K * (δ / Cs) ≤ (a0 * Real.exp (-4)) ^ ((m:ℝ) + 1) ∧
      δ / Cs * (Real.log (1 / wch K Cs δ m) + Real.log (5 / 4) / 2) ≤ c0 := by
  have hm : (0:ℝ) < (m:ℝ) + 1 := by positivity
  have hCs0 : 0 < Cs := by linarith
  set c := Real.log (5 / 4) / 2
  have hc : 0 < c := by have := Real.log_pos (show (1:ℝ) < 5 / 4 by norm_num); positivity
  set A := a0 * Real.exp (-4)
  have hA : 0 < A := by positivity
  set η := ((m:ℝ) + 1) * K * c0 / 2
  have hη : 0 < η := by positivity
  obtain ⟨ε, hε, hεb⟩ := Metric.continuousAt_iff.1 (Real.continuous_mul_log.continuousAt (x := 0)) η hη
  refine ⟨min (min (Cs / K ^ 2) (A ^ ((m:ℝ) + 1) * Cs / K)) (min (ε * Cs / K) (c0 * Cs / (2 * c))),
    by positivity, fun δ hδ hδb => ?_⟩
  have h1 : δ < Cs / K ^ 2 := lt_of_lt_of_le hδb (le_trans (min_le_left _ _) (min_le_left _ _))
  have h2 : δ < A ^ ((m:ℝ) + 1) * Cs / K := lt_of_lt_of_le hδb (le_trans (min_le_left _ _) (min_le_right _ _))
  have h3 : δ < ε * Cs / K := lt_of_lt_of_le hδb (le_trans (min_le_right _ _) (min_le_left _ _))
  have h4 : δ < c0 * Cs / (2 * c) := lt_of_lt_of_le hδb (le_trans (min_le_right _ _) (min_le_right _ _))
  set t := K * (δ / Cs)
  have ht : 0 < t := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)] at h1
    rw [mul_div_assoc', div_le_one hCs0]; linarith
  · rw [lt_div_iff₀ hK] at h2
    simp only [t]; rw [mul_div_assoc', div_le_iff₀ hCs0]; linarith
  · have hlog : Real.log (1 / wch K Cs δ m) = -(1 / ((m:ℝ) + 1)) * Real.log t := by
      unfold wch; rw [one_div (_ ^ _), Real.log_inv, Real.log_rpow ht]; ring
    have htε : dist t 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht]
      simp only [t]; rw [lt_div_iff₀ hK] at h3; rw [mul_div_assoc', div_lt_iff₀ hCs0]; linarith
    have hb := hεb htε
    simp only [zero_mul, Real.log_zero, Real.dist_eq, sub_zero] at hb
    have hb' : -(t * Real.log t) ≤ η := by have := neg_abs_le (t * Real.log t); linarith [(abs_lt.1 hb).1]
    have e1 : δ / Cs * (-(1 / ((m:ℝ) + 1)) * Real.log t) = (1 / (((m:ℝ) + 1) * K)) * (-(t * Real.log t)) := by
      simp only [t]; field_simp
    have h5 : δ / Cs * c ≤ c0 / 2 := by
      rw [lt_div_iff₀ (by positivity)] at h4
      rw [div_mul_eq_mul_div, div_le_iff₀ hCs0]; linarith
    rw [hlog, mul_add, e1]
    have : 1 / (((m:ℝ) + 1) * K) * (-(t * Real.log t)) ≤ 1 / (((m:ℝ) + 1) * K) * η :=
      mul_le_mul_of_nonneg_left hb' (by positivity)
    have e2 : 1 / (((m:ℝ) + 1) * K) * η = c0 / 2 := by simp only [η]; field_simp
    linarith

end PaperVerify.Bao
