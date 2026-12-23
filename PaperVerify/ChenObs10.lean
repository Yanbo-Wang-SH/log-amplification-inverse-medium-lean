import PaperVerify.ChenObs9

/-!
# Proposition 2.4 (Chen): the truncated observable problem is close to the exact one

If `a ≥ a₀(μ,Q,K,m)` and `(p^{(a)}_±, q_a)` solves the truncated problem with
the exact Dirichlet data `d(k) = p₊(0,k)` for `|k| ≤ a`, then
`|q_a - q| ≤ c a^{1-m}`, `|p^{(a)}_± - p_±| ≤ c a^{1-m}` on `[0,1] × [-a,a]`.
The proof is a continuity (first hitting time) argument built on `boot_step`.
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory
open PaperVerify.RLM PaperVerify.Bao
open scoped ComplexConjugate Real

namespace PaperVerify.Chen

namespace Obs

variable {a : ℝ} (T : TS a) {M : Med} {μ Q : ℝ} (hZ : M.InZ μ Q)
  {K : ℝ} {m : ℕ} (hq : ContDiff ℝ (m + 1) M.q) (hK : ∀ i ≤ m + 1, ∀ x, |iteratedDeriv i M.q x| ≤ K)
include hZ hq hK

theorem prop24_aux (hm : 4 ≤ m) (ha : a0 μ Q K m ≤ a) (hd : ∀ k, |k| ≤ a → T.d k = pz M.q k 0) :
    ∀ t ∈ Icc (0:ℝ) 1, |hh T M t| ≤ cH μ Q K m / a ^ (m - 1) ∧
      |dh T M t| ≤ cH' μ Q K m / a ^ (m - 1) ∧ ∀ k ∈ Icc (-a) a,
      ‖epE T (M := M) k t‖ ≤ cD μ Q K m / 2 / a ^ (m - 1) ∧
      ‖emE T (M := M) k t‖ ≤ cD μ Q K m / 2 / a ^ (m - 1) := by
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha
  set s := a ^ (m - 1) with hs_def
  have hspos : 0 < s := by positivity
  set η := cD μ Q K m / s with hη
  have hηp : 0 < η := by rw [hη]; unfold cD; positivity
  have hη2 : cD μ Q K m / 2 / s = η / 2 := by rw [hη]; ring
  have cE := cont_epE T hZ
  have cM := cont_emE T hZ
  set B1 : Set ℝ := Icc 0 1 ∩ (fun t => |ell T M t|) ⁻¹' Ici 1 with hB1
  set C : Set (ℝ × ℝ) := (Icc (-a) a ×ˢ Icc 0 1) ∩
    {p | η ≤ ‖epE T (M := M) p.1 p.2‖ ∨ η ≤ ‖emE T (M := M) p.1 p.2‖} with hC
  set Bad := B1 ∪ Prod.snd '' C with hBad
  have hB1c : IsClosed B1 :=
    ((cont_ell T M hZ).abs).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hCc : IsCompact C :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      ((isClosed_le continuous_const cE.norm).union (isClosed_le continuous_const cM.norm))
  have hBc : IsClosed Bad := hB1c.union (hCc.image continuous_snd).isClosed
  have hBsub : Bad ⊆ Icc 0 1 := by
    rintro t (ht | ⟨p, hp, rfl⟩)
    · exact ht.1
    · exact hp.1.2
  -- the property at `X = 1` follows from `Bad = ∅`
  have key : ∀ t ∈ Icc (0:ℝ) 1, t ∉ Bad := by
    by_contra hne
    push_neg at hne
    obtain ⟨t0, ht0, ht0B⟩ := hne
    have hBne : Bad.Nonempty := ⟨t0, ht0B⟩
    have hbdd : BddBelow Bad := ⟨0, fun t ht => (hBsub ht).1⟩
    set t1 := sInf Bad with ht1
    have ht1B : t1 ∈ Bad := hBc.csInf_mem hBne hbdd
    have ht1I : t1 ∈ Icc (0:ℝ) 1 := hBsub ht1B
    have hlt : ∀ t ∈ Icc (0:ℝ) 1, t < t1 → t ∉ Bad := fun t _ htl htB =>
      absurd (csInf_le hbdd htB) (not_le.2 htl)
    -- `0 ∉ Bad`
    have h0 : (0:ℝ) ∉ Bad := by
      rintro (h | ⟨p, hp, hp0⟩)
      · have h2 : 1 ≤ |ell T M 0| := h.2
        rw [ell_zero T M hZ, abs_zero] at h2; linarith
      · have hpI : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
        have hk : |p.1| ≤ a := abs_le.2 hp.1.1
        have e1 : epE T (M := M) p.1 p.2 = 0 := by
          rw [hp0, epE_eq T hZ hpI, ep_zero T M (hd p.1 hk)]
        have e2 : emE T (M := M) p.1 p.2 = 0 := by
          rw [hp0, emE_eq T hZ hpI, em_zero T M]
        rcases hp.2 with h | h
        · rw [e1, norm_zero] at h; linarith
        · rw [e2, norm_zero] at h; linarith
    have ht1p : 0 < t1 := lt_of_le_of_ne ht1I.1 (fun h => h0 (h ▸ ht1B))
    -- the hypothesis of `boot_step` on `[0, t1]`
    have hcl : ∀ t ∈ Icc 0 t1, t ∈ closure (Ico 0 t1) := fun t ht => by
      rw [closure_Ico ht1p.ne]; exact ht
    have hIco : ∀ y ∈ Ico 0 t1, y ∈ Icc (0:ℝ) 1 ∧ y ∉ Bad := fun y hy =>
      ⟨⟨hy.1, hy.2.le.trans ht1I.2⟩, hlt y ⟨hy.1, hy.2.le.trans ht1I.2⟩ hy.2⟩
    have hsub : Ico 0 t1 ⊆ Icc (0:ℝ) 1 := fun y hy => (hIco y hy).1
    have P : ∀ t ∈ Icc 0 t1, |ell T M t| ≤ 1 ∧ ∀ k ∈ Icc (-a) a,
        ‖epE T (M := M) k t‖ ≤ η ∧ ‖emE T (M := M) k t‖ ≤ η := by
      intro t ht
      have htI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1, ht.2.trans ht1I.2⟩
      refine ⟨?_, fun k hk => ⟨?_, ?_⟩⟩
      · refine ContinuousWithinAt.closure_le (hcl t ht)
          (((cont_ell T M hZ).abs t htI).mono hsub) continuousWithinAt_const fun y hy => ?_
        by_contra hc; push_neg at hc
        exact (hIco y hy).2 (Or.inl ⟨(hIco y hy).1, hc.le⟩)
      · have hc : Continuous fun y => ‖epE T (M := M) k y‖ :=
          (cE.comp (continuous_const.prodMk continuous_id :
            Continuous fun y : ℝ => ((k, y) : ℝ × ℝ))).norm
        refine ContinuousWithinAt.closure_le (hcl t ht) hc.continuousWithinAt
          continuousWithinAt_const fun y hy => ?_
        by_contra hc'; push_neg at hc'
        exact (hIco y hy).2 (Or.inr ⟨(k, y), ⟨⟨hk, (hIco y hy).1⟩, Or.inl hc'.le⟩, rfl⟩)
      · have hc : Continuous fun y => ‖emE T (M := M) k y‖ :=
          (cM.comp (continuous_const.prodMk continuous_id :
            Continuous fun y : ℝ => ((k, y) : ℝ × ℝ))).norm
        refine ContinuousWithinAt.closure_le (hcl t ht) hc.continuousWithinAt
          continuousWithinAt_const fun y hy => ?_
        by_contra hc'; push_neg at hc'
        exact (hIco y hy).2 (Or.inr ⟨(k, y), ⟨⟨hk, (hIco y hy).1⟩, Or.inr hc'.le⟩, rfl⟩)
    have S := boot_step T hZ hq hK hm ha hd ht1I.2 P t1 ⟨ht1p.le, le_rfl⟩
    rw [hη2] at S
    rcases ht1B with h | ⟨p, hp, hp1⟩
    · have := h.2; simp only [mem_preimage, mem_Ici] at this; linarith [S.1]
    · have := S.2.2.2 p.1 hp.1.1
      rw [← hp1] at this
      rcases hp.2 with h | h <;> linarith [this.1, this.2]
  have P1 : ∀ t ∈ Icc (0:ℝ) 1, |ell T M t| ≤ 1 ∧ ∀ k ∈ Icc (-a) a,
      ‖epE T (M := M) k t‖ ≤ η ∧ ‖emE T (M := M) k t‖ ≤ η := by
    intro t ht
    have hn := key t ht
    refine ⟨?_, fun k hk => ⟨?_, ?_⟩⟩
    · by_contra hc; push_neg at hc
      exact hn (Or.inl ⟨ht, hc.le⟩)
    · by_contra hc; push_neg at hc
      exact hn (Or.inr ⟨(k, t), ⟨⟨hk, ht⟩, Or.inl hc.le⟩, rfl⟩)
    · by_contra hc; push_neg at hc
      exact hn (Or.inr ⟨(k, t), ⟨⟨hk, ht⟩, Or.inr hc.le⟩, rfl⟩)
  intro t ht
  have S := boot_step T hZ hq hK hm ha hd le_rfl P1 t ht
  exact S.2

/-- **Proposition 2.4** (Chen) -/
theorem prop24 (hm : 4 ≤ m) (ha : a0 μ Q K m ≤ a) (hd : ∀ k, |k| ≤ a → T.d k = pz M.q k 0)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |T.q x - M.q x| ≤ cH μ Q K m / a ^ (m - 1) ∧ ∀ k, |k| ≤ a →
      ‖T.p x k - pz M.q k x‖ ≤ cD μ Q K m / 2 / a ^ (m - 1) ∧
      ‖T.pm x k - pm M k x‖ ≤ cD μ Q K m / 2 / a ^ (m - 1) := by
  have S := prop24_aux T hZ hq hK hm ha hd x hx
  refine ⟨S.1, fun k hk => ?_⟩
  have := S.2.2 k (abs_le.1 hk)
  rw [epE_eq T hZ hx, emE_eq T hZ hx] at this
  exact this

/-- **Proposition 2.4** for the derivative: `|q_a' - q'| ≤ c a^{1-m}`, where
`q_a' = (1+q_a) Re(2/π ∫(p₊-p₋)dk)` -/
theorem prop24_deriv (hm : 4 ≤ m) (ha : a0 μ Q K m ≤ a) (hd : ∀ k, |k| ≤ a → T.d k = pz M.q k 0)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |(1 + T.q x) * (2 / π * FT T x).re - M.q1 x| ≤ cH' μ Q K m / a ^ (m - 1) := by
  have S := (prop24_aux T hZ hq hK hm ha hd x hx).2.1
  have e : (1 + T.q x) * (2 / π * FT T x).re - M.q1 x = dh T M x := by
    have h := onepq_pos M hZ x
    simp only [dh, ell', hh]
    field_simp
    ring
  rw [e]; exact S

end Obs

end PaperVerify.Chen
