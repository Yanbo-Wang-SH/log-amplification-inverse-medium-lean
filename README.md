# log-amplification-inverse-medium-lean

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25549677.svg)](https://doi.org/10.5281/zenodo.25549677)

Lean 4 + Mathlib formalization accompanying the paper

> **Logarithmic amplification in one-dimensional inverse medium scattering**
> Yanbo Wang, Dan Liao

Every numbered statement of Sections 2–4 of the paper is proved here, with no `sorry` and no
axioms other than the standard ones of Lean and Mathlib (`propext`, `Classical.choice`,
`Quot.sound`). The differences in formulation are listed below. The numerical examples of
Section 5 are not formalized.

The numbering below is that of the paper. Throughout, `s = m + 1`
(the class `Q(n₀, s, M)` is formalized for `s ≥ 5`, i.e. `m ≥ 4`) and the bandwidth `K` is
called `a` in some older files. All results are stated for the class of the paper
(`IM1.InQ`, `IM1.ClassData`), except where a more general class `Med.InZ μ Q` with derivative
bounds is used; the bridge `IM1.toMed_InZ` shows that `InQ` is contained in it.

## What is formalized

| Paper | Lean theorem(s) | File(s) |
|---|---|---|
| Class `Q(n₀,s,M)`, interior condition (eq:interior), observable part `𝓡_K`, worst-case modulus `W_p(K,δ)`, `L`, `D`, `H` | `IM1.InQ`, `IM1.ClassData`, `IM1.StrictlyAdmissible`, `IM1.Interior`, `IM1.IsObs`, `IM1.WpSet`, `IM1.Wp`, `IM1.Lamp`, `IM1.Damp`, `IM1.Hamp` | `IM1Defs.lean` |
| Prop. 2.2 (Chen–Rokhlin uniform bounds (a)–(d)) | `Chen.UHP.rdata`, `Chen.pz_bound_real`, `Chen.osc_bound_real`, `Chen.deriv_bound_real`, `Chen.expansion_real`, `Chen.Decay.chen_d` | `ChenUHP.lean`, `ChenReal.lean`, `ChenDecay.lean` |
| Def. 2.3, Prop. 2.4 (existence and uniqueness of the truncated solution, error `K^{2−s}`) | `Chen.Ex.ts_exists4`, `Chen.Obs.prop24`, `Chen.Ex.prop24_exists`, `IM1.prop_obs`, `IM1.obs_unique`, `IM1.isObs_unique` | `TsExist*.lean`, `ChenObs*.lean`, `IM1Class.lean`, `IM1Obs.lean` |
| Appendix A (uniform estimates, trace formula and truncation error) | `Chen.trace_trunc`, `Chen.Obs.prop24` and the `Chen*` files | `ChenTrace.lean`, `ChenObs*.lean` |
| **Theorem 3.1** (thm:small, two-sided bounds at all scales, `2 ≤ p < ∞` and `p = ∞`) | `IM1.thm_small` (upper bound without the interior condition: `IM1.thm_small_upper`) | `IM1Small.lean` |
| **Theorem 3.3** (thm:lead: `0 < 𝔄_p < ∞` and `W_p/(δD) → 𝔄_p` as `K, D → ∞`) | `IM1.thm_lead` | `IM1Lead5.lean` |
| **Corollary 3.5** (cor:threshold) | `IM1.cor_threshold` | `IM1Thresh.lean` |
| Prop. 4.1 (prop:stab) | `Bao.thm_stab` | `BaoStab.lean` |
| Cor. 4.2 (cor:bias), Cor. 4.3 (cor:global, including `ε₀ = 0`) | `IM1.cor_bias`, `IM1.cor_global`, `IM1.cor_global_all`, `IM1.cor_global_zero` | `IM1Class.lean`, `IM1Global.lean`, `IM1Fill1.lean` |
| Lemmas 4.4–4.6 (representation formula, oscillatory integral, kernel bound) | `Bao.rep`, `Bao.osc_bound`, `Bao.kernel_bound`, `Chen.kernel_bound` | `BaoRep.lean`, `BaoStab.lean`, `ChenKernel.lean` |
| Prop. 4.7 (prop:decomp: general bound by `‖ε‖_{L¹(−1,1)} + ‖ε/k‖_{L^{p'}}`, and the case `|ε| ≤ δ`) | `Bao.decomp_Lp_gen`, `Bao.decomp`, `Bao.decomp_Lp_uc` | `IM1Fill3.lean`, `BaoDecomp.lean`, `BaoHY3.lean` |
| Prop. 4.8 (prop:lower with `ε★ = iδ sgn(k) d_q/|d_q|`: `|ε★| = δ` for `k ≠ 0`, `ε★(−k) = conj ε★(k)`, `𝓛_K ε★` exists and is unique, `‖𝓛_K ε★‖_{L²} ≥ c δ log K − C δ`, `c > 0`; and the two-sided statement `sup_{|ε|≤δ}‖𝓛_Kε‖_r ≍ δ log K`, `r = 2, ∞`) | `IM1.prop_lower_sgn` (with `Bao.linSolM_exists`, `Bao.qd_unique`, `Bao.lower_transfer`), `IM1.prop_lower_two_sided`, `IM1.prop_lower_asymp`; also `IM1.prop_lower` for the continuous variant | `IM1Sgn1.lean`, `IM1Sgn2.lean`, `IM1Obs.lean`, `IM1Fill1.lean` |
| Lemmas 4.10–4.12 (analyticity of the data, Phragmén–Lindelöf, contour bound) | `Chen.data_differentiableOn`, `Chen.data_bounds`, `Bao.pl_uhp`, `Bao.gbound`, `Bao.contour_bound`, `Bao.ell_bound` | `ChenAnal.lean`, `BaoLp.lean` |
| Prop. 4.13 (prop:Lp) | `IM1.prop_Lp_obs`, `IM1.prop_Lp` | `IM1Obs.lean` |
| Prop. 4.14 (prop:Linf), Lemma 4.15 (lem:hsize), Lemma 4.16 (lem:datah) | `IM1.prop_Linf`, `Bao.hspike_at`, `Bao.hspike_sup`, `Bao.hsize_L1`, `Bao.hsize_Lp`, `Bao.hspike_Cm`, `IM1.data_diff_spike` | `IM1Linf.lean`, `BaoSharp.lean`, `BaoClassQ.lean` |
| Cor. 4.17 (cor:sharp) | `IM1.sharp_upper`, `IM1.cor_sharp` | `IM1Sharp.lean` |
| Lemma 4.18 (lem:intermediate (i), (ii), (iii)) | `IM1.gamma_decay`, `IM1.ell_intermediate`, `IM1.ell_iii` | `IM1Inter2.lean`, `IM1Inter5.lean`, `IM1Inter6.lean` |
| Lemma 4.19 (lem:onesided (i), (ii), with `h ∈ C_c^∞` and `𝓗(0) > 0`) | `IM1.onesided_i_smooth`, `IM1.onesided_ii_full` (also `IM1.onesided_i`, `IM1.onesided_ii`, `IM1.Hh_hfunw_zero`) | `IM1Fill2.lean`, `IM1One3.lean`, `IM1Fej3.lean` |
| Lemma 4.20 (lem:forward, (eq:pLip), (eq:forward), (eq:Ventrance)) | `IM1.rho_bound`, `IM1.forward_eq`, `IM1.forward_rem_le`, `IM1.dDer_entrance` | `IM1Forward*.lean` |
| Lemma 4.21 (lem:kernels (i), (ii), (iii)) | `IM1.Bex_spec`, `IM1.abs_Bex_le`, `IM1.kernels_ii`, `IM1.kernels_iii` | `IM1Ker1.lean` … `IM1Ker8.lean` |
| Lemma 4.22 (lem:volterra: measurable `μ`, `B`, data in `L^p`, `1 ≤ p ≤ ∞`; existence, uniqueness, bound, stability), the scalar response `U_q`, (eq:Ucont) | `IM1.volt_exists`, `IM1.volt_unique`, `IM1.volt_Lp_bound`, `IM1.volt_stab` (with `IM1.volt_apriori`); `IM1.Uq_spec`, `IM1.Uq_unique`, `IM1.Ucont` | `IM1Volt2.lean`, `IM1Uq.lean`, `IM1Ucont.lean` |
| Lemma 4.23 (lem:scalar) | `IM1.lem_scalar` | `IM1Scal1.lean` … `IM1Scal3.lean` |
| Lemma 4.24 (lem:upper) | `IM1.lem_upper` | `IM1UpL1.lean`, `IM1UpL2.lean` |
| Proof of Theorem 3.3, Step 2 (attaining the coefficient for a flat background; density of flat backgrounds) | `IM1.lead_lower`, `IM1.dense_flat` | `IM1Lead1.lean` … `IM1Lead5.lean` |

Section 5 (numerical examples) is not formalized.

## Differences from the paper

None of these affects a statement of the paper; they concern the form of constants or the
route of a proof.

* **Constants and thresholds.** Lean states "there exist `K_*`, `C`, …" where the paper writes
  `K ≥ k_Q` with `k_Q` "enlarged finitely many times without notice"; this is the same thing.
  The constants depend only on `n₀, M, s` and a bound `K₀` for the derivatives of `q₀`
  (a hypothesis `hK0`), as in the paper.
* **Theorem 3.3.** The joint limit is stated as: for every `ε > 0` there are `K₁, D₁` with
  `|W_p/(δD) − 𝔄_p| ≤ ε` whenever `K ≥ K₁` and `D(K,δ) ≥ D₁`. In Step 2 the Lean proof takes
  `N = ⌊λ min(K,L)⌋` with `λ` depending on `ε` instead of `N = ⌊M₁/log M₁⌋`, so that
  `log N = D + O_λ(1)` and `N/K ≤ λ`; in (eq:Vsup) the frequency splitting point is `β^{−1/2}`
  with `β ≥ N/K` instead of `(K/N)^{1/m}`. The scalar `ℓ(ε)` is real for real media
  (`IM1.ell_im_zero`); this is implicit in the paper.
* **Density of flat backgrounds.** The paper multiplies a convex combination by a cutoff; Lean
  uses the dilation construction `IM1.flat_background` applied to the class of the convex
  combination `(1−τ)q + τq₁` (`IM1.dense_flat`). The same construction is used for the flat
  background in Step 3 of the proof of Theorem 3.1.
* **Corollary 3.5.** `T_η(K)` (`IM1.Tth`) is defined with an arbitrary `δ_* > 0`; the paper takes
  the `δ_*` of Theorem 3.1.
* **Lemma 4.23.** The Lean proof uses the coefficient `(1+q)⁻¹` and absorbs the difference to
  the paper's `μ_K` by a mean-value estimate for the logarithm (`IM1.log_mvt`, `IM1.scalar_core`);
  the conclusion is the same, with explicit constants.
* **Lemma 4.19 (ii).** Instead of convolving with the Fejér kernel, the Lean proof uses that
  `G(θ) + θ/2` has derivative `Φ/2 ≥ 0` and a monotone comparison; no Fourier coefficients are
  needed. `𝓗(0) = 2σ Σ_j w_j > 0` is computed directly (`IM1.Hh_hfunw_zero`).
* **Prop. 4.8.** `ε★` is discontinuous at `k = 0`, so the linearized system (eq:lin) is taken
  with bounded measurable data (`Bao.LinSolM`: `v₊(·,k)`, `v₋(·,k)` continuous in `x` for each `k`,
  `q̇` continuous); existence and uniqueness of `q̇` are proved for it. The lower bound is obtained
  from the one for the continuous truncation `Bao.estar` (equal to `ε★` for `|k| ≥ 1`) and
  `‖𝓛_K ε★ − 𝓛_K Bao.estar‖_∞ ≤ Λ N_K(ε★ − Bao.estar) ≤ 2Λδ` (`Bao.lower_transfer`), so the
  constant `C` is `CLQ + 2Λ`.
* **Prop. 4.7.** Lean uses `(u/2+v)^p ≤ u^p + (2v)^p` instead of Minkowski's inequality, which
  changes a constant by a factor 2.
* **Prop. 4.14.** The cutoff `χ` is a parameter of `IM1.prop_Linf` (as in the paper, the
  constants depend on it); a cutoff with the required properties exists (`IM1.chi_exists`).

* **Lemma 4.22.** The Lean statement takes `μ`, `B` and the data measurable (everywhere-defined
  representatives) and the equation for every `x ∈ (0,1]`; the bounds on `μ₁ − μ₂`, `B₁ − B₂` are
  pointwise bounds on `(0,1]`.

### Parts of numbered statements that are not formalized

None: every numbered statement of Sections 2–4 is formalized in full (Section 5 consists of
numerical examples).

## Main theorems checked in `Axioms.lean`

* `PaperVerify.Chen.UHP.rdata`
* `PaperVerify.Chen.pz_bound_real`
* `PaperVerify.Chen.osc_bound_real`
* `PaperVerify.Chen.deriv_bound_real`
* `PaperVerify.Chen.expansion_real`
* `PaperVerify.Chen.Decay.chen_d`
* `PaperVerify.Chen.Ex.ts_exists4`
* `PaperVerify.Chen.Obs.prop24`
* `PaperVerify.Chen.Ex.prop24_exists`
* `PaperVerify.Chen.trace_trunc`
* `PaperVerify.IM1.toMed_InZ`
* `PaperVerify.IM1.prop_obs`
* `PaperVerify.IM1.obs_unique`
* `PaperVerify.IM1.isObs_unique`
* `PaperVerify.IM1.thm_small`
* `PaperVerify.IM1.thm_small_upper`
* `PaperVerify.IM1.thm_lead`
* `PaperVerify.IM1.cor_threshold`
* `PaperVerify.Bao.thm_stab`
* `PaperVerify.IM1.cor_bias`
* `PaperVerify.IM1.cor_global`
* `PaperVerify.Bao.rep`
* `PaperVerify.Bao.osc_bound`
* `PaperVerify.Bao.kernel_bound`
* `PaperVerify.Chen.kernel_bound`
* `PaperVerify.Bao.decomp`
* `PaperVerify.Bao.decomp_Lp_uc`
* `PaperVerify.IM1.prop_lower`
* `PaperVerify.Chen.data_differentiableOn`
* `PaperVerify.Chen.data_bounds`
* `PaperVerify.Bao.pl_uhp`
* `PaperVerify.Bao.gbound`
* `PaperVerify.Bao.contour_bound`
* `PaperVerify.Bao.ell_bound`
* `PaperVerify.IM1.prop_Lp_obs`
* `PaperVerify.IM1.prop_Lp`
* `PaperVerify.IM1.prop_Linf`
* `PaperVerify.Bao.hspike_at`
* `PaperVerify.Bao.hspike_sup`
* `PaperVerify.Bao.hsize_L1`
* `PaperVerify.Bao.hsize_Lp`
* `PaperVerify.Bao.hspike_Cm`
* `PaperVerify.IM1.data_diff_spike`
* `PaperVerify.IM1.sharp_upper`
* `PaperVerify.IM1.cor_sharp`
* `PaperVerify.IM1.gamma_decay`
* `PaperVerify.IM1.ell_intermediate`
* `PaperVerify.IM1.ell_iii`
* `PaperVerify.IM1.onesided_i`
* `PaperVerify.IM1.onesided_ii`
* `PaperVerify.IM1.rho_bound`
* `PaperVerify.IM1.forward_eq`
* `PaperVerify.IM1.forward_rem_le`
* `PaperVerify.IM1.dDer_entrance`
* `PaperVerify.IM1.Bex_spec`
* `PaperVerify.IM1.abs_Bex_le`
* `PaperVerify.IM1.kernels_ii`
* `PaperVerify.IM1.kernels_iii`
* `PaperVerify.IM1.volterra_Lp`
* `PaperVerify.Chen.volterra_exists`
* `PaperVerify.IM1.Uq_spec`
* `PaperVerify.IM1.Uq_unique`
* `PaperVerify.IM1.Ucont`
* `PaperVerify.IM1.lem_scalar`
* `PaperVerify.IM1.lem_upper`
* `PaperVerify.IM1.lead_lower`
* `PaperVerify.IM1.dense_flat`
* `PaperVerify.IM1.cor_global_zero`
* `PaperVerify.IM1.cor_global_all`
* `PaperVerify.IM1.prop_lower_two_sided`
* `PaperVerify.IM1.prop_lower_asymp`
* `PaperVerify.IM1.onesided_i_smooth`
* `PaperVerify.IM1.onesided_ii_full`
* `PaperVerify.IM1.Hh_hfunw_zero`
* `PaperVerify.Bao.decomp_Lp_gen`
* `PaperVerify.IM1.volt_apriori`
* `PaperVerify.IM1.volt_unique`
* `PaperVerify.IM1.volt_Lp_bound`
* `PaperVerify.IM1.volt_exists`
* `PaperVerify.IM1.volt_stab`
* `PaperVerify.IM1.prop_lower_sgn`
* `PaperVerify.IM1.cLQ_pos`
* `PaperVerify.Bao.linSolM_exists`
* `PaperVerify.Bao.qd_unique`
* `PaperVerify.Bao.lower_transfer`

## Building and checking

Requirements: an internet connection (to fetch Mathlib and its precompiled cache, about 5 GB).

```bash
bash setup_and_build.sh        # installs elan if needed, fetches Mathlib, runs `lake build`
lake env lean Axioms.lean      # prints the axioms used by the main theorems
```

* Lean toolchain: `leanprover/lean4:v4.37.0-rc2` (file `lean-toolchain`).
* Mathlib: commit `8b238bd1bd610faa53265b8205effbfe1c7662e2` (pinned in `lake-manifest.json`).
* A successful build has no errors and no `declaration uses 'sorry'` warning.
* `Axioms.lean` should report `[propext, Classical.choice, Quot.sound]` for every main theorem,
  i.e. only the standard axioms of Lean and Mathlib. No `sorryAx`, no custom axioms.

## Layout

* `PaperVerify.lean` — root file, imports the top-level files of this paper.
* `PaperVerify/` — all Lean sources needed (the import closure; 184 files, 41469 lines).
* `Axioms.lean` — `#print axioms` for the main theorems listed above.

The files are a self-contained extract of a larger library, so some files also contain
general-purpose lemmas that are not specific to this paper. Some comments in the sources are in
Chinese; theorem statements are self-explanatory.

## Citation

If you use this code, please cite the paper (see `CITATION.cff`, or the "Cite this repository"
button on GitHub). Archived on Zenodo: DOI [10.5281/zenodo.25549677](https://doi.org/10.5281/zenodo.25549677) (all versions; v1.0.0: [10.5281/zenodo.25549678](https://doi.org/10.5281/zenodo.25549678)).

## License

Apache License 2.0 (the same as Mathlib). See `LICENSE`.
