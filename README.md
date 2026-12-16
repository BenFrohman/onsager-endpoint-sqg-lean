# onsager-endpoint-sqg-lean

[![ci](https://github.com/BenFrohman/onsager-endpoint-sqg-lean/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/BenFrohman/onsager-endpoint-sqg-lean/actions/workflows/ci.yml)
[![Lean](https://img.shields.io/badge/Lean-v4.22.0-blue)](lean-toolchain)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.22.0%20(79e94a09)-blue)](lake-manifest.json)
[![axioms](https://img.shields.io/badge/axioms-propext%2C%20Classical.choice%2C%20Quot.sound-brightgreen)](VerifyAxioms.lean)
[![sorry](https://img.shields.io/badge/sorry-0-brightgreen)](scripts/check-banned.sh)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0006--7068--3718-a6ce39)](https://orcid.org/0009-0006-7068-3718)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25262048.svg)](https://doi.org/10.5281/zenodo.25262048)
[![Concept DOI](https://img.shields.io/badge/concept%20DOI-10.5281%2Fzenodo.25222648-blue.svg)](https://doi.org/10.5281/zenodo.25222648)
[![Paper: CC BY 4.0](https://img.shields.io/badge/paper-CC%20BY%204.0-lightgrey.svg)](https://creativecommons.org/licenses/by/4.0/)

A Lean 4 formalization **scaffold** for two **OPEN** problems in incompressible fluid dynamics,
by Benjamin Stanley Frohman (Independent Researcher, Texas, United States).

## Status: both problems remain OPEN

* **(A) Onsager endpoint in Hölder space.** Does a dissipative (energy non-conserving) weak
  solution of the incompressible Euler equations on the torus `𝕋³` exist in `C^{1/3}` exactly?
  Known: such solutions exist in `C^{1/3−ε}` for every `ε > 0` (Isett 2018; Buckmaster–De
  Lellis–Székelyhidi–Vicol 2019). Giri–Kwon–Novack (Ann. of Math. 204 (2026) 265–421) is not
  an endpoint result: it constructs dissipative solutions for every `β < 1/3` in
  `C⁰_t(B^β_{3,∞} ∩ L^{1/(1−3β)})`. The Hölder `C^{1/3}` case, i.e. the endpoint, is open.
* **(B) SQG Casimirs at the critical threshold.** Is `∫ F(θ)` conserved by weak solutions of the
  surface quasi-geostrophic equation at the critical `1/3`-type regularity? Nonunique and
  nonconservative weak SQG solutions are known.

**This repository proves neither (A) nor (B), nor their negations.** It states them as Lean
`Prop`s (definitions) and proves only the lemmas listed below. `VerifyAxioms.lean` contains a
guard that fails CI if any theorem has type (A), ¬(A), (B), ¬(B) or `True`.

## Pinned versions

* Lean toolchain: `leanprover/lean4:v4.22.0` (`lean-toolchain`)
* Mathlib: tag `v4.22.0`, commit `79e94a093aff4a60fb1b1f92d9681e407124c2ca` (`lake-manifest.json`)
* Kernel replay: the v4.22.0 toolchain ships no `leanchecker` binary, so CI builds
  `lean4checker` at its tag `v4.22.0` (matching the toolchain) and replays every module.

## Open problems and literature results stated as `Prop`s (definitions, NOT proved)

| Name | Kind | Meaning |
|---|---|---|
| `OnsagerSQG.OnsagerEndpointHolder` | **OPEN problem (A)** | `DissipativeHolderEulerExists (1/3)`: there are `T > 0` and a jointly continuous weak Euler solution `u` on `(0,T) × 𝕋³` with a uniform-in-time spatial `C^{1/3}` bound whose kinetic energy is not constant on `[0,T]` |
| `OnsagerSQG.SQGCasimirCriticalConservation` | **OPEN problem (B)** | `SQGCasimirConservationAt (1/3)`: for all `T > 0`, every continuous weak SQG solution on `(0,T) × 𝕋²` in `L^∞_t C^{1/3}_x` conserves `∫ F(θ)` on `[0,T]` for every `C^∞` function `F` |
| `OnsagerSQG.IsettBDSVTheorem` | literature result, **NOT proved here** | for every `0 < β < 1/3`, `DissipativeHolderEulerExists β` (Isett 2018; BDSV 2019) |
| `OnsagerSQG.GeometricLemma d r₀` | literature lemma (De Lellis–Székelyhidi), **NOT proved here** | `r₀ > 0` and finitely many nonzero `ξ_k ∈ ℤ^d`, `γ_k` smooth on the region, with `R = ∑ γ_k(R)² (Id − ξ_k⊗ξ_k/|ξ_k|²)` for symmetric `R` with `|R − Id|_∞ ≤ r₀` |
| `OnsagerSQG.CETCommutatorEstimate α ρ` | named analytic hypothesis (Constantin–E–Titi), **NOT proved here** | for weak Euler `u` in `C^0_t C^α_x`, `|E(u_ℓ)(t₂) − E(u_ℓ)(t₁)| ≤ C ℓ^{3α−1}` for `0 < ℓ ≤ 1`, `u_ℓ` the spatial mollification by `ρ` |
| `OnsagerSQG.MollifiedEnergyConverges ρ` | named analytic hypothesis, **NOT proved here** | `E(u_ℓ)(t) → E(u)(t)` as `ℓ → 0⁺` for continuous periodic `u` |
| `OnsagerSQG.SQGCasimirCommutatorEstimate α ρ F` | named analytic hypothesis, **NOT proved here** | for weak SQG `θ` in `L^∞_t C^α_x`, `|C_F(θ_ℓ)(t₂) − C_F(θ_ℓ)(t₁)| ≤ C ℓ^{3α−1}` |
| `OnsagerSQG.MollifiedCasimirConverges ρ F` | named analytic hypothesis, **NOT proved here** | `∫ F(θ_ℓ(t)) → ∫ F(θ(t))` as `ℓ → 0⁺` |

Supporting definitions: `Pt`, `intVec`, `IsPeriodic`, `cube`, `slab`, `partialDeriv`,
`timeDeriv`, `divergence`, `IsTestScalar`, `IsDivFreeTestField`, `HolderSemibound`, `IsHolder`,
`UniformSpatialHolder`, `sqNorm`, `kineticEnergy`, `EnergyConserved`, `casimir`,
`CasimirConserved`, `tracelessPart`, `quadForm`, `IsPSDQuad`, `IsPDQuad`, `NearIdentity`,
`perpProj`, `IsWeakEuler`, `IsWeakEulerReynolds`, `StressInGeometricRegion`,
`IsRegionSubsolution`, `fourierCoeffCube`, `latticeNorm2`, `IsRieszPerpVelocity`, `IsWeakSQG`,
`IsMollifier`, `mollify`, `DissipativeHolderEulerExists`, `SQGCasimirConservationAt`.

## Proved theorems (48; standard axioms only, 0 sorry)

Every theorem below is kernel-checked; its `#print axioms` output (generated by CI into
`axiom-table.md` in the verification artifact) is a subset of `propext`, `Classical.choice`,
`Quot.sound`. Conditional theorems take every analytic input as an explicit named `Prop` argument.

| Theorem | File | Statement (named hypotheses in **bold**) |
|---|---|---|
| `volume_cube` | Torus | `volume (cube d) = 1` |
| `holderSemibound_const` | Holder | constants have Hölder seminorm 0 |
| `HolderSemibound.add` | Holder | `[f+g]_α ≤ [f]_α + [g]_α` |
| `HolderSemibound.const_smul` | Holder | `[c f]_α ≤ ‖c‖ [f]_α` |
| `HolderSemibound.mono_const` | Holder | a Hölder bound `C` gives every `D ≥ C` |
| `IsHolder.add` | Holder | `C^α` is closed under sums |
| `IsHolder.const_smul` | Holder | `C^α` is closed under scalar multiples |
| `HolderSemibound.mono_exponent` | Holder | `0 ≤ β ≤ α`, `[f]_α ≤ C`, oscillation `≤ M` ⇒ `[f]_β ≤ max C M` |
| `bounded_of_continuous_periodic` | Holder | jointly continuous, periodic ⇒ uniformly bounded on `[0,T] × ℝ^d` |
| `UniformSpatialHolder.mono_exponent` | Holder | continuous periodic `u ∈ L^∞_t C^α_x`, `0 ≤ β ≤ α` ⇒ `u ∈ L^∞_t C^β_x` |
| `sqNorm_nonneg` | Functionals | `0 ≤ |v|²` |
| `sqNorm_smul` | Functionals | `|c v|² = c² |v|²` |
| `kineticEnergy_nonneg` | Functionals | `0 ≤ E(u)(t)` |
| `kineticEnergy_zero` | Functionals | `E(0) = 0` |
| `kineticEnergy_smul` | Functionals | `E(c u) = c² E(u)` |
| `EnergyConserved.smul` | Functionals | energy conservation is scale invariant |
| `casimir_const` | Functionals | `∫_{𝕋^d} c = c` |
| `casimir_const_mul` | Functionals | `C_{cF} = c C_F` |
| `casimir_add` | Functionals | `C_{F+G} = C_F + C_G` (integrable `F∘θ`, `G∘θ`) |
| `casimir_mono` | Functionals | `F ≤ G` ⇒ `C_F ≤ C_G` (integrable) |
| `CasimirConserved.add` | Functionals | conserved Casimirs are closed under sums (integrable on `[0,T]`) |
| `CasimirConserved.const_mul` | Functionals | conserved Casimirs are closed under scalar multiples |
| `trace_tracelessPart` | Stress | `tr R̊ = 0` (`d ≠ 0`) |
| `tracelessPart_isSymm` | Stress | `R` symmetric ⇒ `R̊` symmetric |
| `tracelessPart_add_trace` | Stress | `R = R̊ + (tr R / d) Id` |
| `tracelessPart_unique` | Stress | `R = A + c Id`, `tr A = 0`, `d ≠ 0` ⇒ `A = R̊ ∧ c = tr R / d` |
| `quadForm_add` | Stress | `xᵀ(A+B)x = xᵀAx + xᵀBx` |
| `quadForm_smul` | Stress | `xᵀ(cA)x = c xᵀAx` |
| `quadForm_sub` | Stress | `xᵀ(A−B)x = xᵀAx − xᵀBx` |
| `quadForm_one` | Stress | `xᵀ Id x = |x|²` |
| `quadForm_vecMulVec` | Stress | `xᵀ(v⊗v)x = (x·v)²` |
| `isPDQuad_of_nearIdentity` | Stress | `|A − Id|_∞ ≤ r`, `d r < 1` ⇒ `A` positive definite |
| `isPSDQuad_perpProj` | Stress | `Id − v⊗v/|v|²` is positive semidefinite |
| `isPSDQuad_sum_perpProj` | Stress | `∑ c_k (Id − ξ_k⊗ξ_k/|ξ_k|²)`, `c_k ≥ 0`, is positive semidefinite |
| `isWeakEuler_iff_eulerReynolds_zero` | Euler | weak Euler ⇔ weak Euler–Reynolds with `R̊ = 0` |
| `StressInGeometricRegion.isPDQuad` | Euler | **`StressInGeometricRegion r ρ R`**, `d r < 1` ⇒ `ρ(t) Id − R̊(t,x)` positive definite |
| `isPSDQuad_of_geometricLemma` | Euler | **`GeometricLemma d r₀`** ⇒ every symmetric `R` with `|R − Id|_∞ ≤ r₀` is positive semidefinite |
| `fourierCoeffCube_const_mul` | SQG | `(c f)^(k) = c f̂(k)` |
| `IsRieszPerpVelocity.const_smul` | SQG | `u = R^⊥θ` ⇒ `c u = R^⊥(c θ)` |
| `DissipativeHolderEulerExists.mono` | OpenProblems | `0 ≤ β ≤ α`: dissipative `C^α` solution exists ⇒ dissipative `C^β` solution exists |
| `onsagerEndpoint_implies_isettBDSV` | OpenProblems | **`OnsagerEndpointHolder`** ⇒ `IsettBDSVTheorem` (consistency check; proves neither) |
| `eq_of_regularized_increment_bound` | OpenProblems | `E_ℓ(t_i) → E(t_i)` as `ℓ → 0⁺`, `|E_ℓ(t₂) − E_ℓ(t₁)| ≤ C ℓ^p`, `p > 0` ⇒ `E(t₁) = E(t₂)` |
| `energyConserved_of_CET` | OpenProblems | **`CETCommutatorEstimate α ρ`**, **`MollifiedEnergyConverges ρ`**, `α > 1/3`, weak Euler `u ∈ C^0_t C^α_x` ⇒ `EnergyConserved T u` |
| `not_dissipativeHolderEulerExists_of_CET` | OpenProblems | **`CETCommutatorEstimate α ρ`**, **`MollifiedEnergyConverges ρ`**, `α > 1/3` ⇒ `¬ DissipativeHolderEulerExists α` |
| `SQGCasimirConservationAt.mono` | OpenProblems | `0 ≤ β ≤ α`: conservation at `β` ⇒ conservation at `α` |
| `sqgCasimirCritical_implies_above` | OpenProblems | **`SQGCasimirCriticalConservation`** ⇒ `SQGCasimirConservationAt α` for `α ≥ 1/3` (consistency check; proves neither) |
| `casimirConserved_of_commutator` | OpenProblems | **`SQGCasimirCommutatorEstimate α ρ F`**, **`MollifiedCasimirConverges ρ F`**, `α > 1/3`, weak SQG `θ ∈ L^∞_t C^α_x` ⇒ `CasimirConserved F T θ` |
| `sqgCasimirConservationAt_of_commutator` | OpenProblems | **the two SQG hypotheses for every smooth `F`**, `α > 1/3` ⇒ `SQGCasimirConservationAt α` |

(All names are in the namespace `OnsagerSQG`.) At `α = 1/3` the exponent `3α − 1` vanishes, so
the conditional theorems give no conclusion at the endpoint; that is precisely where (A) and (B)
are open.

## Modelling choices and honest limitations

* **Torus.** `𝕋^d` is modelled by `ℤ^d`-periodic functions on `ℝ^d = Fin d → ℝ`, integrated over
  the fundamental cube `[0,1)^d` with Lebesgue measure; distances use Mathlib's sup norm on
  `Fin d → ℝ`. Hölder seminorms are taken over all of `ℝ^d`, which for periodic functions is
  equivalent (up to constants) to the torus seminorm, so the Hölder classes agree.
* **Hölder in time.** (A) is stated in `C^0_t C^{1/3}_x` (jointly continuous, spatial `C^{1/3}`
  bound uniform on `[0,T]`). Isett's solutions are Hölder jointly in `(t,x)`, which is stronger,
  so his theorem implies `IsettBDSVTheorem` as stated here.
* **Weak Euler.** Distributional form against smooth periodic divergence-free test fields
  compactly supported in `(0,T)` (this eliminates the pressure), weak incompressibility, and
  integrability of `u`, `u ⊗ u` on the slab. No initial-data condition is imposed.
* **Dissipative** means energy non-conserving on `[0,T]` (the energy is not constant), as asked.
* **Riesz transform.** Mathlib has no Riesz transform on the torus, so `u = R^⊥θ = ∇^⊥Λ^{-1}θ`
  is defined directly by its Fourier multiplier `û(k) = i(−k₂, k₁)/|k| · θ̂(k)`, `û(0) = 0`, with
  Fourier coefficients computed by integrals over `[0,1)²` (`IsRieszPerpVelocity`).
* **(B)** is formalized as conservation of every `C^∞` Casimir by every continuous weak SQG
  solution in `L^∞_t C^{1/3}_x`; other formulations (e.g. Besov `B^{1/3}_{3,∞}`, or a particular
  `F`) are not formalized.
* **Mollifier analysis.** The Constantin–E–Titi commutator estimate, its SQG analogue, the
  convergence of mollified energies and Casimirs, and the geometric lemma are **not proved**;
  they enter only as named `Prop` hypotheses. Besov spaces and convex-integration constructions
  are not formalized.
* A preprint now accompanies this repository (see [Preprint and Zenodo DOI](#preprint-and-zenodo-doi));
  it is published on Zenodo. A per-theorem Truth Gate lock exists: 11 entries, each an
  independent transcription of a paper statement with a proved correspondence, in
  `TruthGate/Semantics.lean` and `truth-gate.lock.json`, checked in CI by
  `.github/workflows/truth-gate.yml` (see [Truth Gate](#truth-gate)).
  The preprint's wording says that (A) and (B) remain open.

## Verification

CI (`.github/workflows/ci.yml`) on every push and pull request to `main`:
`lake exe cache get`, `lake build` (warnings fail the job), a scan for `sorry`, `admit`,
`native_decide`, axiom declarations and license headers, `VerifyAxioms.lean` (standard axioms
only on every declaration, plus the open-problem guard), `PrintAxioms.lean` (`#print axioms` on
every theorem) cross-checked against `VerifyAxioms` and the sources, a kernel replay of every
module with `lean4checker` `v4.22.0`, and an uploaded artifact
`lean-verification-bundle-<sha>` with the axiom table, logs and kernel certificate.

Rebuild locally:

```
lake exe cache get && lake build && lake env lean VerifyAxioms.lean && lake env lean PrintAxioms.lean
```

## Preprint and Zenodo DOI

Preprint: Benjamin Stanley Frohman, *The Onsager Endpoint and Critical SQG Casimir Conservation: A Kernel-Certified Lean 4 Framework with Both Problems Stated Open*,
Zenodo DOI [10.5281/zenodo.25262048](https://doi.org/10.5281/zenodo.25262048). **Published on Zenodo: [record 25262048](https://zenodo.org/records/25262048), version 1.0.1, version DOI [10.5281/zenodo.25262048](https://doi.org/10.5281/zenodo.25262048) (2026-12-15); concept DOI [10.5281/zenodo.25222648](https://doi.org/10.5281/zenodo.25222648).** The previous version, v1.0, is [record 25222649](https://zenodo.org/records/25222649) (DOI [10.5281/zenodo.25222649](https://doi.org/10.5281/zenodo.25222649), built from commit `dde5dcc`).

The preprint describes the verified build at commit `46d3b40`
(`46d3b403d1384863186bf746a418ce31a5c3b8f5`), certified by CI run [49410556787](https://github.com/BenFrohman/onsager-endpoint-sqg-lean/actions/runs/49410556787)
(artifact `16816623739`), with 48 kernel-checked theorems, standard axioms only and 0 sorry.
Later commits added only documentation, the preprint source, the Truth Gate lock and CI
workflows; the Lean sources of the verified build (`OnsagerSQG/`, `OnsagerSQG.lean`,
`VerifyAxioms.lean`, `PrintAxioms.lean`, `lean-toolchain`, `lake-manifest.json`) are unchanged since `46d3b40`.

Paper license: CC BY 4.0. Code license: Apache-2.0 (`LICENSE`, `NOTICE`).

## Authorship, license, citation

Author: Benjamin Stanley Frohman, ORCID [0009-0006-7068-3718](https://orcid.org/0009-0006-7068-3718),
Independent Researcher, Texas, United States. Code: Apache-2.0 (`LICENSE`, `NOTICE`). Please cite
via `CITATION.cff`.

**AI disclosure:** prepared with AI assistance from Grok (drafting and checking aid). Grok is not
an author or co-author; Benjamin Stanley Frohman is the sole author.

## Truth Gate

The conditional and consistency theorems of the paper are locked by an independent transcription in `TruthGate/Semantics.lean` and `truth-gate.lock.json`; see [TRUTH_GATE.md](TRUTH_GATE.md). Problems (A) and (B) stay open and are never asserted. The paper source is `paper/onsager-endpoint-sqg-preprint.tex` (CC BY 4.0).
