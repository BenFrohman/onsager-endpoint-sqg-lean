/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
  (ORCID 0009-0006-7068-3718; Independent Researcher, Texas, United States)

Weak solutions of the incompressible Euler equations on `(0,T) × 𝕋^d` (distributional form
against smooth divergence-free periodic test fields, which eliminates the pressure, plus weak
incompressibility), the Euler–Reynolds system `∂_t v + div(v ⊗ v) + ∇p = div R̊`, the
convex-integration compact-region condition on the Reynolds stress, and the geometric lemma
of De Lellis–Székelyhidi stated as a named `Prop` (a literature result, NOT proved here).

Prepared with AI assistance from Grok (a writing and checking aid). Benjamin Stanley
Frohman is the sole author. Grok is not an author.
-/

import OnsagerSQG.Stress

namespace OnsagerSQG

open MeasureTheory Set Matrix

/-- `u` is a weak solution of the incompressible Euler equations on `(0,T) × 𝕋^d`:
`u` is periodic, `u` and `u ⊗ u` are integrable on the slab, `div u = 0` weakly, and
`∫∫ u · ∂_t φ + (u ⊗ u) : ∇φ = 0` for every smooth periodic divergence-free test field `φ`
compactly supported in `(0,T)`. -/
structure IsWeakEuler (d : ℕ) (T : ℝ) (u : ℝ → Pt d → Pt d) : Prop where
  periodic : ∀ t, IsPeriodic (u t)
  integrable_u : ∀ i, IntegrableOn (fun p : ℝ × Pt d => u p.1 p.2 i) (slab d T)
  integrable_uu : ∀ i j, IntegrableOn (fun p : ℝ × Pt d => u p.1 p.2 i * u p.1 p.2 j) (slab d T)
  weakDivFree : ∀ ψ : ℝ → Pt d → ℝ, IsTestScalar T ψ →
    ∫ p in slab d T, ∑ i, u p.1 p.2 i * partialDeriv i (ψ p.1) p.2 = 0
  momentum : ∀ φ : ℝ → Pt d → Pt d, IsDivFreeTestField T φ →
    ∫ p in slab d T, (∑ i, u p.1 p.2 i * timeDeriv (fun t x => φ t x i) p.1 p.2 +
      ∑ i, ∑ j, u p.1 p.2 i * u p.1 p.2 j * partialDeriv j (fun y => φ p.1 y i) p.2) = 0

/-- `(v, R̊)` is a weak solution of the Euler–Reynolds system
`∂_t v + div(v ⊗ v) + ∇p = div R̊`, `div v = 0` on `(0,T) × 𝕋^d`, with `R̊` symmetric and
traceless: `∫∫ v · ∂_t φ + (v ⊗ v − R̊) : ∇φ = 0` for every divergence-free test field. -/
structure IsWeakEulerReynolds (d : ℕ) (T : ℝ) (v : ℝ → Pt d → Pt d)
    (R : ℝ → Pt d → Matrix (Fin d) (Fin d) ℝ) : Prop where
  periodic : ∀ t, IsPeriodic (v t)
  integrable_v : ∀ i, IntegrableOn (fun p : ℝ × Pt d => v p.1 p.2 i) (slab d T)
  integrable_vv : ∀ i j, IntegrableOn (fun p : ℝ × Pt d => v p.1 p.2 i * v p.1 p.2 j) (slab d T)
  integrable_R : ∀ i j, IntegrableOn (fun p : ℝ × Pt d => R p.1 p.2 i j) (slab d T)
  symm : ∀ t x, (R t x).IsSymm
  traceless : ∀ t x, (R t x).trace = 0
  weakDivFree : ∀ ψ : ℝ → Pt d → ℝ, IsTestScalar T ψ →
    ∫ p in slab d T, ∑ i, v p.1 p.2 i * partialDeriv i (ψ p.1) p.2 = 0
  momentum : ∀ φ : ℝ → Pt d → Pt d, IsDivFreeTestField T φ →
    ∫ p in slab d T, (∑ i, v p.1 p.2 i * timeDeriv (fun t x => φ t x i) p.1 p.2 +
      ∑ i, ∑ j, (v p.1 p.2 i * v p.1 p.2 j - R p.1 p.2 i j) *
        partialDeriv j (fun y => φ p.1 y i) p.2) = 0

/-- Weak Euler solutions are exactly the Euler–Reynolds solutions with zero Reynolds stress. -/
theorem isWeakEuler_iff_eulerReynolds_zero {d : ℕ} {T : ℝ} {u : ℝ → Pt d → Pt d} :
    IsWeakEuler d T u ↔ IsWeakEulerReynolds d T u (fun _ _ => 0) := by
  constructor
  · intro h
    refine ⟨h.periodic, h.integrable_u, h.integrable_uu, fun _ _ => integrableOn_zero,
      fun _ _ => isSymm_zero, fun _ _ => trace_zero _ _, h.weakDivFree, fun φ hφ => ?_⟩
    simpa using h.momentum φ hφ
  · intro h
    refine ⟨h.periodic, h.integrable_v, h.integrable_vv, h.weakDivFree, fun φ hφ => ?_⟩
    simpa using h.momentum φ hφ

/-- The convex-integration compact-region condition: at every `(t,x)` the normalised stress
`Id − R̊(t,x)/ρ(t)` lies in the closed region of radius `r` around `Id`, with `ρ(t) > 0`
(the energy-gap profile). -/
def StressInGeometricRegion {d : ℕ} (r : ℝ) (ρ : ℝ → ℝ)
    (R : ℝ → Pt d → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ t x, 0 < ρ t ∧ NearIdentity r ((1 : Matrix (Fin d) (Fin d) ℝ) - (ρ t)⁻¹ • R t x)

/-- A strict subsolution in the sense of convex integration: an Euler–Reynolds solution whose
stress stays in the compact geometric-lemma region. -/
def IsRegionSubsolution (d : ℕ) (T r : ℝ) (ρ : ℝ → ℝ) (v : ℝ → Pt d → Pt d)
    (R : ℝ → Pt d → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  IsWeakEulerReynolds d T v R ∧ StressInGeometricRegion r ρ R

/-- If the stress stays in the region with `d r < 1`, then `ρ Id − R̊` is positive definite
everywhere (so it is a legitimate "`∑ a_k² ξ_k ⊗ ξ_k`"-type target for the perturbation). -/
theorem StressInGeometricRegion.isPDQuad {d : ℕ} {r : ℝ} {ρ : ℝ → ℝ}
    {R : ℝ → Pt d → Matrix (Fin d) (Fin d) ℝ} (h : StressInGeometricRegion r ρ R)
    (hr : (d : ℝ) * r < 1) (t : ℝ) (x : Pt d) :
    IsPDQuad (ρ t • (1 : Matrix (Fin d) (Fin d) ℝ) - R t x) := by
  obtain ⟨hρ, hA⟩ := h t x
  intro y hy
  have heq : ρ t • (1 : Matrix (Fin d) (Fin d) ℝ) - R t x =
      ρ t • ((1 : Matrix (Fin d) (Fin d) ℝ) - (ρ t)⁻¹ • R t x) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
  rw [heq, quadForm_smul]
  exact mul_pos hρ (isPDQuad_of_nearIdentity hA hr y hy)

/-- The geometric lemma (De Lellis–Székelyhidi), stated as a named `Prop`:
there are finitely many nonzero integer directions `ξ_k` and functions `γ_k`, smooth on the
region of radius `r₀` around `Id`, with `R = ∑_k γ_k(R)² (Id − ξ_k ⊗ ξ_k / |ξ_k|²)` for every
symmetric `R` in that region. A literature lemma; it is NOT proved in this repository and
enters theorems only as an explicit hypothesis. -/
def GeometricLemma (d : ℕ) (r₀ : ℝ) : Prop :=
  0 < r₀ ∧ ∃ (N : ℕ) (ξ : Fin N → Fin d → ℤ) (γ : Fin N → Matrix (Fin d) (Fin d) ℝ → ℝ),
    (∀ k, ξ k ≠ 0) ∧
    (∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (fun A : Fin d → Fin d → ℝ => γ k (Matrix.of A))
      {A | NearIdentity r₀ (Matrix.of A)}) ∧
    ∀ R : Matrix (Fin d) (Fin d) ℝ, R.IsSymm → NearIdentity r₀ R →
      R = ∑ k, (γ k R) ^ 2 • perpProj (intVec (ξ k))

/-- Conditional on the geometric lemma: every symmetric matrix in its region is positive
semidefinite (each summand `γ_k² (Id − ξ_k ⊗ ξ_k / |ξ_k|²)` is). -/
theorem isPSDQuad_of_geometricLemma {d : ℕ} {r₀ : ℝ} (hGL : GeometricLemma d r₀)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.IsSymm) (hnear : NearIdentity r₀ R) :
    IsPSDQuad R := by
  obtain ⟨_, N, ξ, γ, _, _, hdec⟩ := hGL
  rw [hdec R hR hnear]
  exact isPSDQuad_sum_perpProj (fun k => γ k R ^ 2) (fun k => sq_nonneg _)
    (fun k => intVec (ξ k))

end OnsagerSQG
