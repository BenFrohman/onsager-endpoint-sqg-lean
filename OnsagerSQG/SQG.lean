/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
  (ORCID 0009-0006-7068-3718; Independent Researcher, Texas, United States)

The surface quasi-geostrophic (SQG) equation on `(0,T) × 𝕋²`:
`∂_t θ + u · ∇θ = 0`, `u = R^⊥θ = ∇^⊥ Λ^{-1} θ`.
Mathlib has no Riesz transform on the torus, so `u = R^⊥θ` is DEFINED here directly by its
Fourier multiplier on the unit cube: `û(k) = i (−k₂, k₁) / |k| · θ̂(k)` for `k ≠ 0` and
`û(0) = 0` (convention `∇^⊥ = (−∂₂, ∂₁)`, `Λ = (−Δ)^{1/2}`, `f̂(k) = ∫_{[0,1)²} f e^{−2πik·x}`).

Prepared with AI assistance from Grok (a writing and checking aid). Benjamin Stanley
Frohman is the sole author. Grok is not an author.
-/

import OnsagerSQG.Euler

namespace OnsagerSQG

open MeasureTheory Set Complex

/-- Fourier coefficient `f̂(k) = ∫_{[0,1)^d} f(x) e^{−2πi k·x} dx` of a periodic function. -/
noncomputable def fourierCoeffCube {d : ℕ} (f : Pt d → ℝ) (k : Fin d → ℤ) : ℂ :=
  ∫ x in cube d, (f x : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) *
    ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ))

/-- `|k|` for `k ∈ ℤ²`. -/
noncomputable def latticeNorm2 (k : Fin 2 → ℤ) : ℝ := Real.sqrt ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)

/-- `u = R^⊥θ = ∇^⊥ Λ^{-1} θ` on `𝕋²`, defined by the Fourier multiplier
`û(k) = i (−k₂, k₁)/|k| · θ̂(k)` (`k ≠ 0`), `û(0) = 0`, for periodic integrable `θ, u`. -/
structure IsRieszPerpVelocity (θ : Pt 2 → ℝ) (u : Pt 2 → Pt 2) : Prop where
  periodic_θ : IsPeriodic θ
  periodic_u : IsPeriodic u
  integrable_θ : IntegrableOn θ (cube 2)
  integrable_u : ∀ i, IntegrableOn (fun x => u x i) (cube 2)
  fourier₀ : ∀ k : Fin 2 → ℤ, fourierCoeffCube (fun x => u x 0) k =
    if k = 0 then 0 else Complex.I * (-(k 1 : ℂ)) / (latticeNorm2 k : ℂ) * fourierCoeffCube θ k
  fourier₁ : ∀ k : Fin 2 → ℤ, fourierCoeffCube (fun x => u x 1) k =
    if k = 0 then 0 else Complex.I * (k 0 : ℂ) / (latticeNorm2 k : ℂ) * fourierCoeffCube θ k

/-- `(θ, u)` is a weak SQG solution on `(0,T) × 𝕋²`: `u(t) = R^⊥θ(t)` for every `t`,
`θ` and `θ u` are integrable on the slab, and `∫∫ θ (∂_t ψ + u · ∇ψ) = 0` for every
smooth periodic test function `ψ` compactly supported in `(0,T)`. -/
structure IsWeakSQG (T : ℝ) (θ : ℝ → Pt 2 → ℝ) (u : ℝ → Pt 2 → Pt 2) : Prop where
  riesz : ∀ t, IsRieszPerpVelocity (θ t) (u t)
  integrable_θ : IntegrableOn (fun p : ℝ × Pt 2 => θ p.1 p.2) (slab 2 T)
  integrable_θu : ∀ i, IntegrableOn (fun p : ℝ × Pt 2 => θ p.1 p.2 * u p.1 p.2 i) (slab 2 T)
  transport : ∀ ψ : ℝ → Pt 2 → ℝ, IsTestScalar T ψ →
    ∫ p in slab 2 T, θ p.1 p.2 * (timeDeriv ψ p.1 p.2 +
      ∑ i, u p.1 p.2 i * partialDeriv i (ψ p.1) p.2) = 0

/-- Fourier coefficients are linear: `(c f)^(k) = c f̂(k)`. -/
theorem fourierCoeffCube_const_mul {d : ℕ} (c : ℝ) (f : Pt d → ℝ) (k : Fin d → ℤ) :
    fourierCoeffCube (fun x => c * f x) k = (c : ℂ) * fourierCoeffCube f k := by
  simp only [fourierCoeffCube, Complex.ofReal_mul, mul_assoc]
  exact integral_const_mul _ _

/-- The relation `u = R^⊥θ` is linear: `u = R^⊥θ` implies `c u = R^⊥(c θ)`. -/
theorem IsRieszPerpVelocity.const_smul {θ : Pt 2 → ℝ} {u : Pt 2 → Pt 2}
    (h : IsRieszPerpVelocity θ u) (c : ℝ) :
    IsRieszPerpVelocity (fun x => c * θ x) (fun x => c • u x) := by
  refine ⟨fun x k => by simp only [h.periodic_θ x k], fun x k => by simp only [h.periodic_u x k],
    h.integrable_θ.const_mul c, fun i => ?_, fun k => ?_, fun k => ?_⟩
  · simpa only [Pi.smul_apply, smul_eq_mul] using (h.integrable_u i).const_mul c
  · have := fourierCoeffCube_const_mul c (fun x => u x 0) k
    simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
    rw [this, h.fourier₀ k, fourierCoeffCube_const_mul]
    split_ifs <;> ring
  · have := fourierCoeffCube_const_mul c (fun x => u x 1) k
    simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
    rw [this, h.fourier₁ k, fourierCoeffCube_const_mul]
    split_ifs <;> ring

end OnsagerSQG
