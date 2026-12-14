/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
  (ORCID 0009-0006-7068-3718; Independent Researcher, Texas, United States)

The periodic setting: functions on `ℝ^d` (coordinates `Fin d → ℝ`) that are `ℤ^d`-periodic,
i.e. functions on the flat torus `𝕋^d = ℝ^d / ℤ^d`, the fundamental cube `[0,1)^d`, the
space-time slab `(0,T) × [0,1)^d`, partial derivatives, and smooth periodic test functions.

Prepared with AI assistance from Grok (a writing and checking aid). Benjamin Stanley
Frohman is the sole author. Grok is not an author.
-/

import Mathlib

namespace OnsagerSQG

open MeasureTheory Set

/-- Points of `ℝ^d`, written as coordinate functions `Fin d → ℝ` (Mathlib's sup norm and the
product Lebesgue measure). -/
abbrev Pt (d : ℕ) := Fin d → ℝ

/-- The integer lattice vector `k ∈ ℤ^d` as a point of `ℝ^d`. -/
def intVec {d : ℕ} (k : Fin d → ℤ) : Pt d := fun i => (k i : ℝ)

/-- `f` is `ℤ^d`-periodic, i.e. it is a function on the flat torus `𝕋^d = ℝ^d / ℤ^d`. -/
def IsPeriodic {d : ℕ} {Y : Type*} (f : Pt d → Y) : Prop :=
  ∀ (x : Pt d) (k : Fin d → ℤ), f (x + intVec k) = f x

/-- The fundamental cube `[0,1)^d` (a fundamental domain of `𝕋^d`). -/
def cube (d : ℕ) : Set (Pt d) := Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) 1)

/-- The space-time slab `(0,T) × [0,1)^d`. -/
def slab (d : ℕ) (T : ℝ) : Set (ℝ × Pt d) := Set.Ioo 0 T ×ˢ cube d

/-- The fundamental cube has Lebesgue measure one (the torus has unit volume). -/
theorem volume_cube (d : ℕ) : volume (cube d) = 1 := by
  rw [cube, volume_pi_pi]
  simp [Real.volume_Ico]

/-- Partial derivative `∂_j f (x)` of a scalar field. -/
noncomputable def partialDeriv {d : ℕ} (j : Fin d) (f : Pt d → ℝ) (x : Pt d) : ℝ :=
  fderiv ℝ f x (Pi.single j 1)

/-- Time derivative `∂_t f (t, x)`. -/
noncomputable def timeDeriv {d : ℕ} (f : ℝ → Pt d → ℝ) (t : ℝ) (x : Pt d) : ℝ :=
  deriv (fun s => f s x) t

/-- Divergence `div φ = ∑_i ∂_i φ_i` of a vector field. -/
noncomputable def divergence {d : ℕ} (φ : Pt d → Pt d) (x : Pt d) : ℝ :=
  ∑ i, partialDeriv i (fun y => φ y i) x

/-- A scalar space-time test function on `(0,T) × 𝕋^d`: smooth (`C^∞`) in `(t,x)`,
`ℤ^d`-periodic in `x`, and supported in time in a compact subinterval `[a,b] ⊂ (0,T)`. -/
structure IsTestScalar {d : ℕ} (T : ℝ) (ψ : ℝ → Pt d → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pt d => ψ p.1 p.2)
  periodic : ∀ t, IsPeriodic (ψ t)
  compactTime : ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ b < T ∧ ∀ t x, (t < a ∨ b < t) → ψ t x = 0

/-- A divergence-free vector test field on `(0,T) × 𝕋^d`: every component is a test scalar
and `div φ(t, ·) = 0` pointwise. -/
structure IsDivFreeTestField {d : ℕ} (T : ℝ) (φ : ℝ → Pt d → Pt d) : Prop where
  comp : ∀ i, IsTestScalar T (fun t x => φ t x i)
  divFree : ∀ t x, divergence (φ t) x = 0

end OnsagerSQG
