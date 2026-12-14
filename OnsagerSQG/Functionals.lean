/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
  (ORCID 0009-0006-7068-3718; Independent Researcher, Texas, United States)

The kinetic energy `E(t) = ½ ∫_{𝕋^d} |u(t,x)|² dx` and the Casimir functionals
`C_F(t) = ∫_{𝕋^d} F(θ(t,x)) dx`, with their elementary properties.

Prepared with AI assistance from Grok (a writing and checking aid). Benjamin Stanley
Frohman is the sole author. Grok is not an author.
-/

import OnsagerSQG.Holder

namespace OnsagerSQG

open MeasureTheory Set

/-- Squared Euclidean length `|v|² = ∑ v_i²`. -/
def sqNorm {d : ℕ} (v : Pt d) : ℝ := ∑ i, v i ^ 2

/-- Kinetic energy `E(u)(t) = ½ ∫_{[0,1)^d} |u(t,x)|² dx` of a periodic velocity field. -/
noncomputable def kineticEnergy {d : ℕ} (u : ℝ → Pt d → Pt d) (t : ℝ) : ℝ :=
  (1 / 2) * ∫ x in cube d, sqNorm (u t x)

/-- Energy conservation on `[0,T]`: `E(t₁) = E(t₂)` for all `t₁, t₂ ∈ [0,T]`. -/
def EnergyConserved {d : ℕ} (T : ℝ) (u : ℝ → Pt d → Pt d) : Prop :=
  ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, kineticEnergy u t₁ = kineticEnergy u t₂

/-- Casimir functional `C_F(θ)(t) = ∫_{[0,1)^d} F(θ(t,x)) dx`. -/
noncomputable def casimir {d : ℕ} (F : ℝ → ℝ) (θ : ℝ → Pt d → ℝ) (t : ℝ) : ℝ :=
  ∫ x in cube d, F (θ t x)

/-- Conservation of the Casimir `∫ F(θ)` on `[0,T]`. -/
def CasimirConserved {d : ℕ} (F : ℝ → ℝ) (T : ℝ) (θ : ℝ → Pt d → ℝ) : Prop :=
  ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, casimir F θ t₁ = casimir F θ t₂

theorem sqNorm_nonneg {d : ℕ} (v : Pt d) : 0 ≤ sqNorm v :=
  Finset.sum_nonneg fun i _ => sq_nonneg (v i)

theorem sqNorm_smul {d : ℕ} (c : ℝ) (v : Pt d) : sqNorm (c • v) = c ^ 2 * sqNorm v := by
  simp [sqNorm, mul_pow, Finset.mul_sum]

theorem kineticEnergy_nonneg {d : ℕ} (u : ℝ → Pt d → Pt d) (t : ℝ) : 0 ≤ kineticEnergy u t :=
  mul_nonneg (by norm_num) (integral_nonneg fun x => sqNorm_nonneg _)

theorem kineticEnergy_zero {d : ℕ} (t : ℝ) : kineticEnergy (fun _ _ => (0 : Pt d)) t = 0 := by
  simp [kineticEnergy, sqNorm]

/-- Energy is quadratic: `E(c·u) = c² E(u)`. -/
theorem kineticEnergy_smul {d : ℕ} (c : ℝ) (u : ℝ → Pt d → Pt d) (t : ℝ) :
    kineticEnergy (fun s x => c • u s x) t = c ^ 2 * kineticEnergy u t := by
  simp only [kineticEnergy, sqNorm_smul, integral_const_mul]
  ring

/-- Energy conservation is invariant under scaling the field. -/
theorem EnergyConserved.smul {d : ℕ} {T : ℝ} {u : ℝ → Pt d → Pt d} (h : EnergyConserved T u)
    (c : ℝ) : EnergyConserved T (fun s x => c • u s x) := by
  intro t₁ h₁ t₂ h₂
  rw [kineticEnergy_smul, kineticEnergy_smul, h t₁ h₁ t₂ h₂]

/-- The Casimir of a constant `F ≡ c` is `c` (the torus has unit volume). -/
theorem casimir_const {d : ℕ} (c : ℝ) (θ : ℝ → Pt d → ℝ) (t : ℝ) :
    casimir (fun _ => c) θ t = c := by
  simp [casimir, Measure.real, volume_cube]

theorem casimir_const_mul {d : ℕ} (c : ℝ) (F : ℝ → ℝ) (θ : ℝ → Pt d → ℝ) (t : ℝ) :
    casimir (fun s => c * F s) θ t = c * casimir F θ t := by
  simp only [casimir, integral_const_mul]

theorem casimir_add {d : ℕ} {F G : ℝ → ℝ} {θ : ℝ → Pt d → ℝ} {t : ℝ}
    (hF : IntegrableOn (fun x => F (θ t x)) (cube d))
    (hG : IntegrableOn (fun x => G (θ t x)) (cube d)) :
    casimir (fun s => F s + G s) θ t = casimir F θ t + casimir G θ t :=
  integral_add hF hG

theorem casimir_mono {d : ℕ} {F G : ℝ → ℝ} {θ : ℝ → Pt d → ℝ} {t : ℝ}
    (hF : IntegrableOn (fun x => F (θ t x)) (cube d))
    (hG : IntegrableOn (fun x => G (θ t x)) (cube d)) (hFG : ∀ s, F s ≤ G s) :
    casimir F θ t ≤ casimir G θ t :=
  integral_mono hF hG fun _ => hFG _

/-- Conserved Casimirs form a vector space: closed under sums (given integrability on
`[0,T]`) and scalar multiples. -/
theorem CasimirConserved.add {d : ℕ} {F G : ℝ → ℝ} {T : ℝ} {θ : ℝ → Pt d → ℝ}
    (hF : CasimirConserved F T θ) (hG : CasimirConserved G T θ)
    (hFi : ∀ t ∈ Icc 0 T, IntegrableOn (fun x => F (θ t x)) (cube d))
    (hGi : ∀ t ∈ Icc 0 T, IntegrableOn (fun x => G (θ t x)) (cube d)) :
    CasimirConserved (fun s => F s + G s) T θ := by
  intro t₁ h₁ t₂ h₂
  rw [casimir_add (hFi t₁ h₁) (hGi t₁ h₁), casimir_add (hFi t₂ h₂) (hGi t₂ h₂),
    hF t₁ h₁ t₂ h₂, hG t₁ h₁ t₂ h₂]

theorem CasimirConserved.const_mul {d : ℕ} {F : ℝ → ℝ} {T : ℝ} {θ : ℝ → Pt d → ℝ}
    (hF : CasimirConserved F T θ) (c : ℝ) : CasimirConserved (fun s => c * F s) T θ := by
  intro t₁ h₁ t₂ h₂
  rw [casimir_const_mul, casimir_const_mul, hF t₁ h₁ t₂ h₂]

end OnsagerSQG
