/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
  (ORCID 0009-0006-7068-3718; Independent Researcher, Texas, United States)

The two OPEN problems, stated as named `Prop`s (definitions, never theorems):

* (A) `OnsagerEndpointHolder`: a dissipative (energy non-conserving) weak Euler solution on
  `𝕋³` in `C^0_t C^{1/3}_x` exists.
* (B) `SQGCasimirCriticalConservation`: every Casimir `∫ F(θ)` (`F` smooth) is conserved by
  every continuous weak SQG solution in `L^∞_t C^{1/3}_x`.

Neither (A), (B), nor their negations is asserted anywhere in this repository. Also stated as a
named `Prop`, NOT proved here: the Isett / Buckmaster–De Lellis–Székelyhidi–Vicol theorem
(`C^β` for every `β < 1/3`). Proved here: consistency implications between these `Prop`s
(Hölder monotonicity) and Constantin–E–Titi-type conditional conservation theorems whose
analytic inputs (the commutator flux estimate for the mollified field, and convergence of the
mollified energy / Casimir) enter as named `Prop` hypotheses.

Prepared with AI assistance from Grok (a writing and checking aid). Benjamin Stanley
Frohman is the sole author. Grok is not an author.
-/

import OnsagerSQG.SQG

namespace OnsagerSQG

open MeasureTheory Set Filter Topology

/-! ## Mollification (space only) -/

/-- `ρ` is a standard mollifier on `ℝ^d`: smooth, nonnegative, supported in the unit ball,
total mass one. -/
structure IsMollifier {d : ℕ} (ρ : Pt d → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) ρ
  nonneg : ∀ y, 0 ≤ ρ y
  support : ∀ y, 1 ≤ ‖y‖ → ρ y = 0
  mass : ∫ y, ρ y = 1

/-- Spatial mollification `f_ℓ(x) = ∫ ℓ^{-d} ρ(y/ℓ) f(x − y) dy`. -/
noncomputable def mollify {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (ρ : Pt d → ℝ) (ℓ : ℝ) (f : Pt d → Y) (x : Pt d) : Y :=
  ∫ y, ((ℓ ^ d)⁻¹ * ρ (ℓ⁻¹ • y)) • f (x - y)

/-! ## The Euler side: problem (A) -/

/-- A dissipative (energy non-conserving) weak Euler solution on `𝕋³` exists in
`C^0_t C^β_x`: some `T > 0` and a jointly continuous weak solution `u` on `(0,T) × 𝕋³` with
a uniform-in-time spatial `C^β` bound whose kinetic energy is not constant on `[0,T]`. -/
def DissipativeHolderEulerExists (β : ℝ) : Prop :=
  ∃ T : ℝ, 0 < T ∧ ∃ u : ℝ → Pt 3 → Pt 3, IsWeakEuler 3 T u ∧
    Continuous (fun p : ℝ × Pt 3 => u p.1 p.2) ∧ UniformSpatialHolder β T u ∧
    ¬ EnergyConserved T u

/-- OPEN PROBLEM (A), the Onsager endpoint in Hölder space: a dissipative weak Euler solution
on `𝕋³` exists in `C^0_t C^{1/3}_x`. A definition only; NOT proved or disproved here. -/
def OnsagerEndpointHolder : Prop := DissipativeHolderEulerExists (1 / 3)

/-- LITERATURE RESULT, NOT PROVED HERE (Isett 2018, Ann. Math.; Buckmaster–De Lellis–
Székelyhidi–Vicol 2019, CPAM): for every `0 < β < 1/3` a dissipative weak Euler solution exists
in `C^β`. Stated only so that implications can be proved; it is never used as an axiom. -/
def IsettBDSVTheorem : Prop :=
  ∀ β : ℝ, 0 < β → β < 1 / 3 → DissipativeHolderEulerExists β

/-- Monotonicity: a dissipative solution in `C^α` is one in `C^β` for `0 ≤ β ≤ α`
(continuous periodic fields are bounded, so Hölder classes on the torus decrease in `α`). -/
theorem DissipativeHolderEulerExists.mono {α β : ℝ} (hβ : 0 ≤ β) (hβα : β ≤ α)
    (h : DissipativeHolderEulerExists α) : DissipativeHolderEulerExists β := by
  obtain ⟨T, hT, u, hE, hc, hH, hdiss⟩ := h
  exact ⟨T, hT, u, hE, hc, hH.mono_exponent hβ hβα hc hE.periodic, hdiss⟩

/-- Consistency check: the open endpoint statement (A) would imply the known
Isett / BDSV range. (This proves neither (A) nor the Isett–BDSV theorem.) -/
theorem onsagerEndpoint_implies_isettBDSV : OnsagerEndpointHolder → IsettBDSVTheorem :=
  fun h _ hβ hβ3 => h.mono hβ.le hβ3.le

/-- Named analytic hypothesis (Constantin–E–Titi commutator estimate, NOT proved here): for
every weak Euler solution `u` on `𝕋³` in `C^0_t C^α_x`, the energies of the spatial
mollifications `u_ℓ = u * ρ_ℓ` vary on `[0,T]` by at most `C ℓ^{3α−1}`, `0 < ℓ ≤ 1`
(from `d/dt E(u_ℓ) = ∫ ∇u_ℓ : ((u ⊗ u)_ℓ − u_ℓ ⊗ u_ℓ)`). -/
def CETCommutatorEstimate (α : ℝ) (ρ : Pt 3 → ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ u : ℝ → Pt 3 → Pt 3, IsWeakEuler 3 T u →
    Continuous (fun p : ℝ × Pt 3 => u p.1 p.2) → UniformSpatialHolder α T u →
    ∃ C : ℝ, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 → ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
      |kineticEnergy (fun s => mollify ρ ℓ (u s)) t₂ -
        kineticEnergy (fun s => mollify ρ ℓ (u s)) t₁| ≤ C * ℓ ^ (3 * α - 1)

/-- Named analytic hypothesis (mollifier convergence, NOT proved here): for a continuous
periodic field, `E(u_ℓ)(t) → E(u)(t)` as `ℓ → 0⁺`. -/
def MollifiedEnergyConverges (ρ : Pt 3 → ℝ) : Prop :=
  ∀ u : ℝ → Pt 3 → Pt 3, Continuous (fun p : ℝ × Pt 3 => u p.1 p.2) →
    (∀ t, IsPeriodic (u t)) → ∀ t : ℝ,
      Tendsto (fun ℓ => kineticEnergy (fun s => mollify ρ ℓ (u s)) t) (𝓝[>] 0)
        (𝓝 (kineticEnergy u t))

/-- The limit argument behind Onsager's conjecture, positive direction: if a family of
regularised quantities converges to `E` at `t₁, t₂` and its increments are `O(ℓ^p)` with
`p > 0`, then `E(t₁) = E(t₂)`. -/
theorem eq_of_regularized_increment_bound {E : ℝ → ℝ} {Eℓ : ℝ → ℝ → ℝ} {p C t₁ t₂ : ℝ}
    (hp : 0 < p)
    (h₁ : Tendsto (fun ℓ => Eℓ ℓ t₁) (𝓝[>] 0) (𝓝 (E t₁)))
    (h₂ : Tendsto (fun ℓ => Eℓ ℓ t₂) (𝓝[>] 0) (𝓝 (E t₂)))
    (hinc : ∀ ℓ, 0 < ℓ → ℓ ≤ 1 → |Eℓ ℓ t₂ - Eℓ ℓ t₁| ≤ C * ℓ ^ p) : E t₁ = E t₂ := by
  have hL : Tendsto (fun ℓ => |Eℓ ℓ t₂ - Eℓ ℓ t₁|) (𝓝[>] 0) (𝓝 |E t₂ - E t₁|) :=
    (h₂.sub h₁).abs
  have hpow : Tendsto (fun ℓ : ℝ => ℓ ^ p) (𝓝 0) (𝓝 ((0 : ℝ) ^ p)) :=
    (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto
  rw [Real.zero_rpow hp.ne'] at hpow
  have hR : Tendsto (fun ℓ : ℝ => C * ℓ ^ p) (𝓝[>] 0) (𝓝 (C * 0)) :=
    (hpow.mono_left nhdsWithin_le_nhds).const_mul C
  have hev : ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), |Eℓ ℓ t₂ - Eℓ ℓ t₁| ≤ C * ℓ ^ p := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ℓ hℓ using hinc ℓ hℓ.1 hℓ.2
  have hle := le_of_tendsto_of_tendsto hL hR hev
  rw [mul_zero] at hle
  have h0 : |E t₂ - E t₁| = 0 := le_antisymm hle (abs_nonneg _)
  linarith [abs_eq_zero.mp h0]

/-- Constantin–E–Titi, conditional form: assuming the commutator estimate and mollifier
convergence (named hypotheses), every weak Euler solution on `𝕋³` in `C^0_t C^α_x` with
`α > 1/3` conserves energy. At `α = 1/3` the exponent `3α − 1` vanishes and no conclusion
follows, which is exactly why the endpoint (A) is open. -/
theorem energyConserved_of_CET {α : ℝ} {ρ : Pt 3 → ℝ} (hCET : CETCommutatorEstimate α ρ)
    (hconv : MollifiedEnergyConverges ρ) (hα : 1 / 3 < α) {T : ℝ} (hT : 0 < T)
    {u : ℝ → Pt 3 → Pt 3} (hE : IsWeakEuler 3 T u)
    (hc : Continuous (fun p : ℝ × Pt 3 => u p.1 p.2)) (hH : UniformSpatialHolder α T u) :
    EnergyConserved T u := by
  obtain ⟨C, hC⟩ := hCET T hT u hE hc hH
  intro t₁ h₁ t₂ h₂
  exact eq_of_regularized_increment_bound (E := kineticEnergy u)
    (Eℓ := fun ℓ t => kineticEnergy (fun s => mollify ρ ℓ (u s)) t) (by linarith)
    (hconv u hc hE.periodic t₁) (hconv u hc hE.periodic t₂)
    (fun ℓ hℓ hℓ1 => hC ℓ hℓ hℓ1 t₁ h₁ t₂ h₂)

/-- Conditional rigidity above the threshold: under the same named hypotheses there is no
dissipative weak Euler solution in `C^0_t C^α_x` for `α > 1/3`. (Says nothing about
`α = 1/3`.) -/
theorem not_dissipativeHolderEulerExists_of_CET {α : ℝ} {ρ : Pt 3 → ℝ}
    (hCET : CETCommutatorEstimate α ρ) (hconv : MollifiedEnergyConverges ρ) (hα : 1 / 3 < α) :
    ¬ DissipativeHolderEulerExists α := by
  rintro ⟨T, hT, u, hE, hc, hH, hdiss⟩
  exact hdiss (energyConserved_of_CET hCET hconv hα hT hE hc hH)

/-! ## The SQG side: problem (B) -/

/-- Casimir conservation for weak SQG at regularity `α`: for every `T > 0`, every
continuous weak SQG solution in `L^∞_t C^α_x` on `[0,T]` conserves `∫ F(θ)` for every
smooth `F`. -/
def SQGCasimirConservationAt (α : ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ (θ : ℝ → Pt 2 → ℝ) (u : ℝ → Pt 2 → Pt 2), IsWeakSQG T θ u →
    Continuous (fun p : ℝ × Pt 2 => θ p.1 p.2) → UniformSpatialHolder α T θ →
    ∀ F : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) F → CasimirConserved F T θ

/-- OPEN PROBLEM (B): at the critical `1/3` threshold, every Casimir `∫ F(θ)` is conserved
by every continuous weak SQG solution in `L^∞_t C^{1/3}_x`. A definition only; NOT proved or
disproved here. -/
def SQGCasimirCriticalConservation : Prop := SQGCasimirConservationAt (1 / 3)

/-- Monotonicity: conservation at regularity `β` implies conservation at every `α ≥ β ≥ 0`. -/
theorem SQGCasimirConservationAt.mono {α β : ℝ} (hβ : 0 ≤ β) (hβα : β ≤ α)
    (h : SQGCasimirConservationAt β) : SQGCasimirConservationAt α := by
  intro T hT θ u hS hc hH F hF
  exact h T hT θ u hS hc
    (hH.mono_exponent hβ hβα hc fun t => (hS.riesz t).periodic_θ) F hF

/-- Consistency check: the open critical statement (B) would imply conservation for every
`α ≥ 1/3`. (This proves neither.) -/
theorem sqgCasimirCritical_implies_above (h : SQGCasimirCriticalConservation) {α : ℝ}
    (hα : 1 / 3 ≤ α) : SQGCasimirConservationAt α :=
  SQGCasimirConservationAt.mono (by norm_num) hα h

/-- Named analytic hypothesis (CET-type commutator estimate for SQG, NOT proved here): for
every continuous weak SQG solution in `L^∞_t C^α_x` the Casimir of the mollified scalar
`θ_ℓ` varies on `[0,T]` by at most `C ℓ^{3α−1}` (from
`d/dt ∫ F(θ_ℓ) = ∫ F''(θ_ℓ) ∇θ_ℓ · ((uθ)_ℓ − u_ℓ θ_ℓ)`). -/
def SQGCasimirCommutatorEstimate (α : ℝ) (ρ : Pt 2 → ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ (θ : ℝ → Pt 2 → ℝ) (u : ℝ → Pt 2 → Pt 2), IsWeakSQG T θ u →
    Continuous (fun p : ℝ × Pt 2 => θ p.1 p.2) → UniformSpatialHolder α T θ →
    ∃ C : ℝ, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 → ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
      |casimir F (fun s => mollify ρ ℓ (θ s)) t₂ -
        casimir F (fun s => mollify ρ ℓ (θ s)) t₁| ≤ C * ℓ ^ (3 * α - 1)

/-- Named analytic hypothesis (NOT proved here): for continuous periodic `θ`,
`∫ F(θ_ℓ(t)) → ∫ F(θ(t))` as `ℓ → 0⁺`. -/
def MollifiedCasimirConverges (ρ : Pt 2 → ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ θ : ℝ → Pt 2 → ℝ, Continuous (fun p : ℝ × Pt 2 => θ p.1 p.2) →
    (∀ t, IsPeriodic (θ t)) → ∀ t : ℝ,
      Tendsto (fun ℓ => casimir F (fun s => mollify ρ ℓ (θ s)) t) (𝓝[>] 0)
        (𝓝 (casimir F θ t))

/-- CET-type conditional conservation for SQG: assuming the two named hypotheses, a
continuous weak SQG solution in `L^∞_t C^α_x` with `α > 1/3` conserves `∫ F(θ)`.
At `α = 1/3` no conclusion follows; that endpoint is problem (B). -/
theorem casimirConserved_of_commutator {α : ℝ} {ρ : Pt 2 → ℝ} {F : ℝ → ℝ}
    (hcomm : SQGCasimirCommutatorEstimate α ρ F) (hconv : MollifiedCasimirConverges ρ F)
    (hα : 1 / 3 < α) {T : ℝ} (hT : 0 < T) {θ : ℝ → Pt 2 → ℝ} {u : ℝ → Pt 2 → Pt 2}
    (hS : IsWeakSQG T θ u) (hc : Continuous (fun p : ℝ × Pt 2 => θ p.1 p.2))
    (hH : UniformSpatialHolder α T θ) : CasimirConserved F T θ := by
  obtain ⟨C, hC⟩ := hcomm T hT θ u hS hc hH
  have hp : ∀ t, IsPeriodic (θ t) := fun t => (hS.riesz t).periodic_θ
  intro t₁ h₁ t₂ h₂
  exact eq_of_regularized_increment_bound (E := casimir F θ)
    (Eℓ := fun ℓ t => casimir F (fun s => mollify ρ ℓ (θ s)) t) (by linarith)
    (hconv θ hc hp t₁) (hconv θ hc hp t₂) (fun ℓ hℓ hℓ1 => hC ℓ hℓ hℓ1 t₁ h₁ t₂ h₂)

/-- Conditional conservation for SQG above the threshold, for all smooth `F` at once:
if the named hypotheses hold for every smooth `F` at some `α > 1/3`, then
`SQGCasimirConservationAt α` holds. (Says nothing about `α = 1/3`.) -/
theorem sqgCasimirConservationAt_of_commutator {α : ℝ} {ρ : Pt 2 → ℝ}
    (hcomm : ∀ F : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) F → SQGCasimirCommutatorEstimate α ρ F)
    (hconv : ∀ F : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) F → MollifiedCasimirConverges ρ F)
    (hα : 1 / 3 < α) : SQGCasimirConservationAt α :=
  fun _ hT _ _ hS hc hH F hF =>
    casimirConserved_of_commutator (hcomm F hF) (hconv F hF) hα hT hS hc hH

end OnsagerSQG
