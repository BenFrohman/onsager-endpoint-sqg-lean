/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib
import OnsagerSQG

/-!
# Truth Gate: the semantics lock for paper/onsager-endpoint-sqg-preprint.tex

Each lock entry <id> has paper_claim_<id>, an independent transcription that uses the paper's quoted structure
declarations (Pt, cube, IsPeriodic, IsWeakEuler, IsWeakSQG, mollify) as vocabulary but writes every derived notion out:
the Holder bound is the explicit inequality dist (u t x) (u t y) <= C * dist x y ^ alpha, kinetic energy and Casimirs are the
explicit integrals over the unit cube, conservation is equality of those integrals at all times of [0,T], the commutator
estimate and the mollifier-convergence assumptions are written out in full, and positive (semi)definiteness is the explicit
quadratic form. It never refers to the development's names for them (DissipativeHolderEulerExists, OnsagerEndpointHolder,
IsettBDSVTheorem, UniformSpatialHolder, HolderSemibound, EnergyConserved, kineticEnergy, CETCommutatorEstimate, ...).
Its doc comment carries the verbatim quote, the paper path and its sha256. formal_claim_<id> is the type of the Lean theorem;
intended_correspondence_<id> is proved in both directions (never Iff.rfl); the public theorem <id>_locked is obtained only as
(intended_correspondence_<id>).mp of the Lean theorem.

OPEN PROBLEMS STAY OPEN. Problem (A), the Onsager endpoint in Holder space, and problem (B), critical SQG Casimir
conservation, are named Props (OnsagerEndpointHolder, SQGCasimirCriticalConservation). Neither they nor their negations are
asserted anywhere. Locked entries about them are consistency implications only (endpoint_isett, sqg_critical_above), and the
conditional entries (cet_energy, cet_rigidity, sqg_cet, sqg_all, geometric_psd) keep every analytic input (commutator estimate,
mollifier convergence, geometric lemma) as an explicit hypothesis on both sides; none concludes anything at alpha = 1/3.

Scope (11 entries): the conditional and consistency theorems and two unconditional Holder / positivity statements. The
remaining theorems of the axiom table (algebra of Holder seminorms, energy and Casimir bookkeeping, traceless parts, the
Euler-Reynolds equivalence, Fourier linearity, the abstract limit lemma) are certified by CI but not locked here.

Approval: all entries are approved under the standing rule of 2026-12-15 (recorded in truth-gate.lock.json, field
approval), after checking the paper against the proven Lean statements.
-/

namespace OnsagerSQGTruthGate

open MeasureTheory Set Filter Topology Matrix OnsagerSQG

-- BEGIN PAPER TRANSCRIPTION

/-- Monotonicity of dissipative Holder Euler solutions in the exponent; no existence claim.
@paper: paper/onsager-endpoint-sqg-preprint.tex
@sha256: 194f81e27e57314f0aa06a1b44abcfdfa56d2db4a2001222066ea203b43fd297
@quote: "Monotonicity: a dissipative solution in `C^α` is one in `C^β` for `0 ≤ β ≤ α`" -/
def paper_claim_euler_mono : Prop :=
  ∀ α β : ℝ, 0 ≤ β → β ≤ α → (∃ T : ℝ, 0 < T ∧ ∃ u : ℝ → Pt 3 → Pt 3, IsWeakEuler 3 T u ∧ Continuous (fun p : ℝ × Pt 3 => u p.1 p.2) ∧ (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x y : Pt 3, dist (u t x) (u t y) ≤ C * dist x y ^ (α)) ∧ ¬ (∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, (1 / 2) * ∫ x in cube 3, ∑ i, u t₁ x i ^ 2 = (1 / 2) * ∫ x in cube 3, ∑ i, u t₂ x i ^ 2)) → (∃ T : ℝ, 0 < T ∧ ∃ u : ℝ → Pt 3 → Pt 3, IsWeakEuler 3 T u ∧ Continuous (fun p : ℝ × Pt 3 => u p.1 p.2) ∧ (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x y : Pt 3, dist (u t x) (u t y) ≤ C * dist x y ^ (β)) ∧ ¬ (∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, (1 / 2) * ∫ x in cube 3, ∑ i, u t₁ x i ^ 2 = (1 / 2) * ∫ x in cube 3, ∑ i, u t₂ x i ^ 2))

/-- Consistency only: if (A) holds then the Isett/BDSV-form statement holds. Neither is asserted.
@paper: paper/onsager-endpoint-sqg-preprint.tex
@sha256: 194f81e27e57314f0aa06a1b44abcfdfa56d2db4a2001222066ea203b43fd297
@quote: "Consistency check: the open endpoint statement (A) would imply the known" -/
def paper_claim_endpoint_isett : Prop :=
  (∃ T : ℝ, 0 < T ∧ ∃ u : ℝ → Pt 3 → Pt 3, IsWeakEuler 3 T u ∧ Continuous (fun p : ℝ × Pt 3 => u p.1 p.2) ∧ (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x y : Pt 3, dist (u t x) (u t y) ≤ C * dist x y ^ ((1 : ℝ) / 3)) ∧ ¬ (∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, (1 / 2) * ∫ x in cube 3, ∑ i, u t₁ x i ^ 2 = (1 / 2) * ∫ x in cube 3, ∑ i, u t₂ x i ^ 2)) → ∀ β : ℝ, 0 < β → β < 1 / 3 → (∃ T : ℝ, 0 < T ∧ ∃ u : ℝ → Pt 3 → Pt 3, IsWeakEuler 3 T u ∧ Continuous (fun p : ℝ × Pt 3 => u p.1 p.2) ∧ (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x y : Pt 3, dist (u t x) (u t y) ≤ C * dist x y ^ (β)) ∧ ¬ (∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, (1 / 2) * ∫ x in cube 3, ∑ i, u t₁ x i ^ 2 = (1 / 2) * ∫ x in cube 3, ∑ i, u t₂ x i ^ 2))

/-- Constantin-E-Titi, conditional form: above 1/3, under the two named hypotheses, energy is conserved.
@paper: paper/onsager-endpoint-sqg-preprint.tex
@sha256: 194f81e27e57314f0aa06a1b44abcfdfa56d2db4a2001222066ea203b43fd297
@quote: "Constantin–E–Titi, conditional form: assuming the commutator estimate and mollifier" -/
def paper_claim_cet_energy : Prop :=
  ∀ (α : ℝ) (ρ : Pt 3 → ℝ),
    (∀ T : ℝ, 0 < T → ∀ u : ℝ → Pt 3 → Pt 3, IsWeakEuler 3 T u → Continuous (fun p : ℝ × Pt 3 => u p.1 p.2) → (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x y : Pt 3, dist (u t x) (u t y) ≤ C * dist x y ^ (α)) →
      ∃ C : ℝ, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 → ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
        |((1 / 2) * ∫ x in cube 3, ∑ i, mollify ρ ℓ (u t₂) x i ^ 2) - ((1 / 2) * ∫ x in cube 3, ∑ i, mollify ρ ℓ (u t₁) x i ^ 2)| ≤ C * ℓ ^ (3 * α - 1)) →
    (∀ u : ℝ → Pt 3 → Pt 3, Continuous (fun p : ℝ × Pt 3 => u p.1 p.2) → (∀ t, IsPeriodic (u t)) → ∀ t : ℝ,
      Tendsto (fun ℓ => (1 / 2) * ∫ x in cube 3, ∑ i, mollify ρ ℓ (u t) x i ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds ((1 / 2) * ∫ x in cube 3, ∑ i, u t x i ^ 2))) → 1 / 3 < α →
    ∀ T : ℝ, 0 < T → ∀ u : ℝ → Pt 3 → Pt 3, IsWeakEuler 3 T u → Continuous (fun p : ℝ × Pt 3 => u p.1 p.2) → (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x y : Pt 3, dist (u t x) (u t y) ≤ C * dist x y ^ (α)) →
      (∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, (1 / 2) * ∫ x in cube 3, ∑ i, u t₁ x i ^ 2 = (1 / 2) * ∫ x in cube 3, ∑ i, u t₂ x i ^ 2)

/-- Conditional rigidity above 1/3: under the two named hypotheses, no dissipative solution exists.
@paper: paper/onsager-endpoint-sqg-preprint.tex
@sha256: 194f81e27e57314f0aa06a1b44abcfdfa56d2db4a2001222066ea203b43fd297
@quote: "Conditional rigidity above the threshold: under the same named hypotheses there is no" -/
def paper_claim_cet_rigidity : Prop :=
  ∀ (α : ℝ) (ρ : Pt 3 → ℝ),
    (∀ T : ℝ, 0 < T → ∀ u : ℝ → Pt 3 → Pt 3, IsWeakEuler 3 T u → Continuous (fun p : ℝ × Pt 3 => u p.1 p.2) → (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x y : Pt 3, dist (u t x) (u t y) ≤ C * dist x y ^ (α)) →
      ∃ C : ℝ, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 → ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
        |((1 / 2) * ∫ x in cube 3, ∑ i, mollify ρ ℓ (u t₂) x i ^ 2) - ((1 / 2) * ∫ x in cube 3, ∑ i, mollify ρ ℓ (u t₁) x i ^ 2)| ≤ C * ℓ ^ (3 * α - 1)) →
    (∀ u : ℝ → Pt 3 → Pt 3, Continuous (fun p : ℝ × Pt 3 => u p.1 p.2) → (∀ t, IsPeriodic (u t)) → ∀ t : ℝ,
      Tendsto (fun ℓ => (1 / 2) * ∫ x in cube 3, ∑ i, mollify ρ ℓ (u t) x i ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds ((1 / 2) * ∫ x in cube 3, ∑ i, u t x i ^ 2))) → 1 / 3 < α → ¬ (∃ T : ℝ, 0 < T ∧ ∃ u : ℝ → Pt 3 → Pt 3, IsWeakEuler 3 T u ∧ Continuous (fun p : ℝ × Pt 3 => u p.1 p.2) ∧ (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x y : Pt 3, dist (u t x) (u t y) ≤ C * dist x y ^ (α)) ∧ ¬ (∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, (1 / 2) * ∫ x in cube 3, ∑ i, u t₁ x i ^ 2 = (1 / 2) * ∫ x in cube 3, ∑ i, u t₂ x i ^ 2))

/-- Monotonicity of SQG Casimir conservation in the exponent; no conservation claim.
@paper: paper/onsager-endpoint-sqg-preprint.tex
@sha256: 194f81e27e57314f0aa06a1b44abcfdfa56d2db4a2001222066ea203b43fd297
@quote: "Monotonicity: conservation at regularity `β` implies conservation at every `α ≥ β ≥ 0`." -/
def paper_claim_sqg_mono : Prop :=
  ∀ α β : ℝ, 0 ≤ β → β ≤ α → (∀ T : ℝ, 0 < T → ∀ (θ : ℝ → Pt 2 → ℝ) (u : ℝ → Pt 2 → Pt 2), IsWeakSQG T θ u → Continuous (fun p : ℝ × Pt 2 => θ p.1 p.2) → (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x y : Pt 2, dist (θ t x) (θ t y) ≤ C * dist x y ^ (β)) →
      ∀ F : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) F → ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∫ x in cube 2, F (θ t₁ x) = ∫ x in cube 2, F (θ t₂ x)) → (∀ T : ℝ, 0 < T → ∀ (θ : ℝ → Pt 2 → ℝ) (u : ℝ → Pt 2 → Pt 2), IsWeakSQG T θ u → Continuous (fun p : ℝ × Pt 2 => θ p.1 p.2) → (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x y : Pt 2, dist (θ t x) (θ t y) ≤ C * dist x y ^ (α)) →
      ∀ F : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) F → ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∫ x in cube 2, F (θ t₁ x) = ∫ x in cube 2, F (θ t₂ x))

/-- Consistency only: if (B) holds then Casimir conservation holds at every exponent at least 1/3.
@paper: paper/onsager-endpoint-sqg-preprint.tex
@sha256: 194f81e27e57314f0aa06a1b44abcfdfa56d2db4a2001222066ea203b43fd297
@quote: "Consistency check: the open critical statement (B) would imply conservation for every" -/
def paper_claim_sqg_critical_above : Prop :=
  (∀ T : ℝ, 0 < T → ∀ (θ : ℝ → Pt 2 → ℝ) (u : ℝ → Pt 2 → Pt 2), IsWeakSQG T θ u → Continuous (fun p : ℝ × Pt 2 => θ p.1 p.2) → (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x y : Pt 2, dist (θ t x) (θ t y) ≤ C * dist x y ^ ((1 : ℝ) / 3)) →
      ∀ F : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) F → ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∫ x in cube 2, F (θ t₁ x) = ∫ x in cube 2, F (θ t₂ x)) → ∀ α : ℝ, 1 / 3 ≤ α → (∀ T : ℝ, 0 < T → ∀ (θ : ℝ → Pt 2 → ℝ) (u : ℝ → Pt 2 → Pt 2), IsWeakSQG T θ u → Continuous (fun p : ℝ × Pt 2 => θ p.1 p.2) → (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x y : Pt 2, dist (θ t x) (θ t y) ≤ C * dist x y ^ (α)) →
      ∀ F : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) F → ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∫ x in cube 2, F (θ t₁ x) = ∫ x in cube 2, F (θ t₂ x))

/-- CET-type conditional conservation for SQG above 1/3 under the two named hypotheses.
@paper: paper/onsager-endpoint-sqg-preprint.tex
@sha256: 194f81e27e57314f0aa06a1b44abcfdfa56d2db4a2001222066ea203b43fd297
@quote: "CET-type conditional conservation for SQG: assuming the two named hypotheses, a" -/
def paper_claim_sqg_cet : Prop :=
  ∀ (α : ℝ) (ρ : Pt 2 → ℝ) (F : ℝ → ℝ),
    (∀ T : ℝ, 0 < T → ∀ (θ : ℝ → Pt 2 → ℝ) (u : ℝ → Pt 2 → Pt 2), IsWeakSQG T θ u → Continuous (fun p : ℝ × Pt 2 => θ p.1 p.2) → (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x y : Pt 2, dist (θ t x) (θ t y) ≤ C * dist x y ^ (α)) →
      ∃ C : ℝ, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 → ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
        |(∫ x in cube 2, F (mollify ρ ℓ (θ t₂) x)) - (∫ x in cube 2, F (mollify ρ ℓ (θ t₁) x))| ≤ C * ℓ ^ (3 * α - 1)) →
    (∀ θ : ℝ → Pt 2 → ℝ, Continuous (fun p : ℝ × Pt 2 => θ p.1 p.2) → (∀ t, IsPeriodic (θ t)) → ∀ t : ℝ,
      Tendsto (fun ℓ => ∫ x in cube 2, F (mollify ρ ℓ (θ t) x)) (nhdsWithin 0 (Ioi 0)) (nhds (∫ x in cube 2, F (θ t x)))) → 1 / 3 < α →
    ∀ T : ℝ, 0 < T → ∀ (θ : ℝ → Pt 2 → ℝ) (u : ℝ → Pt 2 → Pt 2), IsWeakSQG T θ u → Continuous (fun p : ℝ × Pt 2 => θ p.1 p.2) → (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x y : Pt 2, dist (θ t x) (θ t y) ≤ C * dist x y ^ (α)) →
      ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∫ x in cube 2, F (θ t₁ x) = ∫ x in cube 2, F (θ t₂ x)

/-- Conditional SQG Casimir conservation above 1/3 for every smooth F.
@paper: paper/onsager-endpoint-sqg-preprint.tex
@sha256: 194f81e27e57314f0aa06a1b44abcfdfa56d2db4a2001222066ea203b43fd297
@quote: "Conditional conservation for SQG above the threshold, for all smooth `F` at once:" -/
def paper_claim_sqg_all : Prop :=
  ∀ (α : ℝ) (ρ : Pt 2 → ℝ),
    (∀ F : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) F → (∀ T : ℝ, 0 < T → ∀ (θ : ℝ → Pt 2 → ℝ) (u : ℝ → Pt 2 → Pt 2), IsWeakSQG T θ u → Continuous (fun p : ℝ × Pt 2 => θ p.1 p.2) → (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x y : Pt 2, dist (θ t x) (θ t y) ≤ C * dist x y ^ (α)) →
      ∃ C : ℝ, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 → ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
        |(∫ x in cube 2, F (mollify ρ ℓ (θ t₂) x)) - (∫ x in cube 2, F (mollify ρ ℓ (θ t₁) x))| ≤ C * ℓ ^ (3 * α - 1))) →
    (∀ F : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) F → (∀ θ : ℝ → Pt 2 → ℝ, Continuous (fun p : ℝ × Pt 2 => θ p.1 p.2) → (∀ t, IsPeriodic (θ t)) → ∀ t : ℝ,
      Tendsto (fun ℓ => ∫ x in cube 2, F (mollify ρ ℓ (θ t) x)) (nhdsWithin 0 (Ioi 0)) (nhds (∫ x in cube 2, F (θ t x))))) → 1 / 3 < α → (∀ T : ℝ, 0 < T → ∀ (θ : ℝ → Pt 2 → ℝ) (u : ℝ → Pt 2 → Pt 2), IsWeakSQG T θ u → Continuous (fun p : ℝ × Pt 2 => θ p.1 p.2) → (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x y : Pt 2, dist (θ t x) (θ t y) ≤ C * dist x y ^ (α)) →
      ∀ F : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) F → ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∫ x in cube 2, F (θ t₁ x) = ∫ x in cube 2, F (θ t₂ x))

/-- Monotonicity of the uniform-in-time spatial Holder bound in the exponent (continuous periodic fields).
@paper: paper/onsager-endpoint-sqg-preprint.tex
@sha256: 194f81e27e57314f0aa06a1b44abcfdfa56d2db4a2001222066ea203b43fd297
@quote: "Monotonicity of `L^∞_t C^α_x` in the exponent for continuous periodic fields:" -/
def paper_claim_holder_mono : Prop :=
  ∀ (d : ℕ) (Y : Type) [SeminormedAddCommGroup Y] (α β T : ℝ) (u : ℝ → Pt d → Y), 0 ≤ β → β ≤ α → Continuous (fun p : ℝ × Pt d => u p.1 p.2) → (∀ t, IsPeriodic (u t)) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x y : Pt d, dist (u t x) (u t y) ≤ C * dist x y ^ (α)) → (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x y : Pt d, dist (u t x) (u t y) ≤ C * dist x y ^ (β))

/-- Every matrix with all entries within r of the identity, with d r < 1, is positive definite.
@paper: paper/onsager-endpoint-sqg-preprint.tex
@sha256: 194f81e27e57314f0aa06a1b44abcfdfa56d2db4a2001222066ea203b43fd297
@quote: "Every matrix in the region `|A − Id|_∞ ≤ r` with `d r < 1` is positive definite" -/
def paper_claim_pd_near_identity : Prop :=
  ∀ (d : ℕ) (r : ℝ) (A : Matrix (Fin d) (Fin d) ℝ),
    (∀ i j, |A i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j| ≤ r) → (d : ℝ) * r < 1 →
    ∀ x : Fin d → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * A i j * x j

/-- Conditional on the geometric lemma: every symmetric matrix in its region is positive semidefinite.
@paper: paper/onsager-endpoint-sqg-preprint.tex
@sha256: 194f81e27e57314f0aa06a1b44abcfdfa56d2db4a2001222066ea203b43fd297
@quote: "Conditional on the geometric lemma: every symmetric matrix in its region is positive" -/
def paper_claim_geometric_psd : Prop :=
  ∀ (d : ℕ) (r₀ : ℝ),
    (0 < r₀ ∧ ∃ (N : ℕ) (ξ : Fin N → Fin d → ℤ) (γ : Fin N → Matrix (Fin d) (Fin d) ℝ → ℝ),
      (∀ k, ξ k ≠ 0) ∧
      (∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (fun A : Fin d → Fin d → ℝ => γ k (Matrix.of A))
        {A | ∀ i j, |Matrix.of A i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j| ≤ r₀}) ∧
      ∀ R : Matrix (Fin d) (Fin d) ℝ, R.IsSymm → (∀ i j, |R i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j| ≤ r₀) →
        R = ∑ k, (γ k R) ^ 2 • (1 - (∑ i, ((ξ k i : ℤ) : ℝ) ^ 2)⁻¹ • vecMulVec (fun i => ((ξ k i : ℤ) : ℝ)) (fun i => ((ξ k i : ℤ) : ℝ)))) →
    ∀ R : Matrix (Fin d) (Fin d) ℝ, R.IsSymm → (∀ i j, |R i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j| ≤ r₀) →
      ∀ x : Fin d → ℝ, 0 ≤ ∑ i, ∑ j, x i * R i j * x j

-- END PAPER TRANSCRIPTION


/-- Statement of the Lean theorem `OnsagerSQG.DissipativeHolderEulerExists.mono`. -/
def formal_claim_euler_mono : Prop :=
  ∀ α β : ℝ, 0 ≤ β → β ≤ α → DissipativeHolderEulerExists α → DissipativeHolderEulerExists β

theorem intended_correspondence_euler_mono : formal_claim_euler_mono ↔ paper_claim_euler_mono := by
  constructor <;> intro h <;> simpa only [formal_claim_euler_mono, paper_claim_euler_mono, OnsagerSQG.DissipativeHolderEulerExists, OnsagerSQG.OnsagerEndpointHolder, OnsagerSQG.IsettBDSVTheorem, OnsagerSQG.UniformSpatialHolder, OnsagerSQG.HolderSemibound, OnsagerSQG.EnergyConserved, OnsagerSQG.kineticEnergy, OnsagerSQG.sqNorm, OnsagerSQG.CETCommutatorEstimate, OnsagerSQG.MollifiedEnergyConverges, OnsagerSQG.SQGCasimirConservationAt, OnsagerSQG.SQGCasimirCriticalConservation, OnsagerSQG.CasimirConserved, OnsagerSQG.casimir, OnsagerSQG.SQGCasimirCommutatorEstimate, OnsagerSQG.MollifiedCasimirConverges, OnsagerSQG.IsPSDQuad, OnsagerSQG.IsPDQuad, OnsagerSQG.NearIdentity, OnsagerSQG.quadForm, OnsagerSQG.GeometricLemma, OnsagerSQG.perpProj, OnsagerSQG.intVec] using h

theorem euler_mono_locked : paper_claim_euler_mono :=
  (intended_correspondence_euler_mono).mp @OnsagerSQG.DissipativeHolderEulerExists.mono

/-- Statement of the Lean theorem `OnsagerSQG.onsagerEndpoint_implies_isettBDSV`. -/
def formal_claim_endpoint_isett : Prop :=
  OnsagerEndpointHolder → IsettBDSVTheorem

theorem intended_correspondence_endpoint_isett : formal_claim_endpoint_isett ↔ paper_claim_endpoint_isett := by
  constructor <;> intro h <;> simpa only [formal_claim_endpoint_isett, paper_claim_endpoint_isett, OnsagerSQG.DissipativeHolderEulerExists, OnsagerSQG.OnsagerEndpointHolder, OnsagerSQG.IsettBDSVTheorem, OnsagerSQG.UniformSpatialHolder, OnsagerSQG.HolderSemibound, OnsagerSQG.EnergyConserved, OnsagerSQG.kineticEnergy, OnsagerSQG.sqNorm, OnsagerSQG.CETCommutatorEstimate, OnsagerSQG.MollifiedEnergyConverges, OnsagerSQG.SQGCasimirConservationAt, OnsagerSQG.SQGCasimirCriticalConservation, OnsagerSQG.CasimirConserved, OnsagerSQG.casimir, OnsagerSQG.SQGCasimirCommutatorEstimate, OnsagerSQG.MollifiedCasimirConverges, OnsagerSQG.IsPSDQuad, OnsagerSQG.IsPDQuad, OnsagerSQG.NearIdentity, OnsagerSQG.quadForm, OnsagerSQG.GeometricLemma, OnsagerSQG.perpProj, OnsagerSQG.intVec] using h

theorem endpoint_isett_locked : paper_claim_endpoint_isett :=
  (intended_correspondence_endpoint_isett).mp @OnsagerSQG.onsagerEndpoint_implies_isettBDSV

/-- Statement of the Lean theorem `OnsagerSQG.energyConserved_of_CET`. -/
def formal_claim_cet_energy : Prop :=
  ∀ (α : ℝ) (ρ : Pt 3 → ℝ), CETCommutatorEstimate α ρ → MollifiedEnergyConverges ρ → 1 / 3 < α →
    ∀ T : ℝ, 0 < T → ∀ u : ℝ → Pt 3 → Pt 3, IsWeakEuler 3 T u → Continuous (fun p : ℝ × Pt 3 => u p.1 p.2) → UniformSpatialHolder α T u →
      EnergyConserved T u

theorem intended_correspondence_cet_energy : formal_claim_cet_energy ↔ paper_claim_cet_energy := by
  constructor <;> intro h <;> simpa only [formal_claim_cet_energy, paper_claim_cet_energy, OnsagerSQG.DissipativeHolderEulerExists, OnsagerSQG.OnsagerEndpointHolder, OnsagerSQG.IsettBDSVTheorem, OnsagerSQG.UniformSpatialHolder, OnsagerSQG.HolderSemibound, OnsagerSQG.EnergyConserved, OnsagerSQG.kineticEnergy, OnsagerSQG.sqNorm, OnsagerSQG.CETCommutatorEstimate, OnsagerSQG.MollifiedEnergyConverges, OnsagerSQG.SQGCasimirConservationAt, OnsagerSQG.SQGCasimirCriticalConservation, OnsagerSQG.CasimirConserved, OnsagerSQG.casimir, OnsagerSQG.SQGCasimirCommutatorEstimate, OnsagerSQG.MollifiedCasimirConverges, OnsagerSQG.IsPSDQuad, OnsagerSQG.IsPDQuad, OnsagerSQG.NearIdentity, OnsagerSQG.quadForm, OnsagerSQG.GeometricLemma, OnsagerSQG.perpProj, OnsagerSQG.intVec] using h

theorem cet_energy_locked : paper_claim_cet_energy :=
  (intended_correspondence_cet_energy).mp @OnsagerSQG.energyConserved_of_CET

/-- Statement of the Lean theorem `OnsagerSQG.not_dissipativeHolderEulerExists_of_CET`. -/
def formal_claim_cet_rigidity : Prop :=
  ∀ (α : ℝ) (ρ : Pt 3 → ℝ), CETCommutatorEstimate α ρ → MollifiedEnergyConverges ρ → 1 / 3 < α → ¬ DissipativeHolderEulerExists α

theorem intended_correspondence_cet_rigidity : formal_claim_cet_rigidity ↔ paper_claim_cet_rigidity := by
  constructor <;> intro h <;> simpa only [formal_claim_cet_rigidity, paper_claim_cet_rigidity, OnsagerSQG.DissipativeHolderEulerExists, OnsagerSQG.OnsagerEndpointHolder, OnsagerSQG.IsettBDSVTheorem, OnsagerSQG.UniformSpatialHolder, OnsagerSQG.HolderSemibound, OnsagerSQG.EnergyConserved, OnsagerSQG.kineticEnergy, OnsagerSQG.sqNorm, OnsagerSQG.CETCommutatorEstimate, OnsagerSQG.MollifiedEnergyConverges, OnsagerSQG.SQGCasimirConservationAt, OnsagerSQG.SQGCasimirCriticalConservation, OnsagerSQG.CasimirConserved, OnsagerSQG.casimir, OnsagerSQG.SQGCasimirCommutatorEstimate, OnsagerSQG.MollifiedCasimirConverges, OnsagerSQG.IsPSDQuad, OnsagerSQG.IsPDQuad, OnsagerSQG.NearIdentity, OnsagerSQG.quadForm, OnsagerSQG.GeometricLemma, OnsagerSQG.perpProj, OnsagerSQG.intVec] using h

theorem cet_rigidity_locked : paper_claim_cet_rigidity :=
  (intended_correspondence_cet_rigidity).mp @OnsagerSQG.not_dissipativeHolderEulerExists_of_CET

/-- Statement of the Lean theorem `OnsagerSQG.SQGCasimirConservationAt.mono`. -/
def formal_claim_sqg_mono : Prop :=
  ∀ α β : ℝ, 0 ≤ β → β ≤ α → SQGCasimirConservationAt β → SQGCasimirConservationAt α

theorem intended_correspondence_sqg_mono : formal_claim_sqg_mono ↔ paper_claim_sqg_mono := by
  constructor <;> intro h <;> simpa only [formal_claim_sqg_mono, paper_claim_sqg_mono, OnsagerSQG.DissipativeHolderEulerExists, OnsagerSQG.OnsagerEndpointHolder, OnsagerSQG.IsettBDSVTheorem, OnsagerSQG.UniformSpatialHolder, OnsagerSQG.HolderSemibound, OnsagerSQG.EnergyConserved, OnsagerSQG.kineticEnergy, OnsagerSQG.sqNorm, OnsagerSQG.CETCommutatorEstimate, OnsagerSQG.MollifiedEnergyConverges, OnsagerSQG.SQGCasimirConservationAt, OnsagerSQG.SQGCasimirCriticalConservation, OnsagerSQG.CasimirConserved, OnsagerSQG.casimir, OnsagerSQG.SQGCasimirCommutatorEstimate, OnsagerSQG.MollifiedCasimirConverges, OnsagerSQG.IsPSDQuad, OnsagerSQG.IsPDQuad, OnsagerSQG.NearIdentity, OnsagerSQG.quadForm, OnsagerSQG.GeometricLemma, OnsagerSQG.perpProj, OnsagerSQG.intVec] using h

theorem sqg_mono_locked : paper_claim_sqg_mono :=
  (intended_correspondence_sqg_mono).mp @OnsagerSQG.SQGCasimirConservationAt.mono

/-- Statement of the Lean theorem `OnsagerSQG.sqgCasimirCritical_implies_above`. -/
def formal_claim_sqg_critical_above : Prop :=
  SQGCasimirCriticalConservation → ∀ α : ℝ, 1 / 3 ≤ α → SQGCasimirConservationAt α

theorem intended_correspondence_sqg_critical_above : formal_claim_sqg_critical_above ↔ paper_claim_sqg_critical_above := by
  constructor <;> intro h <;> simpa only [formal_claim_sqg_critical_above, paper_claim_sqg_critical_above, OnsagerSQG.DissipativeHolderEulerExists, OnsagerSQG.OnsagerEndpointHolder, OnsagerSQG.IsettBDSVTheorem, OnsagerSQG.UniformSpatialHolder, OnsagerSQG.HolderSemibound, OnsagerSQG.EnergyConserved, OnsagerSQG.kineticEnergy, OnsagerSQG.sqNorm, OnsagerSQG.CETCommutatorEstimate, OnsagerSQG.MollifiedEnergyConverges, OnsagerSQG.SQGCasimirConservationAt, OnsagerSQG.SQGCasimirCriticalConservation, OnsagerSQG.CasimirConserved, OnsagerSQG.casimir, OnsagerSQG.SQGCasimirCommutatorEstimate, OnsagerSQG.MollifiedCasimirConverges, OnsagerSQG.IsPSDQuad, OnsagerSQG.IsPDQuad, OnsagerSQG.NearIdentity, OnsagerSQG.quadForm, OnsagerSQG.GeometricLemma, OnsagerSQG.perpProj, OnsagerSQG.intVec] using h

theorem sqg_critical_above_locked : paper_claim_sqg_critical_above :=
  (intended_correspondence_sqg_critical_above).mp @OnsagerSQG.sqgCasimirCritical_implies_above

/-- Statement of the Lean theorem `OnsagerSQG.casimirConserved_of_commutator`. -/
def formal_claim_sqg_cet : Prop :=
  ∀ (α : ℝ) (ρ : Pt 2 → ℝ) (F : ℝ → ℝ), SQGCasimirCommutatorEstimate α ρ F → MollifiedCasimirConverges ρ F → 1 / 3 < α →
    ∀ T : ℝ, 0 < T → ∀ (θ : ℝ → Pt 2 → ℝ) (u : ℝ → Pt 2 → Pt 2), IsWeakSQG T θ u → Continuous (fun p : ℝ × Pt 2 => θ p.1 p.2) → UniformSpatialHolder α T θ →
      CasimirConserved F T θ

theorem intended_correspondence_sqg_cet : formal_claim_sqg_cet ↔ paper_claim_sqg_cet := by
  constructor <;> intro h <;> simpa only [formal_claim_sqg_cet, paper_claim_sqg_cet, OnsagerSQG.DissipativeHolderEulerExists, OnsagerSQG.OnsagerEndpointHolder, OnsagerSQG.IsettBDSVTheorem, OnsagerSQG.UniformSpatialHolder, OnsagerSQG.HolderSemibound, OnsagerSQG.EnergyConserved, OnsagerSQG.kineticEnergy, OnsagerSQG.sqNorm, OnsagerSQG.CETCommutatorEstimate, OnsagerSQG.MollifiedEnergyConverges, OnsagerSQG.SQGCasimirConservationAt, OnsagerSQG.SQGCasimirCriticalConservation, OnsagerSQG.CasimirConserved, OnsagerSQG.casimir, OnsagerSQG.SQGCasimirCommutatorEstimate, OnsagerSQG.MollifiedCasimirConverges, OnsagerSQG.IsPSDQuad, OnsagerSQG.IsPDQuad, OnsagerSQG.NearIdentity, OnsagerSQG.quadForm, OnsagerSQG.GeometricLemma, OnsagerSQG.perpProj, OnsagerSQG.intVec] using h

theorem sqg_cet_locked : paper_claim_sqg_cet :=
  (intended_correspondence_sqg_cet).mp @OnsagerSQG.casimirConserved_of_commutator

/-- Statement of the Lean theorem `OnsagerSQG.sqgCasimirConservationAt_of_commutator`. -/
def formal_claim_sqg_all : Prop :=
  ∀ (α : ℝ) (ρ : Pt 2 → ℝ), (∀ F : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) F → SQGCasimirCommutatorEstimate α ρ F) →
    (∀ F : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) F → MollifiedCasimirConverges ρ F) → 1 / 3 < α → SQGCasimirConservationAt α

theorem intended_correspondence_sqg_all : formal_claim_sqg_all ↔ paper_claim_sqg_all := by
  constructor <;> intro h <;> simpa only [formal_claim_sqg_all, paper_claim_sqg_all, OnsagerSQG.DissipativeHolderEulerExists, OnsagerSQG.OnsagerEndpointHolder, OnsagerSQG.IsettBDSVTheorem, OnsagerSQG.UniformSpatialHolder, OnsagerSQG.HolderSemibound, OnsagerSQG.EnergyConserved, OnsagerSQG.kineticEnergy, OnsagerSQG.sqNorm, OnsagerSQG.CETCommutatorEstimate, OnsagerSQG.MollifiedEnergyConverges, OnsagerSQG.SQGCasimirConservationAt, OnsagerSQG.SQGCasimirCriticalConservation, OnsagerSQG.CasimirConserved, OnsagerSQG.casimir, OnsagerSQG.SQGCasimirCommutatorEstimate, OnsagerSQG.MollifiedCasimirConverges, OnsagerSQG.IsPSDQuad, OnsagerSQG.IsPDQuad, OnsagerSQG.NearIdentity, OnsagerSQG.quadForm, OnsagerSQG.GeometricLemma, OnsagerSQG.perpProj, OnsagerSQG.intVec] using h

theorem sqg_all_locked : paper_claim_sqg_all :=
  (intended_correspondence_sqg_all).mp @OnsagerSQG.sqgCasimirConservationAt_of_commutator

/-- Statement of the Lean theorem `OnsagerSQG.UniformSpatialHolder.mono_exponent`. -/
def formal_claim_holder_mono : Prop :=
  ∀ (d : ℕ) (Y : Type) [SeminormedAddCommGroup Y] (α β T : ℝ) (u : ℝ → Pt d → Y), 0 ≤ β → β ≤ α → Continuous (fun p : ℝ × Pt d => u p.1 p.2) → (∀ t, IsPeriodic (u t)) →
    UniformSpatialHolder α T u → UniformSpatialHolder β T u

theorem intended_correspondence_holder_mono : formal_claim_holder_mono ↔ paper_claim_holder_mono := by
  constructor <;> intro h <;> simpa only [formal_claim_holder_mono, paper_claim_holder_mono, OnsagerSQG.DissipativeHolderEulerExists, OnsagerSQG.OnsagerEndpointHolder, OnsagerSQG.IsettBDSVTheorem, OnsagerSQG.UniformSpatialHolder, OnsagerSQG.HolderSemibound, OnsagerSQG.EnergyConserved, OnsagerSQG.kineticEnergy, OnsagerSQG.sqNorm, OnsagerSQG.CETCommutatorEstimate, OnsagerSQG.MollifiedEnergyConverges, OnsagerSQG.SQGCasimirConservationAt, OnsagerSQG.SQGCasimirCriticalConservation, OnsagerSQG.CasimirConserved, OnsagerSQG.casimir, OnsagerSQG.SQGCasimirCommutatorEstimate, OnsagerSQG.MollifiedCasimirConverges, OnsagerSQG.IsPSDQuad, OnsagerSQG.IsPDQuad, OnsagerSQG.NearIdentity, OnsagerSQG.quadForm, OnsagerSQG.GeometricLemma, OnsagerSQG.perpProj, OnsagerSQG.intVec] using h

theorem holder_mono_locked : paper_claim_holder_mono :=
  (intended_correspondence_holder_mono).mp @OnsagerSQG.UniformSpatialHolder.mono_exponent

/-- Statement of the Lean theorem `OnsagerSQG.isPDQuad_of_nearIdentity`. -/
def formal_claim_pd_near_identity : Prop :=
  ∀ (d : ℕ) (r : ℝ) (A : Matrix (Fin d) (Fin d) ℝ), NearIdentity r A → (d : ℝ) * r < 1 → IsPDQuad A

theorem intended_correspondence_pd_near_identity : formal_claim_pd_near_identity ↔ paper_claim_pd_near_identity := by
  constructor <;> intro h <;> simpa only [formal_claim_pd_near_identity, paper_claim_pd_near_identity, OnsagerSQG.DissipativeHolderEulerExists, OnsagerSQG.OnsagerEndpointHolder, OnsagerSQG.IsettBDSVTheorem, OnsagerSQG.UniformSpatialHolder, OnsagerSQG.HolderSemibound, OnsagerSQG.EnergyConserved, OnsagerSQG.kineticEnergy, OnsagerSQG.sqNorm, OnsagerSQG.CETCommutatorEstimate, OnsagerSQG.MollifiedEnergyConverges, OnsagerSQG.SQGCasimirConservationAt, OnsagerSQG.SQGCasimirCriticalConservation, OnsagerSQG.CasimirConserved, OnsagerSQG.casimir, OnsagerSQG.SQGCasimirCommutatorEstimate, OnsagerSQG.MollifiedCasimirConverges, OnsagerSQG.IsPSDQuad, OnsagerSQG.IsPDQuad, OnsagerSQG.NearIdentity, OnsagerSQG.quadForm, OnsagerSQG.GeometricLemma, OnsagerSQG.perpProj, OnsagerSQG.intVec] using h

theorem pd_near_identity_locked : paper_claim_pd_near_identity :=
  (intended_correspondence_pd_near_identity).mp @OnsagerSQG.isPDQuad_of_nearIdentity

/-- Statement of the Lean theorem `OnsagerSQG.isPSDQuad_of_geometricLemma`. -/
def formal_claim_geometric_psd : Prop :=
  ∀ (d : ℕ) (r₀ : ℝ), GeometricLemma d r₀ → ∀ R : Matrix (Fin d) (Fin d) ℝ, R.IsSymm → NearIdentity r₀ R → IsPSDQuad R

theorem intended_correspondence_geometric_psd : formal_claim_geometric_psd ↔ paper_claim_geometric_psd := by
  constructor <;> intro h <;> simpa only [formal_claim_geometric_psd, paper_claim_geometric_psd, OnsagerSQG.DissipativeHolderEulerExists, OnsagerSQG.OnsagerEndpointHolder, OnsagerSQG.IsettBDSVTheorem, OnsagerSQG.UniformSpatialHolder, OnsagerSQG.HolderSemibound, OnsagerSQG.EnergyConserved, OnsagerSQG.kineticEnergy, OnsagerSQG.sqNorm, OnsagerSQG.CETCommutatorEstimate, OnsagerSQG.MollifiedEnergyConverges, OnsagerSQG.SQGCasimirConservationAt, OnsagerSQG.SQGCasimirCriticalConservation, OnsagerSQG.CasimirConserved, OnsagerSQG.casimir, OnsagerSQG.SQGCasimirCommutatorEstimate, OnsagerSQG.MollifiedCasimirConverges, OnsagerSQG.IsPSDQuad, OnsagerSQG.IsPDQuad, OnsagerSQG.NearIdentity, OnsagerSQG.quadForm, OnsagerSQG.GeometricLemma, OnsagerSQG.perpProj, OnsagerSQG.intVec] using h

theorem geometric_psd_locked : paper_claim_geometric_psd :=
  (intended_correspondence_geometric_psd).mp @OnsagerSQG.isPSDQuad_of_geometricLemma

end OnsagerSQGTruthGate
