/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
  (ORCID 0009-0006-7068-3718; Independent Researcher, Texas, United States)

Hölder seminorm bounds and the Hölder classes `C^α` (in space, uniformly in time), with the
algebraic lemmas (sums, scalar multiples, constants) and monotonicity in the exponent for
bounded functions, including continuous periodic space-time fields.

Prepared with AI assistance from Grok (a writing and checking aid). Benjamin Stanley
Frohman is the sole author. Grok is not an author.
-/

import OnsagerSQG.Torus

namespace OnsagerSQG

open Set

/-- `f` has Hölder seminorm at most `C` with exponent `α`:
`dist (f x) (f y) ≤ C · dist x y ^ α` for all `x, y`. -/
def HolderSemibound {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (α C : ℝ) (f : X → Y) : Prop :=
  ∀ x y, dist (f x) (f y) ≤ C * dist x y ^ α

/-- `f` lies in the Hölder class `C^α` (finite Hölder seminorm). -/
def IsHolder {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (α : ℝ) (f : X → Y) :
    Prop :=
  ∃ C, 0 ≤ C ∧ HolderSemibound α C f

/-- A space-time field is in `L^∞_t C^α_x` on `[0,T]`: one Hölder constant in space for
every time `t ∈ [0,T]`. -/
def UniformSpatialHolder {d : ℕ} {Y : Type*} [PseudoMetricSpace Y] (α T : ℝ)
    (u : ℝ → Pt d → Y) : Prop :=
  ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, HolderSemibound α C (u t)

theorem holderSemibound_const {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (α : ℝ) (y₀ : Y) : HolderSemibound α 0 (fun _ : X => y₀) := by
  intro x y
  simp

theorem HolderSemibound.add {X Y : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup Y]
    {α C D : ℝ} {f g : X → Y} (hf : HolderSemibound α C f) (hg : HolderSemibound α D g) :
    HolderSemibound α (C + D) (f + g) := by
  intro x y
  calc dist ((f + g) x) ((f + g) y) = dist (f x + g x) (f y + g y) := rfl
    _ ≤ dist (f x) (f y) + dist (g x) (g y) := dist_add_add_le _ _ _ _
    _ ≤ C * dist x y ^ α + D * dist x y ^ α := add_le_add (hf x y) (hg x y)
    _ = (C + D) * dist x y ^ α := by ring

theorem HolderSemibound.const_smul {X Y : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] {α C : ℝ} {f : X → Y} (hf : HolderSemibound α C f) (c : ℝ) :
    HolderSemibound α (‖c‖ * C) (c • f) := by
  intro x y
  simp only [Pi.smul_apply]
  rw [dist_smul₀, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf x y) (norm_nonneg c)

theorem HolderSemibound.mono_const {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {α C D : ℝ} {f : X → Y} (hf : HolderSemibound α C f) (hCD : C ≤ D) :
    HolderSemibound α D f := fun x y =>
  (hf x y).trans (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg dist_nonneg _))

theorem IsHolder.add {X Y : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup Y]
    {α : ℝ} {f g : X → Y} (hf : IsHolder α f) (hg : IsHolder α g) : IsHolder α (f + g) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  exact ⟨C + D, add_nonneg hC hD, hf.add hg⟩

theorem IsHolder.const_smul {X Y : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] {α : ℝ} {f : X → Y} (hf : IsHolder α f) (c : ℝ) : IsHolder α (c • f) := by
  obtain ⟨C, hC, hf⟩ := hf
  exact ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, hf.const_smul c⟩

/-- Monotonicity of Hölder bounds in the exponent for bounded functions: if `0 ≤ β ≤ α`,
`f` has `C^α` seminorm at most `C` and oscillation at most `M`, then `f` has `C^β`
seminorm at most `max C M`. (Near the diagonal `d^α ≤ d^β`; far from it the oscillation
bound wins since `d^β ≥ 1`.) -/
theorem HolderSemibound.mono_exponent {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {α β C M : ℝ} {f : X → Y} (hβ : 0 ≤ β) (hβα : β ≤ α) (hC : 0 ≤ C)
    (hM : ∀ x y, dist (f x) (f y) ≤ M) (hf : HolderSemibound α C f) :
    HolderSemibound β (max C M) f := by
  intro x y
  have hM0 : 0 ≤ M := le_trans dist_nonneg (hM x x)
  have hr0 : 0 ≤ dist x y := dist_nonneg
  rcases le_or_gt (dist x y) 1 with h1 | h1
  · have hpow : dist x y ^ α ≤ dist x y ^ β :=
      Real.rpow_le_rpow_of_exponent_ge' hr0 h1 hβ hβα
    calc dist (f x) (f y) ≤ C * dist x y ^ α := hf x y
      _ ≤ C * dist x y ^ β := mul_le_mul_of_nonneg_left hpow hC
      _ ≤ max C M * dist x y ^ β :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr0 _)
  · have hpow : 1 ≤ dist x y ^ β := Real.one_le_rpow h1.le hβ
    calc dist (f x) (f y) ≤ M := hM x y
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * dist x y ^ β := mul_le_mul_of_nonneg_left hpow hM0
      _ ≤ max C M * dist x y ^ β :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr0 _)

/-- A space-time field that is jointly continuous and `ℤ^d`-periodic in space is uniformly
bounded on `[0,T] × ℝ^d`. -/
theorem bounded_of_continuous_periodic {d : ℕ} {Y : Type*} [SeminormedAddCommGroup Y]
    (T : ℝ) (u : ℝ → Pt d → Y) (hc : Continuous (fun p : ℝ × Pt d => u p.1 p.2))
    (hp : ∀ t, IsPeriodic (u t)) : ∃ B, 0 ≤ B ∧ ∀ t ∈ Icc 0 T, ∀ x, ‖u t x‖ ≤ B := by
  have hK : IsCompact (Icc 0 T ×ˢ Set.pi univ (fun _ : Fin d => Icc (0 : ℝ) 1)) :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun t ht x => ?_⟩
  let k : Fin d → ℤ := fun i => -⌊x i⌋
  have hx : u t x = u t (x + intVec k) := (hp t x k).symm
  have hmem : (t, x + intVec k) ∈ Icc 0 T ×ˢ Set.pi univ (fun _ : Fin d => Icc (0 : ℝ) 1) := by
    refine ⟨ht, fun i _ => ?_⟩
    have hfr : (x + intVec k) i = Int.fract (x i) := by
      simp [k, intVec, Int.fract, sub_eq_add_neg]
    show (x + intVec k) i ∈ Icc (0 : ℝ) 1
    rw [hfr]
    exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  rw [hx]
  exact (hB _ hmem).trans (le_max_left _ _)

/-- Monotonicity of `L^∞_t C^α_x` in the exponent for continuous periodic fields:
`0 ≤ β ≤ α` and `u ∈ L^∞_t C^α_x` imply `u ∈ L^∞_t C^β_x` (the torus is bounded). -/
theorem UniformSpatialHolder.mono_exponent {d : ℕ} {Y : Type*} [SeminormedAddCommGroup Y]
    {α β T : ℝ} {u : ℝ → Pt d → Y} (hβ : 0 ≤ β) (hβα : β ≤ α)
    (hc : Continuous (fun p : ℝ × Pt d => u p.1 p.2)) (hp : ∀ t, IsPeriodic (u t))
    (hu : UniformSpatialHolder α T u) : UniformSpatialHolder β T u := by
  obtain ⟨C, hC, hu⟩ := hu
  obtain ⟨B, hB0, hB⟩ := bounded_of_continuous_periodic T u hc hp
  refine ⟨max C (B + B), le_trans hC (le_max_left _ _), fun t ht => ?_⟩
  refine (hu t ht).mono_exponent hβ hβα hC (fun x y => ?_)
  exact (dist_le_norm_add_norm _ _).trans (add_le_add (hB t ht x) (hB t ht y))

end OnsagerSQG
