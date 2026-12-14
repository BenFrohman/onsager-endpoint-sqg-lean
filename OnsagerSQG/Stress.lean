/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
  (ORCID 0009-0006-7068-3718; Independent Researcher, Texas, United States)

Linear algebra of the Reynolds stress in convex integration: the trace / traceless
decomposition `R = R̊ + (tr R / d) Id`, quadratic forms, the compact region near the
identity used by the De Lellis–Székelyhidi geometric lemma, positive definiteness of matrices
in that region, and positive semidefiniteness of every geometric-lemma decomposition
`∑ γ_k² (Id − ξ_k ⊗ ξ_k / |ξ_k|²)`.

Prepared with AI assistance from Grok (a writing and checking aid). Benjamin Stanley
Frohman is the sole author. Grok is not an author.
-/

import OnsagerSQG.Functionals

namespace OnsagerSQG

open Matrix

/-- Traceless part `R̊ = R − (tr R / d) Id` of a `d × d` matrix. -/
noncomputable def tracelessPart {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  R - (R.trace / d) • (1 : Matrix (Fin d) (Fin d) ℝ)

theorem trace_tracelessPart {d : ℕ} (hd : d ≠ 0) (R : Matrix (Fin d) (Fin d) ℝ) :
    (tracelessPart R).trace = 0 := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  simp only [tracelessPart, trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
  field_simp

theorem tracelessPart_isSymm {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ} (h : R.IsSymm) :
    (tracelessPart R).IsSymm :=
  h.sub (isSymm_one.smul _)

theorem tracelessPart_add_trace {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) :
    R = tracelessPart R + (R.trace / d) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  simp [tracelessPart]

/-- Uniqueness of the decomposition `R = A + c Id` with `A` traceless (for `d ≠ 0`). -/
theorem tracelessPart_unique {d : ℕ} (hd : d ≠ 0) {R A : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hA : A.trace = 0) (h : R = A + c • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    A = tracelessPart R ∧ c = R.trace / d := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hc : c = R.trace / d := by
    have htr : R.trace = c * d := by
      rw [h, trace_add, hA, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, zero_add]
    rw [htr]; field_simp
  refine ⟨?_, hc⟩
  rw [tracelessPart, ← hc, h, add_sub_cancel_right]

/-- Quadratic form `x ↦ xᵀ A x`. -/
def quadForm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * A i j * x j

/-- `A` is positive semidefinite as a quadratic form. -/
def IsPSDQuad {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : Prop := ∀ x, 0 ≤ quadForm A x

/-- `A` is positive definite as a quadratic form. -/
def IsPDQuad {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : Prop := ∀ x, x ≠ 0 → 0 < quadForm A x

theorem quadForm_add {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    quadForm (A + B) x = quadForm A x + quadForm B x := by
  simp only [quadForm, add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem quadForm_smul {d : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    quadForm (c • A) x = c * quadForm A x := by
  simp only [quadForm, smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem quadForm_sub {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    quadForm (A - B) x = quadForm A x - quadForm B x := by
  simp only [quadForm, sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

theorem quadForm_one {d : ℕ} (x : Fin d → ℝ) :
    quadForm (1 : Matrix (Fin d) (Fin d) ℝ) x = ∑ i, x i ^ 2 := by
  simp [quadForm, one_apply, sq]

theorem quadForm_vecMulVec {d : ℕ} (v x : Fin d → ℝ) :
    quadForm (vecMulVec v v) x = (∑ i, x i * v i) ^ 2 := by
  simp only [quadForm, vecMulVec_apply, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The closed region of radius `r` around the identity (entrywise): `|A_ij − δ_ij| ≤ r`.
This is the compact region in which the geometric lemma of convex integration operates. -/
def NearIdentity {d : ℕ} (r : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ i j, |A i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j| ≤ r

/-- Every matrix in the region `|A − Id|_∞ ≤ r` with `d r < 1` is positive definite
(a Gershgorin / Cauchy–Schwarz estimate). -/
theorem isPDQuad_of_nearIdentity {d : ℕ} {r : ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : NearIdentity r A) (hr : (d : ℝ) * r < 1) : IsPDQuad A := by
  intro x hx
  obtain ⟨i0, hi0⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx (funext h)
  have hr0 : 0 ≤ r := le_trans (abs_nonneg _) (hA i0 i0)
  set S := ∑ i, x i ^ 2 with hS
  set L := ∑ i, |x i| with hL
  have hSpos : 0 < S := by
    have h1 : x i0 ^ 2 ≤ S :=
      Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg (x i))
        (Finset.mem_univ i0)
    have h2 : 0 < x i0 ^ 2 := by positivity
    linarith
  have hCS : L ^ 2 ≤ S * d := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |x i|) (fun _ => (1 : ℝ))
    simpa [sq_abs] using h
  have hsplit : quadForm A x =
      S + ∑ i, ∑ j, x i * (A i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j) * x j := by
    rw [hS, ← quadForm_one, quadForm, quadForm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hbound : |∑ i, ∑ j, x i * (A i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j) * x j|
      ≤ r * L ^ 2 := by
    calc _ ≤ ∑ i, |∑ j, x i * (A i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j) * x j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |x i * (A i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j) * x j| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |x i| * r * |x j| := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hA i j) (abs_nonneg _)) (abs_nonneg _)
      _ = r * L ^ 2 := by
          rw [hL, sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
  have hlow := neg_abs_le (∑ i, ∑ j, x i * (A i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j) * x j)
  have h3 : r * L ^ 2 ≤ r * (S * d) := mul_le_mul_of_nonneg_left hCS hr0
  have h4 : 0 < (1 - d * r) * S := mul_pos (by linarith) hSpos
  rw [hsplit]
  nlinarith

/-- The rank-one complement `Id − v ⊗ v / |v|²` (orthogonal projection onto `v^⊥`). -/
noncomputable def perpProj {d : ℕ} (v : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 - (∑ i, v i ^ 2)⁻¹ • vecMulVec v v

/-- `Id − v ⊗ v / |v|²` is positive semidefinite (Cauchy–Schwarz). -/
theorem isPSDQuad_perpProj {d : ℕ} (v : Fin d → ℝ) : IsPSDQuad (perpProj v) := by
  intro x
  rw [perpProj, quadForm_sub, quadForm_smul, quadForm_one, quadForm_vecMulVec]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x v
  set n := ∑ i, v i ^ 2
  have hn : 0 ≤ n := Finset.sum_nonneg fun i _ => sq_nonneg (v i)
  rcases hn.lt_or_eq with hn | hn
  · have : n⁻¹ * (∑ i, x i * v i) ^ 2 ≤ ∑ i, x i ^ 2 := by
      rw [inv_mul_le_iff₀ hn]
      linarith
    linarith
  · rw [← hn, _root_.inv_zero, zero_mul, sub_zero]
    exact Finset.sum_nonneg fun i _ => sq_nonneg (x i)

/-- Any nonnegative combination `∑_k c_k (Id − ξ_k ⊗ ξ_k / |ξ_k|²)` is positive
semidefinite; in particular every decomposition produced by the geometric lemma,
`R = ∑_k γ_k(R)² (Id − ξ_k ⊗ ξ_k / |ξ_k|²)`, is. -/
theorem isPSDQuad_sum_perpProj {d N : ℕ} (c : Fin N → ℝ) (hc : ∀ k, 0 ≤ c k)
    (ξ : Fin N → Fin d → ℝ) : IsPSDQuad (∑ k, c k • perpProj (ξ k)) := by
  refine Finset.sum_induction _ (fun A => IsPSDQuad A) (fun A B hA hB x => ?_) (fun x => ?_)
    (fun k _ x => ?_)
  · rw [quadForm_add]; exact add_nonneg (hA x) (hB x)
  · simp [quadForm]
  · rw [quadForm_smul]; exact mul_nonneg (hc k) (isPSDQuad_perpProj _ x)

end OnsagerSQG
