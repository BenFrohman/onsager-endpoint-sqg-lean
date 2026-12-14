/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
  (ORCID 0009-0006-7068-3718; Independent Researcher, Texas, United States)

Independent double-check of `VerifyAxioms.lean`: the built-in `#print axioms` command is run
explicitly on every theorem of the package (48 theorems).
Run: lake env lean PrintAxioms.lean

Prepared with AI assistance from Grok (a writing and checking aid). Benjamin Stanley
Frohman is the sole author. Grok is not an author.
-/

import OnsagerSQG

#print axioms OnsagerSQG.isWeakEuler_iff_eulerReynolds_zero
#print axioms OnsagerSQG.StressInGeometricRegion.isPDQuad
#print axioms OnsagerSQG.isPSDQuad_of_geometricLemma
#print axioms OnsagerSQG.sqNorm_nonneg
#print axioms OnsagerSQG.sqNorm_smul
#print axioms OnsagerSQG.kineticEnergy_nonneg
#print axioms OnsagerSQG.kineticEnergy_zero
#print axioms OnsagerSQG.kineticEnergy_smul
#print axioms OnsagerSQG.EnergyConserved.smul
#print axioms OnsagerSQG.casimir_const
#print axioms OnsagerSQG.casimir_const_mul
#print axioms OnsagerSQG.casimir_add
#print axioms OnsagerSQG.casimir_mono
#print axioms OnsagerSQG.CasimirConserved.add
#print axioms OnsagerSQG.CasimirConserved.const_mul
#print axioms OnsagerSQG.holderSemibound_const
#print axioms OnsagerSQG.HolderSemibound.add
#print axioms OnsagerSQG.HolderSemibound.const_smul
#print axioms OnsagerSQG.HolderSemibound.mono_const
#print axioms OnsagerSQG.IsHolder.add
#print axioms OnsagerSQG.IsHolder.const_smul
#print axioms OnsagerSQG.HolderSemibound.mono_exponent
#print axioms OnsagerSQG.bounded_of_continuous_periodic
#print axioms OnsagerSQG.UniformSpatialHolder.mono_exponent
#print axioms OnsagerSQG.DissipativeHolderEulerExists.mono
#print axioms OnsagerSQG.onsagerEndpoint_implies_isettBDSV
#print axioms OnsagerSQG.eq_of_regularized_increment_bound
#print axioms OnsagerSQG.energyConserved_of_CET
#print axioms OnsagerSQG.not_dissipativeHolderEulerExists_of_CET
#print axioms OnsagerSQG.SQGCasimirConservationAt.mono
#print axioms OnsagerSQG.sqgCasimirCritical_implies_above
#print axioms OnsagerSQG.casimirConserved_of_commutator
#print axioms OnsagerSQG.sqgCasimirConservationAt_of_commutator
#print axioms OnsagerSQG.fourierCoeffCube_const_mul
#print axioms OnsagerSQG.IsRieszPerpVelocity.const_smul
#print axioms OnsagerSQG.trace_tracelessPart
#print axioms OnsagerSQG.tracelessPart_isSymm
#print axioms OnsagerSQG.tracelessPart_add_trace
#print axioms OnsagerSQG.tracelessPart_unique
#print axioms OnsagerSQG.quadForm_add
#print axioms OnsagerSQG.quadForm_smul
#print axioms OnsagerSQG.quadForm_sub
#print axioms OnsagerSQG.quadForm_one
#print axioms OnsagerSQG.quadForm_vecMulVec
#print axioms OnsagerSQG.isPDQuad_of_nearIdentity
#print axioms OnsagerSQG.isPSDQuad_perpProj
#print axioms OnsagerSQG.isPSDQuad_sum_perpProj
#print axioms OnsagerSQG.volume_cube
