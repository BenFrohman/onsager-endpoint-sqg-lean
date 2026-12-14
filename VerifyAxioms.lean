/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
  (ORCID 0009-0006-7068-3718; Independent Researcher, Texas, United States)

Axiom audit for every theorem and definition in the namespace `OnsagerSQG`.
Run: lake env lean VerifyAxioms.lean   (fails, via logError, if any check fails).

Checks:
1. every theorem / definition / structure of the package uses only the standard axioms
   `propext`, `Classical.choice`, `Quot.sound` (in particular no placeholder axiom);
2. open-problem guard: no theorem has type (A), ¬(A), (B) or ¬(B), where
   (A) = `OnsagerSQG.OnsagerEndpointHolder`, (B) = `OnsagerSQG.SQGCasimirCriticalConservation`;
   no theorem has type `True`.

Prepared with AI assistance from Grok (a writing and checking aid). Benjamin Stanley
Frohman is the sole author. Grok is not an author.
-/

import Lean
import OnsagerSQG

open Lean Elab Command

/-- Allowed axioms: the three standard ones. -/
def allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

/-- The two open problems: no theorem may assert them or their negations. -/
def openProblemProps : List Name :=
  [`OnsagerSQG.OnsagerEndpointHolder, `OnsagerSQG.SQGCasimirCriticalConservation]

/-- Kind of a user-facing package declaration (structure projections, auxiliary recursors,
matchers and equation lemmas are skipped; their axioms are covered by the declarations that
use them). -/
def packageKind (env : Environment) (n : Name) : Option String :=
  if !(`OnsagerSQG).isPrefixOf n || n.isInternal || n.isInternalDetail then none
  else if isAuxRecursor env n || isNoConfusion env n || env.isProjectionFn n then none
  else if Lean.Meta.isMatcherCore env n then none
  else if (n.toString.splitOn "noConfusionType").length > 1 then none
  else
    let last := match n with | .str _ s => s | _ => ""
    if (last.startsWith "eq_" && (last.drop 3).all Char.isDigit) || last == "eq_def" || last == "mk" || last == "injEq" ||
        last == "inj" || last == "sizeOf_spec" || last == "rec" || last == "casesOn" then none
    else match env.find? n with
      | some (.thmInfo _) => some "theorem"
      | some (.defnInfo _) => some "def"
      | some (.inductInfo _) => some "structure"
      | _ => none

elab "#verify_axioms" : command => do
  let env ← getEnv
  let mut failed : Nat := 0
  let mut nThm : Nat := 0
  let mut nDef : Nat := 0
  let names := ((env.constants.toList.map (·.1)).filterMap
    (fun n => (packageKind env n).map (n, ·))).toArray.qsort (fun a b => a.1.toString < b.1.toString)
  let forbidden : List Expr := openProblemProps.flatMap (fun p =>
    [mkConst p, mkApp (mkConst `Not) (mkConst p), mkConst `True])
  for (n, kind) in names do
    let axs ← liftCoreM (collectAxioms n)
    let bad := axs.filter (fun a => !allowedAxioms.contains a)
    if kind == "theorem" then nThm := nThm + 1 else nDef := nDef + 1
    if !bad.isEmpty then
      logError m!"[FAIL] {n} ({kind}): non-standard axioms {bad.toList}"
      failed := failed + 1
      continue
    if kind == "theorem" then
      if let some ci := env.find? n then
        if forbidden.any (· == ci.type) then
          logError m!"[FAIL] {n} (theorem): asserts an open problem, its negation, or True"
          failed := failed + 1
          continue
    logInfo (s!"[PASS] {n} ({kind})  axioms: {axs.toList}" : String)
  if failed == 0 then
    logInfo m!"[PASS] all targets: standard axioms only ({nThm} theorems, {nDef} definitions/structures); open-problem guard passed"
  else
    logError m!"[FAIL] {failed} target(s) failed"

#verify_axioms
