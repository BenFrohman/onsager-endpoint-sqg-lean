# Truth Gate

The Truth Gate is the final gate of this repository: nothing is published or claimed about a Lean result unless it
passes. It exists because a paper states its claims in English, so Lean can only compare the paper with the
development once the paper's claim is itself written in Lean.

* `TruthGate/Semantics.lean` holds, for every locked statement, `formal_claim_<id>` (the type of the Lean theorem),
  `paper_claim_<id>` (an independent transcription of the paper's statement in Mathlib vocabulary, carrying the
  verbatim quote, the paper path and its sha256), `intended_correspondence_<id> : formal_claim_<id> ↔ paper_claim_<id>`
  (proved in both directions, never `Iff.rfl`) and the public theorem `<id>_locked : paper_claim_<id>` (only as
  `.mp` of the Lean theorem).
* `truth-gate.lock.json` pins the hashes of all of these, the paper's sha256 and the approval record.
* `scripts/verify-lock.sh --require-approval` (workflow `Truth Gate`) fails on: a missing lock or approval record, a
  hash or paper mismatch, an aliased or `rfl` correspondence, a quote not verbatim in the paper, `sorry`, `admit`,
  `native_decide`, a custom axiom, a failed `lake build`, or any locked theorem using an axiom other than
  `propext`, `Classical.choice`, `Quot.sound`.
* `scripts/make-lock.py` regenerates the lock. Run it only when a locked statement or the paper changes; never to make
  a red gate green.

If the paper changes (for example its date), its sha256 changes and the lock must be regenerated in the same pull
request. A statement is never weakened to match a paper: if they disagree, the paper is corrected.
