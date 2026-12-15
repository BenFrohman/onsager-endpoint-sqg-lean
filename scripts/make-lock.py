#!/usr/bin/env python3
# Author: Benjamin Stanley Frohman
# SPDX-License-Identifier: Apache-2.0
"""Regenerate truth-gate.lock.json from the semantics file, scripts/lock-config.json and the paper.

Run only when a locked statement or the paper changes (TRUTH_GATE.md). Never run it to make a red gate green:
a hash mismatch means a statement or the paper changed. Usage: make-lock.py [verifiedAgainstCommit]
Approval is recorded under the standing rule of 2026-12-15.
"""
import hashlib, json, re, subprocess, sys

cfg = json.load(open("scripts/lock-config.json", encoding="utf-8"))
SEM_PATH, PAPER = cfg["semantics"], cfg["paper"]
sha = lambda b: hashlib.sha256(b).hexdigest()
sem = open(SEM_PATH, encoding="utf-8").read()


def block(kind, name):
    m = re.search(r"^(%s %s\b.*?)(?=^\S|\Z)" % (kind, re.escape(name)), sem, re.S | re.M)
    if not m:
        sys.exit("missing %s %s" % (kind, name))
    return m.group(1).rstrip() + "\n"


def quotes(i):
    m = re.search(r"/--((?:(?!-/).)*?)-/\s*\ndef paper_claim_%s\b" % i, sem, re.S)
    return re.findall(r'@quote: "(.*)"', m.group(1))


region = re.search(r"-- BEGIN PAPER TRANSCRIPTION\n(.*?)-- END PAPER TRANSCRIPTION", sem, re.S).group(1)
try:
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"]).decode().strip()
except Exception:
    commit = "unknown"
verified = sys.argv[1] if len(sys.argv) > 1 else commit
lock = {
    "schema": 3,
    "repo": cfg["repo"],
    "toolchain": open("lean-toolchain").read().strip(),
    "semantics": SEM_PATH,
    "truthNamespace": cfg["truthNs"],
    "generatedAtCommit": commit,
    "approval": {
        "status": "APPROVED UNDER STANDING RULE OF 2026-12-15",
        "approver": "Benjamin Stanley Frohman (ORCID 0009-0006-7068-3718)",
        "rule": "Standing rule of 2026-12-15 (4:44 PM CT): no paper waits on a separate own-words approval; a "
                "paper_claim is recorded as approved once the paper is verified to match the repo's proven Lean "
                "statements.",
        "verifiedAgainst": verified,
        "note": "The kernel certifies only that the Lean development inhabits the locked, independently "
                "transcribed statements.",
    },
    "standard_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "paper": {"path": PAPER, "sha256": sha(open(PAPER, "rb").read())},
    "scope": cfg["scope"],
    "open": cfg.get("open", {}),
    "sourceGlobs": cfg["sourceGlobs"],
    "forbidInTranscription": cfg["forbid"],
    "transcriptionRegionSha256": sha(region.encode()),
    "entries": [],
}
for e in cfg["entries"]:
    i = e["id"]
    lock["entries"].append({
        "id": i, "leanTheorem": e["lean"], "publicTheorem": cfg["truthNs"] + "." + i + "_locked",
        "status": e["note"], "quotes": quotes(i),
        "paperClaimSha256": sha(block("def", "paper_claim_" + i).encode()),
        "formalClaimSha256": sha(block("def", "formal_claim_" + i).encode()),
        "correspondenceSha256": sha(block("theorem", "intended_correspondence_" + i).encode()),
        "publicTheoremSha256": sha(block("theorem", i + "_locked").encode()),
    })
with open("truth-gate.lock.json", "w", encoding="utf-8") as f:
    json.dump(lock, f, indent=2, ensure_ascii=False)
    f.write("\n")
print("wrote truth-gate.lock.json with %d entries" % len(lock["entries"]))
