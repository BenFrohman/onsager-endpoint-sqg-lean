#!/usr/bin/env python3
# Author: Benjamin Stanley Frohman
# SPDX-License-Identifier: Apache-2.0
"""Static part of the Truth Gate (see TRUTH_GATE.md). Exit 0 = pass, 1 = reject.

Checks: every lock entry names a Lean theorem that exists in the sources; each paper_claim is an independent
transcription (no development constants, not the formal claim's text) carrying the paper path, sha256 and quotes that
occur verbatim in the paper; each intended_correspondence is two-directional and not Iff.rfl / rfl; each public
theorem is (intended_correspondence).mp of the Lean theorem; every hash in the lock matches, including the paper's
sha256; no sorry/admit/native_decide/axiom in any tracked .lean file. With --require-approval the lock must record
an approval.
"""
import glob, hashlib, json, re, subprocess, sys

lock = json.load(open("truth-gate.lock.json", encoding="utf-8"))
sem = open(lock["semantics"], encoding="utf-8").read()
def die(m): print("TRUTH GATE: REJECT " + m); sys.exit(1)
sha = lambda s: hashlib.sha256(s.encode()).hexdigest()
def block(kind, name):
    m = re.search(r"^(%s %s\b.*?)(?=^\S|\Z)" % (kind, re.escape(name)), sem, re.S | re.M)
    if not m: die("missing-%s-%s" % (kind, name))
    return m.group(1).rstrip() + "\n"
rm = re.search(r"-- BEGIN PAPER TRANSCRIPTION\n(.*?)-- END PAPER TRANSCRIPTION", sem, re.S)
if not rm: die("missing-paper-transcription-region")
region = rm.group(1)
code = re.sub(r"/-.*?-/", "", region, flags=re.S)
code = re.sub(r"--[^\n]*", "", code)
for bad in lock["forbidInTranscription"]:
    if re.search(bad, code): die("alias: paper transcription mentions %s" % bad)
if sha(region) != lock["transcriptionRegionSha256"]: die("hash-transcription-region")
paper = lock["paper"]
pbytes = open(paper["path"], "rb").read()
if hashlib.sha256(pbytes).hexdigest() != paper["sha256"]: die("paper-sha256-mismatch")
tex = pbytes.decode("utf-8")
src = {}
for g in lock["sourceGlobs"]:
    for p in glob.glob(g, recursive=True):
        src[p] = open(p, encoding="utf-8").read()
ids = set()
flat = lambda s: re.sub(r"\s+", " ", s)
for e in lock["entries"]:
    i, full = e["id"], e["leanTheorem"]
    pub = e["publicTheorem"].split(".")[-1]
    if i in ids: die("duplicate-id-" + i)
    ids.add(i)
    short = full.split(".")[-1]
    if not any(re.search(r"^(?:@\[[^\]]*\]\s*)?(?:protected\s+|private\s+)?theorem (?:[\w']+\.)*%s\b" % re.escape(short), s, re.M) for s in src.values()):
        die("lean-theorem-not-in-source-" + full)
    pc, fc = block("def", "paper_claim_" + i), block("def", "formal_claim_" + i)
    ic, tl = block("theorem", "intended_correspondence_" + i), block("theorem", pub)
    if not re.search(r"theorem intended_correspondence_%s\s*:\s*formal_claim_%s\s*↔\s*paper_claim_%s\s*:=" % (i, i, i), ic):
        die("correspondence-type-" + i)
    body = ic.split(":=", 1)[1]
    if re.search(r"\bIff\.rfl\b|^\s*rfl\s*$|by\s+rfl\b|by\s+exact\s+rfl\b|\bIff\.of_eq\b|⟨id, id⟩|Iff\.intro id id|\bIff\.refl\b", body, re.M):
        die("rfl-correspondence-" + i)
    if "constructor" not in body: die("correspondence-not-two-directional-" + i)
    if not re.search(r"theorem %s\s*:\s*paper_claim_%s\s*:=\s*\(intended_correspondence_%s\)\.mp\b" % (pub, i, i), tl):
        die("public-theorem-not-via-mp-" + i)
    if not re.search(r"@?%s\b" % re.escape(full), tl.split(".mp", 1)[1]): die("public-theorem-not-from-lean-theorem-" + i)
    if re.search(r"formal_claim", pc): die("alias-paper-claim-mentions-formal-" + i)
    if re.search(r"\bpaper_claim_%s\b" % i, fc): die("formal-claim-mentions-paper-claim-" + i)
    if flat(pc.split(":=", 1)[1]) == flat(fc.split(":=", 1)[1]): die("paper-claim-equals-formal-claim-" + i)
    if sha(pc) != e["paperClaimSha256"]: die("hash-paperClaim-" + i)
    if sha(fc) != e["formalClaimSha256"]: die("hash-formalClaim-" + i)
    if sha(ic) != e["correspondenceSha256"]: die("hash-correspondence-" + i)
    if sha(tl) != e["publicTheoremSha256"]: die("hash-publicTheorem-" + i)
    docm = re.search(r"/--((?:(?!-/).)*?)-/\s*\ndef paper_claim_%s\b" % i, sem, re.S)
    if not docm: die("missing-provenance-doc-" + i)
    doc = docm.group(1)
    if "@paper: " + paper["path"] not in doc: die("provenance-paper-" + i)
    if "@sha256: " + paper["sha256"] not in doc: die("provenance-sha-" + i)
    if not e["quotes"]: die("no-quote-" + i)
    for q in e["quotes"]:
        if '@quote: "%s"' % q not in doc: die("quote-not-in-Semantics-%s: %s" % (i, q))
        if q not in tex: die("quote-not-in-paper-%s: %s" % (i, q))
print("static checks: PASS (%d entries)" % len(lock["entries"]))
print("paper sha256: " + paper["sha256"])
print("approval status: " + lock["approval"]["status"])
if "--require-approval" in sys.argv:
    if not lock["approval"]["status"].startswith("APPROVED"): die("approval-not-recorded")
    print("approval recorded: " + lock["approval"]["status"])
files = subprocess.check_output(["git", "ls-files", "*.lean"]).decode().split()
def strip(t):
    out, i, n, depth = [], 0, len(t), 0
    while i < n:
        if t.startswith("/-", i): depth += 1; i += 2; continue
        if depth and t.startswith("-/", i): depth -= 1; i += 2; continue
        if depth: i += 1; continue
        if t.startswith("--", i):
            while i < n and t[i] != "\n": i += 1
            continue
        out.append(t[i]); i += 1
    return "".join(out)
for f in files:
    t = strip(open(f, encoding="utf-8").read())
    if re.search(r"\b(sorry|admit|native_decide|sorryAx)\b|^\s*(axiom|unsafe|partial)\s", t, re.M):
        die("forbidden-token-in-" + f)
print("scan: PASS (no sorry / admit / native_decide / axiom in %d tracked .lean files)" % len(files))
