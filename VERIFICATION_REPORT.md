# Verification report

The source version is [arXiv:2606.27261v1](https://arxiv.org/html/2606.27261v1).
[Source and dependency pins](verification/source.json) ·
[Exact main statements](verification/statements.json) ·
[Coverage](CORRESPONDENCE.md)

## Source checks · 6 December 2026

The preparation checks compare all 290 production Lean files and six
Comparator files with the sources underlying the existing evidence.
Executable tokens agree, including all types, definition bodies and proofs.

The comment lexer handles nested comments and strings. The original module
paths and namespaces are retained. Comparator files are located under
`comparators/` with the same module names; the Lake `srcDir` entries are
adjusted accordingly. The Mathlib and other public dependency pins match.
No companion-project source is required. The exact inventory, source
contracts, dependency completeness, documentation links and content checks
passed. [Source binding](verification/evidence/source-binding.json) ·
[File hashes](verification/files.sha256)

The 6 December checks were lightweight source checks. The clean build below
adds compilation and interface evidence for the uploaded source snapshot.
The historical Comparator and independent-kernel results remain bound by
the source and configuration correspondence described below.

## Clean build · 10 December 2026

Tested source commit `3680e386bb8e5f8629df59eb8f2b7feeee1bafb6` was cloned
from the release repository into a fresh isolated Cloud checkout. The project
build directory was initially absent. The run compiled all 290 project
modules afresh using Linux x86-64 and Lean v4.36.0-rc2, compiler
`b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`. The nine public dependency
checkouts matched the fixed manifest and their cached artifacts were mounted
read-only. No companion projects or prebuilt project artifacts were used.
The build ran in a network-disabled container with a read-only toolchain,
two CPU cores and two requested Lean threads.

`bash scripts/verify.sh` completed with exit 0. Its `lake build` step passed
8362 jobs with no warnings or errors, including the 1248 guarded axiom checks.
The exact-type interface consumer `lake env lean verification/Check.lean`
and the axiom-policy parser both exited 0. All 129 focused axiom reports use
only `propext`, `Classical.choice` and `Quot.sound`.
[Build output](verification/evidence/clean-build.txt) ·
[Interface output](verification/evidence/clean-interfaces.txt) ·
[Exit statuses](verification/evidence/clean-status.tsv) ·
[Source-bound run record](verification/evidence/clean-build.json)

An initial wrapper run stopped before compilation because its documentation
scan traversed a dependency cache and checked a dependency's relative link.
The checker was restricted to the verified release payload inventory, also
excluding Git metadata. The corrected source was committed before the fresh
checkout and successful run above. This packaging correction changed no Lean
source, statement, proof, configuration or dependency pin.

This run covers source checks, compilation and exported-interface/axiom
checks. Comparator, Nanoda and standalone kernel replay were not rerun.
The historical results below retain their original scope. The realization
hypotheses and mathematical limitations in CORRESPONDENCE.md still apply.

## Historical checks · 5 December 2026

All three sandboxed Comparator configurations exited 0 on the historical
inputs, checking eight main statements. The allowed axioms were `propext`,
`Classical.choice` and `Quot.sound`. Lean's kernel accepted each solution
export. The additional collision-tail configuration exited 0, with both
Nanoda and Lean kernel acceptance for its two statements. The ordinary
project build exited 0 with 8362 jobs, including the 1248 guarded axiom
checks. All solution statements and their proof dependencies passed the
permitted-axiom test. Challenge placeholders were isolated from production.
[Main verdicts](verification/evidence/comparator-and-build.txt) ·
[Nanoda verdicts](verification/evidence/collision-nanoda.txt)

The evidence copies select version, target, build, warning, verdict and exit
lines. The relative directory name in commands is rendered `comparators/`.
Original log hashes, excerpt hashes and transformation descriptions are
recorded. Historical challenge proof-placeholder warnings and the Collision
pair's module-style advisory are retained. The ordinary build had no
warnings. [Evidence hashes](verification/evidence/archival-hashes.json)

Earlier launcher attempts failed while setting up UID maps, creating the
runtime directory, mounting proc, or accessing files with incompatible
ownership. Those launcher failures did not produce an accepted comparison.
The successful executions used a network-disabled Linux container as the
checkout owner with a writable build directory, and retained the actual
Bubblewrap sandbox. The public evidence excerpts cover the successful
executions; the earlier failures are recorded here as qualifications.

The historical statement review confirms the finite/conditional scope in
CORRESPONDENCE.md. The continuous Doob result assumes its realization
contract, and the stationary uniqueness assertions assume path laws. The
kernel results do not remove those mathematical hypotheses.

The preserved 3 December evidence includes 129 focused axiom reports using
only the standard allowlist and successful kernel replay on 16 selected
modules. Those checks concern the same production mathematical inputs.
[Focused axiom evidence](verification/evidence/axioms.txt) ·
[Module replay list](verification/evidence/kernel-replay.txt)
