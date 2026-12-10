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

These are lightweight preparation checks. This packaged snapshot has not
had a fresh clean build, Comparator run or kernel replay. The source and
configuration correspondence below binds the historical results to the
mathematical inputs. The relocated layout and new verification wrappers
have passed static checks.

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
