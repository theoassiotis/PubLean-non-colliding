# Verification

Python 3.11 or later is required for source checks. The compiled checks use
Lean v4.36.0-rc2 and the exact dependency manifest.

```sh
python3 verification/check.py
lake exe cache get
bash scripts/verify.sh
bash scripts/verify-comparator.sh
bash scripts/verify-comparator.sh --independent
```

`verify.sh` builds the default library, runs `verification/Check.lean`, and
checks its axiom reports. `verify-comparator.sh` runs three sandboxed
Comparator configurations. `--independent` selects the collision-tail pair
with both Nanoda and Lean kernels. Both scripts write logs and exit statuses
under `.lake/release-verification/` and stop on a failed step.

Comparator requires Linux, Bubblewrap and working user/mount namespaces.
It uses the exporter and kernels bundled with the pinned toolchain. The
permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
Challenge placeholders are intentionally isolated from production sources.
The three target groups and their trusted project imports are described
in [CORRESPONDENCE.md](CORRESPONDENCE.md). The realization contracts are
mathematical premises distinct from the foundational axiom allowlist.

Historical evidence and its source correspondence are recorded in
[VERIFICATION_REPORT.md](VERIFICATION_REPORT.md). File hashes establish the
snapshot, while the statements ledger records the exact challenge signatures.
