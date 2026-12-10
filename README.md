# Non-colliding inhomogeneous Markov chains in Lean

Formalisation of *Non-colliding space-time inhomogeneous Markov chains* by
Theodoros Assiotis and Miles Foster Nyamundanda,
[arXiv:2606.27261v1](https://arxiv.org/html/2606.27261v1).

The library proves the collision-tail estimate (Theorem 1.13), stationary-point
Gaussian and survival-conditioned GOE endpoint bounds (Theorem 1.20), and
reciprocal-coordinate limits (Corollary 1.21), in continuous and mixed
Bernoulli/geometric discrete time. Corollary 1.14 covers finite discrete
prefixes and continuous realizations with explicit probability and Markov
survival properties. The root module is [Bernoulli.lean](Bernoulli.lean).
Main exports are `CollisionTail.{Spatial,Discrete}.theorem_1_13_paper`,
`theorem_1_20_paper`, `corollary_1_14_paper`, and `corollary_1_21_paper`.

[Correspondence and scope](CORRESPONDENCE.md) ·
[Mathematical differences](CORRECTIONS.md) ·
[Verification commands](VERIFICATION.md) ·
[Verification report](VERIFICATION_REPORT.md)

## Build

Install the toolchain in `lean-toolchain`, then run:

```sh
lake exe cache get
lake build
```

Lean is pinned to v4.36.0-rc2. The committed manifest fixes Mathlib and all
transitive public dependencies. [Dependencies](DEPENDENCIES.md)

## Checks

```sh
python3 verification/check.py
bash scripts/verify.sh
bash scripts/verify-comparator.sh
```

The first command checks the source inventory and contracts. The second
builds the library and checks its exported interfaces and axiom reports.
The third runs Linux sandboxed Comparator on the eight main statements.
Add `--independent` to run the collision-tail group with Nanoda.
Challenge proof placeholders are confined to `comparators/*/Challenge.lean`.

## License

Apache License 2.0. See [LICENSE](LICENSE),
[third-party notices](THIRD_PARTY_NOTICES.md) and [citation metadata](CITATION.cff).
