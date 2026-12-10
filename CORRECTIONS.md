# Mathematical differences

These entries refer to [arXiv:2606.27261v1](https://arxiv.org/html/2606.27261v1).

## C1 — Lemma 2.10, equation (107)

A zero Bernoulli factor can lie on the compact discrete splice. The printed
real logarithmic phase is undefined there. The full-trace statement uses the
continuous modulus of the phase weight or its extended logarithm, with value
−∞ at zeros. The ordinary real phase bound holds on the logarithmic domain;
the literal full real version requires endpoint regularity. The maximum is
attained at a cutoff point. The continuous-time real bound has no such
singularity. These statements provide the endpoint control for the
coefficient estimates.
[Implementation](Bernoulli/EndpointRegimes.lean) ·
[Extended logarithm](Bernoulli/EndpointEnvelope.lean)

## C2 — Proposition 2.11, equations (108)–(109), (133), (138)

The decoupling and coefficient bounds use alternative explicit constants.
Contour length/radius bounds and direct Gaussian moment estimates give the
same error exponents and uniformity in endpoint and time. The exact numerical
constants named in (133) and (138) are outside the proved scope. The later
estimates require existence of constants with these dependencies.
[Decoupling](Bernoulli/DecouplingEstimate.lean) ·
[Coefficients](Bernoulli/CoefficientEstimates.lean) ·
[Statement](Bernoulli/Proposition211.lean)

## C3 — Example 2.12, local coefficients (111)–(112)

For unit rates and R=(m+1)/t, Proposition 2.8 gives the real correction
θ²/(3R). The circle used in Example 2.12 has correction R−sqrt(R²−θ²) at
the same imaginary height, with quadratic term θ²/(2R). Thus the Fourier
formula and table evaluate alternative circle coefficients. The library
uses the prescribed local contour moments. Example 2.12 is omitted.
[Curve](Bernoulli/LocalCorrection.lean) ·
[Moments](Bernoulli/LocalContourMoments.lean)

## S1 — Corollary 1.14 and Theorem 1.20, process scope

The discrete Doob laws are constructed on finite prefixes and proved
consistent. The continuous Doob identity and convergence require a supplied
realization with killed endpoint laws and the Markov survival factorization.
A canonical infinite-horizon original or transformed process is not
constructed. Eventual stationary uniqueness also takes a supplied path
realization, whereas the endpoint estimates use concrete independent laws.
These are explicit limitations on the meaning of the path assertions.
[Realization contract](Bernoulli/SpatialConditioning.lean) ·
[Stationary limits](Bernoulli/Theorem120Paper.lean)

## S2 — Definitions 1.1–1.2, 1.18–1.19, model representation

The continuous and mixed geometric environments impose bounded rates,
which follow from (A1). The broader unbounded non-explosive class is omitted.
The global stationary equation uses the meromorphic derivative off its
poles. Agreement with the normalized local logarithmic derivative is proved
in the disk containing the eventual minimum-modulus zero. This interpretation
makes selection independent of logarithmic branch cuts. The GOE object is
the printed normalized ordered density; the matrix-law construction and
spectral pushforward are outside the representation. The main quantitative
results have precisely these mathematical objects.
[Stationary selection](Bernoulli/StationaryPaperSelection.lean) ·
[GOE law](Bernoulli/GOELaw.lean)
