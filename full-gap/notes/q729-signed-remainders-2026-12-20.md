# Fixed-field gap one at q=729: signed remainders (20 December 2026)

**Status: AI-assisted working checkpoint. The full asymptotic is open.** This note records exact reorganizations, reported estimates requiring independent review, and two outstanding signed estimates. It adds no Lean theorem and makes no novelty claim.

## Target and public baseline

For all monic degree-$n$ polynomials over $\mathbb F_{729}$, count $P$ for which both $P$ and $P+1$ are irreducible. The target is $q^n/n^2$ times the singular series, through all natural degrees. The [Lean-checked reduction](../README.md#what-would-settle-the-question) identifies the centered divisor sum that must tend to zero. Neither the thin quadratic-composition theorem nor the separate $q=6561$ draft gives that limit.

The [joint-moment note](joint-moment-2026-12-19.md) gave a working estimate through denominator degree $0.45n$ in the stated two-Möbius degree range. The [inverse-phase checkpoint](inverse-phase-endpoint-2026-12-19.md) recorded the first exact even-degree endpoint cancellations. The two routes below address different residuals.

## Ambient Fourier route

Write $m$ for the finite denominator degree and $h$ for the number of leading coefficients. The later working estimate is $q^{2m+h-n+o(n)}$ per mixed band, including composite denominators and nonunit strata. In particular, for any fixed $\varepsilon>0$ it saves exponentially where $2m+h\le(1-\varepsilon)n$. At $h=0$ this reaches every fixed margin below $n/2$. A quantitative version of the coefficient argument reportedly reduces the critical region in the disjoint partition to width $O_q(n/\log n)$; its uniform coefficient loss and projection bookkeeping still need review.

The critical shells are not individually negligible in every degree cell. For example, at $m=1,\ h=n-2$, with both short divisor degrees equal to one, the complete block can have a nonvanishing signed contribution for $\gcd(n,728)=1$. The neighboring shell can be combined with it in a disjoint partition to cancel the unshifted term exactly. That does not cancel the remaining shifted terms.

The remaining ambient estimate is a signed matching, rather than a separate bound on each cell. The latest reduction, subject to its shifted short–short overlap and weighted sieve estimates, leaves primitive-conductor windows of width $O_q(\log n)$ near $K=\lfloor n/2\rfloor$ and $J=\lfloor101n/200\rfloor$, together with integrated correlations on shifted polynomials with an even number of distinct prime factors. Keep the two scalar shift orientations distinct when $-1$ is not in $(\mathbb F_q^\times)^n$. Neither the reported polynomial bound on the critical strip nor the factor-count tail proves that this signed combination is $o(1)$. Other divisor terms remain separate.

## Even-degree primitive determinant benchmark

For the upper endpoint of the test cell with short degrees near $0.32n$ and $0.26n$, write the physical $g=0$ contribution as $-q^{-L-2N-\Delta}\mathcal T$. Here $L/n\to .36$, $N/n\to .74$, and $\Delta/n\to .005$. The desired bound is $\mathcal T=o(q^{L+2N}n^{-9})$ in this benchmark, not merely a bound that tends to zero after the physical multiplier.

The primitive sum can be expressed as a signed contrast between neighboring Laurent prefixes. In the adjacent inversion-degree difference, expand the two primitive lift numerator masks before comparing the caps. For fixed expanded labels a positive multiplier degree $f$ then appears with the same cap weights at the two adjacent levels, giving $q^f-q\,q^{f-1}=0$. This exact cancellation leaves the primitive incidence, with the original signed divisor weights and the transfer boundary. It does not apply to the separate positive physical $g$ classes.

The working calculations report that the lower selected-divisor range and the coarse-cap correction together cost $O(n^{-10+o(1)})$ on the scale $q^{-L-2N}\mathcal T$. This claim depends on the signed cumulative lift moment and the prime-prefix sieve factors. Large inversion degrees and specified common-factor, short-relation and small-residue ranges can also be scoped separately. A dual relation cutoff and a physical residue cutoff belong to different expansions; they are not simultaneous pointwise restrictions.

The remaining task is to bound the signed primitive determinant incidence with both Möbius factors, the common digit constraint and the shared lift-complement weights. The current comparison is $|\mathcal T|q^{-L-2N}\ll q^\Delta n^{-2+o(1)}$, leaving approximately $q^\Delta n^7$ to save. A positive-energy obstruction is a limitation of that upper-bound method, not a lower bound for the signed sum.

**Lean verification:** The [standalone certificates](../lean/extra/adjacent-degree/README.md) now check the expanded polynomial primitive-triple bridge and the finite adjacent-degree cancellation, including the final boundary. The upstream expansion and the signed estimate remain outside these certificates.

## Review priorities

1. Verify the lower-divisor removal from the original normalized sum, including coarse caps, shared weights, the signed cumulative moment and both prefix-sieve factors.
2. Independently check the ambient short–short overlap, quantitative coefficient bound and factor-count tail before using the two-window matching as an unconditional reduction.
3. Keep the lower cumulative endpoint, small positive physical multipliers, the separately isolated high-conductor block, and the other degree cells and divisor branches open. No result here connects the local calculation to the unavailable verbatim sieve and labelled-projection statements.
