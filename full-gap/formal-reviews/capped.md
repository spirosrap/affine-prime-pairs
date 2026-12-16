> **Author’s guide to revision 7 · no independent verdict.** Selected original passages. [Source and line ranges](../SOURCES.tsv) · [Checks and limitations](../CHECKS.md) · [Open problem](../README.md).

# Revision 7 · Strict caps and the weighted determinant sum

**The full asymptotic remains open.** Lean proves the strict algebraic identity, two counterexamples, the signed finite expansion and the implication from four explicitly stated estimates to a comparison of rates. The comparison with an error of order n^(−1/5) is conditional. Even with all four estimates, the final signed scalar has not been shown to tend to zero.
## Full target

All Lean names below are in Twin. K is GaloisField 3 6 with cardinality 729 and characteristic 3. R is K[X]. M n contains exactly the monic polynomials of natDegree n. Its cardinality is 729ⁿ. N n counts each base polynomial P in M n once if both P and P+C(1) are irreducible. The shift preserves the monic degree for n>0. There is no composition or subsequence restriction. See [Space](../lean/src/Space.lean) and [Constant](../lean/src/Constant.lean).

The normalization is n²N n / 729ⁿ. The positive constant S is the limit, defined as the infimum, of the products up through degree m of 1−1/(729^deg P−1)² over monic irreducibles. Full says normalized tends to S as n tends to infinity through all natural numbers. Equivalently Δ n = normalized n − S tends to zero. full_iff_ratio also verifies the ratio formulation. These equivalences supply no proof of convergence of the counts. The published thin-family scope is recorded in [the original scope](../../README.md).

## Strict boundary and the two failure modes

Use r for the degree of the monic C and c for its cap. The argument t in [StrictCap](../lean/src/StrictCap.lean) is r. The research note uses t for the cap. Write

~~~text
Q(r,c,C) = −Σ μ(D)μ(G)    over ordered monics DG | C with deg D + deg G ≤ r−c.
J(r,c,C) = −Σ μ(D)μ(G)    over ordered monics DGU=C with all three degrees < c.
~~~

These are lowQ and tripleSum. The first is the expanded convolution from (46a). The ordered factors may overlap and the proof applies to prime powers. The third factor in tripleSum is explicitly summed at the complementary degree and tested for equality and strict degree. cap_support also proves the three pairwise strict lower bounds on degree sums, and capJ_zero excludes a prime divisor of degree ≥c.

* strict_cap_identity proves μ(C)=Q+J for every natural r,c, every C∈M r, c≤r and r<2c. In particular this covers the stated range r/2<c<r and the valid endpoint c=r>0. The proof uses balanced_identity at c−1. Two marks both of degree ≥c cannot divide C as a product. The surviving square of degrees below c is split at i+j≤r−c. strict_triples proves that the complementary strict inequality is exactly the cap on the third factor.
* [strict_counterexample](../lean/src/CapExamples.lean) proves over F₇₂₉ that for C=X³, r=3, c=2, μ=0, Q=1, J=−1 and the relaxed J=1. On natural degrees, allowing ≤2 on all three factors is exactly tripleSum 3 3. Holding Q fixed gives 2 instead of 0.
* half_counterexample proves over F₇₂₉ that C=X², r=2, c=1 gives μ=0, Q=1 and strict J=0. The requirement r<2c matters independently. lowQ includes every degree pair of total at most r−c even at this invalid endpoint. The shorter auxiliary capQ is identified with lowQ only under r<2c.

The separate [finite enumeration](../checks/caps/compare.py) is over F₃, for degrees 1 through 6. It generates irreducibles by trial division and enumerates the prime multisets of each monic. Each prime multiplicity is distributed over the three ordered factors, with at most one copy per signed factor. The independent script verifies the monic count at every degree. The researcher's [loop](../checks/research/check_triples.py) includes c=r. With Q fixed, the relaxed test fails in 1,325 of 2,052 cases with r/2<c<r and in all 1,092 cases at c=r, giving 2,417 of 3,144 overall. At 2c=r, the strict formula fails in 321 of 819 cases. These counts are numerical checks only.

## Full weighted sum and missing estimates

See [CapRegion](../lean/src/CapRegion.lean), [CapBracket](../lean/src/CapBracket.lean), [CapWeighted](../lean/src/CapWeighted.lean) and [CapRates](../lean/src/CapRates.lean). The definitions use ordered degrees j,k≤n. Set r=min(j,k), s=max(j,k), x=r/n and y=s/n. The first four inequalities in capRetained are integer comparisons with denominators cleared, followed by the real entropy test. For n>0 the region is exactly

~~~text
0.6 < x ≤ y < 10500/12167,   x > 0.82505y,   x+y < 1.575,
H(x,1−y) + H(1+x,1−x) − (1−x)log 27 > −1/20000,
H(t,u) = t log t − u log u − (t−u)log(t−u).
~~~

high_region proves j+k>n. region_window places the degrees inside the original smooth window. f is (x−0.73) times the product of the two smooth steps in [base §4](../notes/frozen-base.md). Each bracket uses the divisor degree j on F=AD and k on F+1=BE, so the complementary degrees are n−j and n−k. Its normalization is 729^(−n). The four rough flags exclude primes of degree below z=⌈n^(4/5)⌉. rough_mul identifies their product with the two full rough flags. The determinant condition is BE−AD=1. Reversing the order gives BE−AD=−1 in sorted coordinates by negative_swap. The ordered square counts both orientations off the diagonal and only +1 on the diagonal. No extra factor of two occurs.

The common cap is c=n−ℓ with ℓ=max(⌊499997n/1000000⌋,⌊(99999n+100000(n−r))/250000⌋). This is the simultaneous prescription in §3 with σ=10^(−6). jointCap_range proves both strict cap conditions, both complementary degrees below the cap and both short length thresholds >0.04n for n≥100 on this region. capLength_tests checks the first or the second arithmetic test in (47a). These finite thresholds do not give an onset for the analytic estimates.

Write W(g) for n² times the sum of f(j/n)f(k/n)g(n,j,k) over the ordered region. rawTotal=W([μ,μ]) and cappedTotal=W([J,J]). For every n≥100, triples_block_eq and capped_exact give

~~~text
cappedTotal = rawTotal − W([Q,μ]) − W([μ,Q]) + W([Q,Q]).
Δ = transferError + W([Q,μ]) + W([μ,Q]) − W([Q,Q]) + cappedTotal.
~~~

The second line is capped_balance. transferError is defined by subtraction as Δ−rawTotal. The identity is unconditional and does not estimate that error. The sign of the cross term changes when solving for Δ. In particular, dropping both mixed terms does not justify dropping the cross term.

The following four propositions are explicit **unproved** premises of capped_rate and full_iff_capped. Each constant is real, nonnegative and independent of n and the degree pair. Thresholds and constants may differ between propositions.

| Proposition | Required estimate for all sufficiently large n |
| --- | --- |
| CapTransfer | Absolute value of Δ−rawTotal ≤ C n^(−1/5). This is the needed consequence of (45a), including deletion, the moving rough cutoff and transfer. |
| CapLeftProgression | Every ordered pair in region n satisfies absolute [Q,μ] ≤ C/n¹⁰. |
| CapRightProgression | Every ordered pair in region n satisfies absolute [μ,Q] ≤ C/n¹⁰. |
| CapCrossEstimate | Every ordered pair in region n satisfies absolute [Q,Q] ≤ C/n¹⁰ with rough flags and the common prescribed cap. |

The last three conditions use only exponent 10 of the proposed arbitrary-power estimates in [triples §3](../notes/triples.md). They are statements about normalized signed block sums, after summing the marked lengths. No progression, inverse, derivative or rough sieve-replacement estimate from the notes has been treated as a theorem. weightedRegion_bound proves the cost at most 4n⁴ times a uniform block bound for n>0. tenth_weighted proves that C/n¹⁰ suffices for the stated fifth-power rate. capped_rate proves the bound |Δ−cappedTotal|≤C n^(−1/5) eventually **under all four premises**. fifth_limit and full_iff_capped then give Full ↔ CappedCancellation under those same premises.

**The signed remainder is open.** CappedCancellation means for every real ε>0 there exists a natural N such that for every n≥N, |cappedTotal n|<ε. This is one limit through all n with z and c as above. The comparison, even if established unconditionally, would still require signed cancellation. The older RoughCancellation route instead fixes δ before sending n to infinity and then takes δ down to zero. A fixed-δ eventual statement gives no automatic estimate along δ=n^(−1/5).

## What the unconditional cross-term estimate covers

[CapCrossBound](../lean/src/CapCrossBound.lean) proves a bound and a limit for an **unsieved** average with cap ⌈n/2⌉ on both sides. capCross n t s averages over F∈M n the product of the sums of Q on its monic divisors of degree t and on the monic degree-s divisors of F+1. The signs and ordering are unchanged. This cap lets the two marked moduli fit the CRT budget. For n≥100 and t,s in the open window (0.599n,0.864n),

~~~text
|capCross n t s| ≤ n⁴·3/2^⌊n/50⌋ + n²/4^⌊n/50⌋.
~~~

capCross_split separates the signed short rectangle and the remaining degree pairs. The latter have at least one long mark. The proof uses signed cancellation on that mark and ordered_reciprocity inside the CRT range. capCross_weighted_limit proves W(capCross)→0. The researcher's lowBoth instead carries four rough flags and uses jointCap, which can be smaller than ⌈n/2⌉. CapCrossEstimate remains unproved. The unsieved limit gives neither the two rough progression estimates nor the signed remainder.
