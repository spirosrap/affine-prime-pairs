> **Independent mathematical audit or extension · fixed snapshot.** Selected original passages. [Source and line ranges](../SOURCES.tsv) · [Checks and limitations](../CHECKS.md) · [Open problem](../README.md).

# Separate interior estimates after revision 6

These six modules were developed in a new directory. They are **outside sealed revision 6**. The original Refine extension remains unchanged. The conditional endpoint is the signed limit `Interior729.rest n → 0`. Neither that limit nor `Twin.Full` has been proved.
## Difference between the two existing bulk sums

In [Residual.lean](../lean/src/Residual.lean) `Interior729.residual_identity` gives for all n>0

**Edge.bulk n − Refine.bulk n = Σ (j−n)(k−n) refCoeff j k**

on the ordered region 3≤j,k<n, n<j+k. Edge uses actual B, and Refine uses T=B−refCoeff. The signed reference contribution is bounded by `residual_bound` by 1176n⁴/6ⁿ for all n>0. Both centers are n. The subtraction is unrelated to the earlier center change from 0.73n to n. This result involves neither a full-asymptotic equivalence nor a cancellation assumption.

## What is additionally removed

Throughout this section n,t,s,k,v are natural numbers. [DivisorAverage](../lean/src/DivisorAverage.lean) bounds the square of copSum(k,E) by 2^ω(E)/4ᵏ for monic E, where ω counts distinct prime factors. This uses pre_bound with the cardinality of the actual support. Mapping prime subsets to their radical injects them into the monic divisors of E. Counting monic cofactors bounds the sum of 2^ω(F)/729^deg(F) over degree m by m+1 and over the pool through v by (v+1)². This weight is submultiplicative on monics.

[Partner](../lean/src/Partner.lean) proves `Interior729.uniform_short` for **n>0, t,s≤n and 2k+(n−s+2v)≤t**,

**|Twin.shortCross n t k s v| ≤ (n−s+1)(v+1)⁴ / 4ᵏ.**

This is the product of the two short-divisor weights only. It follows from exact CRT for the hit, the partner identity and averaging the preceding divisor weights over the three factors. The old auxiliary restriction n−s+2v≤60(k−l) and the middle window are absent. The bound may be large at small k.

In [Remove](../lean/src/Remove.lean), within the same Edge.bulk region put L=j+k−n, h=⌊L/4⌋. Keep B unchanged when 4ʰ < (n+1)¹⁰. Otherwise expand both b values by the exact short and balanced decomposition with cutoff h. Remove only short × short. Keep short × balanced, balanced × short and balanced × balanced, averaged over all F with the same shift. `Interior729.rest` sums these retained blocks with the original terminal weights. It is defined directly by the piecewise blocks. In particular it contains no occurrence of the desired asymptotic or a postulated limiting value in its definition.

For each n>0, `far_bound` gives (n+1)⁻⁵ on each selected short × short block. `part_bound` gives (n+1)⁻³ after weighting. `removed_abs` proves the **sum of absolute values of the discarded weighted block contributions** is ≤1/(n+1). The individual polynomial summands within each average can cancel. Consequently

* `bulk_error` gives |Edge.bulk n − rest n| ≤ 1/(n+1).
* `residual_rest_bound` gives |Refine.bulk n − rest n| ≤ 1176n⁴/6ⁿ + 1/(n+1).
* `bulk_difference` and `residual_difference` prove both differences tend to zero. `signed_difference` uses Compare729.bridge_limit to show allSigned−rest→0.

[Reach](../lean/src/Reach.lean) proves `fixed_excess`. For each fixed C∈ℕ, eventually in n, **all** j,k with n≤C(j+k−n) satisfy the selection condition. The eventual threshold may depend on C. The exact selection condition leaves the near-boundary part untouched. `example_inside` checks n=16384 and j=k=8352. This case lies outside the old window and fails the old auxiliary restriction for every l at these cutoffs. It is selected by the new inequality.

## What the limit comparison proves

Let ρ=1−1/1062882. For **n≥4**, `Interior729.finite_rest` proves

**|normalized n − partialS n − rest n| ≤ (9/2)6⁻ⁿ + 4n²/27ⁿ + 63773592nρⁿ + 1176n⁴/6ⁿ + 1/(n+1).**

`direct_limit` proves this comparison error tends to zero. `direct_iff` proves Full ↔ Tendsto rest atTop (𝓝 0) from the comparison and the Euler-product limit. Its 539-declaration closure uses neither bridge_limit nor an earlier full equivalence. `full_iff_rest` supplies a second proof through Edge.full_iff_bulk. All are single limits as n ranges through all natural degrees.

**The remaining missing input** is cancellation of the total retained weighted sum. On the unselected indices it still uses the entire actual B. On the selected indices it still includes all three products involving a balanced factor. No estimate here makes that aggregate o(1). Separate vanishing of its parts would be sufficient and is not required by the equivalence. HighDeletion, the old windowed and rough cancellation inputs, and rectangle limits remain unproved by this work. No reliance on them enters the new estimates.

## Scope of the earlier failed range

[Range50](../lean/src/Range50.lean) proves `split_cut50` for n≥50 and t∈J(n), `shortBlock_bound50` for t,s∈J(n) with bound n²/4^⌊n/50⌋, and `shortTotal_bound50` with bound n⁶/4^⌊n/50⌋. I used the worker's split_cut for n≥100, and explicit quotient bounds and the n=61 case for 50–99. The sealed revision's corresponding statements still require n≥100. This does not extend every theorem with that threshold.
