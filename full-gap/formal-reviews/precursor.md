> **Author’s guide to revision 7 · no independent verdict.** Selected original passages. [Source and line ranges](../SOURCES.tsv) · [Checks and limitations](../CHECKS.md) · [Open problem](../README.md).

# Interior estimates preceding the capped calculation

These results are included because the independent unsieved cross-term proof uses the fixed-mark estimates. They are separate from the rough transfer in (45a). The first 44 modules are the revision 5 sources. The first 50 are also the common prefix with revision 6. The auditor's Edge modules and the joint comparison remain in revision 6. No equivalence from either handoff supplies an analytic estimate.

For n≥100 take t,s in J n, so 0.599n<t,s<0.864n. Put u(t)=⌊(1000t−501n)/2000⌋. The ordered part at i,j of H is the sum of μ(D)μ(G) for monics D,G of those degrees with DG dividing H. orderedWeight sums this over the degree-t monic divisors of F. orderedCross averages the two such weights on F and F+1 over M n. The right pair of mark lengths is d,e. The CRT condition is

~~~text
(n−t)+i+j + (n−s)+d+e ≤ n.
~~~

[FixedHit](../lean/src/FixedHit.lean) and [OrderedSwitch](../lean/src/OrderedSwitch.lean) retain the actual product divisibility. In particular degreeHit_eq gives a product of two normalized Möbius sums over divisors coprime to the opposite modulus E, divided by 729^(a+deg E), when the outer complementary factor of degree a is coprime to E. Otherwise it gives zero. [OrderedReciprocity](../lean/src/OrderedReciprocity.lean) interchanges the two pairs only under this CRT condition. It does not assert symmetry outside the degree budget.

1. [OrderedBound](../lean/src/OrderedBound.lean) proves interior_ordered. If i and j are both above u(t), the ordered correlation is bounded in absolute value by 9/4^⌊n/50⌋ inside that range. Neither d nor e must be long. [SingleMark](../lean/src/SingleMark.lean) gives the bound 3/2^⌊n/50⌋ with just i above u(t). These are signed bounds before the outer absolute value.
2. For each side use the exact balanced_identity. The short part is the negative sum with both degrees at most u. The long part is the positive sum with both above u, up to the divisor degree. For the weighted double sum use the same w n t = n f(t/n) on each side. The double-short sum shortTotal has absolute value at most n⁶/4^⌊n/50⌋. [InteriorSum](../lean/src/InteriorSum.lean) bounds the inside long-long part by 9n⁸/4^⌊n/50⌋. [MixedMarks](../lean/src/MixedMarks.lean) and [Outside](../lean/src/Outside.lean) include both mixed orientations and the long-long part. Together their contribution inside the CRT range, coveredTotal, has absolute value at most 27n⁸/4^⌊n/50⌋ and tends to zero. outsideTotal contains their signed complement.
3. [MarkRow](../lean/src/MarkRow.lean) proves the complete sum over 0≤j≤t is zero for each fixed i<t. This uses μ convolved with the constant function on the quotient by the first mark. [TailRow](../lean/src/TailRow.lean) uses this cancellation before bounding the part beyond CRT. Fix i>u(t) and d,e. If i+u(t)+(n−s+d+e)≤t, the entire over-budget j-tail is long. Its signed sum has absolute value at most 3n/2^⌊n/50⌋. The reverse orientation uses reciprocity on the inside prefix only. Nothing here controls an arbitrary subset of that tail.
4. [TailSplit](../lean/src/TailSplit.lean) chooses the long side in each mixed orientation and the first side in the long-long term. Each tail is used once. [Far](../lean/src/Far.lean) proves |tailTotal|≤9n⁸/2^⌊n/50⌋ and tailTotal→0. The rest, farTotal, retains rows where even replacing the second mark by u(t) leaves the sum above the CRT budget, with the chosen orientation. tail_example proves both index regions occur at n=10000m, t=s=6800m for every positive integer m. This is a degree example, with no claim that a particular coefficient is nonzero.

The finite inequality far_error, for n≥100, is

~~~text
|normalized n − partialS n − (deleted n + farTotal n)|
 ≤ 32n²/2ⁿ + 4n²/27ⁿ + n⁶/4^⌊n/50⌋ + 27n⁸/4^⌊n/50⌋ + 9n⁸/2^⌊n/50⌋.
~~~

full_iff_far is an unconditional equivalence with deleted n + farTotal n → 0. That limit remains open. full_iff_far_of_deletion instead uses HighDeletion explicitly. The signed comparison allSigned−Edge.bulk → 0 in [revision 6](joint.md) also gives no proof that either sum vanishes. The cap and balanced decompositions are different. The bounds above cannot be substituted for the open hypotheses in [CapRates](../lean/src/CapRates.lean).
