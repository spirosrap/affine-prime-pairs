> **Independent mathematical audit or extension · fixed snapshot.** Selected original passages. [Source and line ranges](../SOURCES.tsv) · [Checks and limitations](../CHECKS.md) · [Open problem](../README.md).

# Independent extension beyond revision 4

The following results concern the same `Twin.detBlock`, `Twin.model` and `Twin.gap` as the signed snapshot. The worker's 640 declarations were checked separately. These are additional proofs in namespace `Apart`. They reduce the remaining cancellation problem. None supplies a signed limit on a separated rectangle.

## Separation

Let z=ceil(δn), G=`Twin.gap δ n`=n²(detBlock−model), and K(δ)=128/δ⁴+602176δ². [Separation.lean](../lean/extra/mesh/Separation.lean) uses the original ordered degree box J(n)². For an integer l>0 take bucket indices floor(lj/n), floor(lk/n). Keep only pairs whose indices differ by **at least two**. This requires a full intervening cell, so each retained rectangle is a positive distance from the diagonal at that fixed mesh.

* `band_inclusion` proves that every omitted pair is in the band |j−k|≤floor(2n/l) for n>0. From `Twin.band_count`, `near_count` obtains at most 5n²/l omitted ordered pairs whenever 1≤l≤n.
* For each fixed real 0<δ<1/400, `near_bound` proves that eventually in n, **simultaneously for every 1≤l≤n**, removing those pairs from the integral with the sampled weights changes it by at most 5K(δ)/l. This follows directly from the count, |sampled weight|≤1 and the absolute bound on G. It is about the normalized discrepancy at fixed δ.
* [FarCells.lean](../lean/extra/mesh/FarCells.lean) adapts the continuity argument of the worker's Sampling proof. `fine_grid` gets uniform weight approximation for every sufficiently large m on grids l=1000m. `approx` then proves that for each fixed δ in the stated interval and each ε>0, for all sufficiently large m and then for all sufficiently large n, the absolute difference between the original weighted gap integral and its separated sampled sum is ≤ε. The n threshold may depend on m and δ. This is the point at which the growth of K as δ shrinks matters.

The sufficient hypothesis `SparseGrids δ` asks for **each M** some m>M such that every ordered interior cell pair at l=1000m with indices differing by at least two has unweighted cellSum tending to zero in n. All cells on this one grid share the same δ and m. The δ is fixed as the mesh is refined. No uniform rate across all meshes is required. `follows` proves that `Twin.CellLimits δ` implies this condition. `sampled_identity` and `sampled_limit` express and pass to the limit in a fixed finite sum over only these cells. `sparse_limit` uses SparseGrids δ to deduce convergence of the original weighted discrepancy for that δ. In particular an arbitrarily fine sequence of such grids suffices.

`Separated` requires that for every η>0 there exists a δ in (0,η) satisfying SparseGrids δ. `sufficient` derives `Twin.weighted_comparison` from it. `conditional` still takes **HighDeletion, SmallFactorTail and Separated** to conclude Full. Its statement and dependency check do not supply those inputs. No assertion is made that the sufficient conditions are necessary or strictly weaker in truth value.

## Counting measure

[Density.lean](../lean/extra/mesh/Density.lean) addresses the local sufficient criterion following equation (10a) of the supplied note. `scale_exact` checks n²|G|=n⁴|detBlock−model|. For τ>0 let E be pairs in the box for which this quantity is strictly greater than τ. The denominator for exceptional counts in the formalization is n². An estimate with exceptional fraction measured relative to |J|² also suffices since |J|²≤n² for positive n.

`comparison_mass` proves, for each fixed 0<δ<1/400, eventually in n and then for all τ>0,
**Σ |G| ≤ τ + K(δ) |E|/n²**.
The sum is over the entire ordered box. `LocalLimit δ` requires |E|/n²→0 for each τ>0. `local_mass` proves this input implies the sum of absolute gaps tends to zero for a fixed δ in range. `mass_local` proves the converse even without the δ range. `local_cells` deduces every required signed cell limit from the local hypothesis using the absolute sum. The hypothesis itself remains open. No individual bound or normalization in the worker proof establishes that density limit.
