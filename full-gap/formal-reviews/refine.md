> **Independent mathematical audit or extension · fixed snapshot.** Selected original passages. [Source and line ranges](../SOURCES.tsv) · [Checks and limitations](../CHECKS.md) · [Open problem](../README.md).

# Separate mathematical work on the revision 5 signed triangle

**Checked results.** I improved the finite comparison error for the worker's exact `Twin.allSigned`, obtained exact cancellations along the degree-one boundary and uniform signed row and column estimates, and reduced the remaining problem to an interior sum with a different center. The interior sum is still unproved to tend to zero.
## Uniform finite comparison

In [Translate.lean](../lean/src/Translate.lean), `Refine.cell n j k` is exactly `Twin.twoSigns n j k` if j+k>n, zero otherwise. `Refine.cell_eq` proves that throughout 0≤j,k≤n at every n>0 it equals B(n,j,k)−refCoeff(j,k). The proof uses the revision 5 determinant identity on the strict high triangle and the exact low CRT identity elsewhere. In particular this does not extend the hit probability formula to a low fiber with multiple points.

Let T(n,c) be the sum of cell times (j−c)(k−c) over 0≤j,k≤n. `Refine.center_eq` identifies T(n,0.73n) with the original allSigned exactly. Here Q(n)=729ⁿ and partialS n is the Euler product truncated through degree n.

For **all n>0 and real c with |c−n|≤n**, `Refine.signed_error` proves

**|normalized n − partialS n − T(n,c)| ≤ (9/2)(1+2|c−n|)6⁻ⁿ + 4n²/27ⁿ.**

In particular `Refine.sharpened` proves for every n>0

**|normalized n − partialS n − allSigned n| ≤ (9/2)(1+0.54n)6⁻ⁿ + 4n²/27ⁿ.**

The worker's comparison bounds the low triangle and the high reference separately. Here I retain their cancellation in the complete reference square. For every c the actual weighted square equals corr by `Twin.centered`. For the reference square I adapt [the earlier Gram identity](../lean/src/Model.lean). Write a(s,j) for the normalized signed coefficients requiring the selected primes in s, W(s) for their product weight, z(s,n)=Σ(n−j)a(s,j), and L(s) for its limiting value. With Z(s,n,c)=Σ(c−j)a(s,j), the change is (c−n)Σa(s,j). The earlier `Audit.z_error` and `Audit.first_bound` cost 6⁻ⁿW(s) and 2·6⁻ⁿW(s), respectively. Thus |Z−L|≤(1+2|c−n|)6⁻ⁿW(s). Since 1+2n≤6ⁿ and |L|≤W, |Z+L|≤3W. Summing the difference of squares with ΣW²≤3/2 yields 9/2. The signed comparison finally uses the positive-degree prime-power bound. This proof needs neither the worker's `determinant_error` nor the quadratic contraction. To compare to S, the earlier `Audit.product_tail` in [Coefficients.lean](../lean/src/Coefficients.lean) allows adding 4/(728·729ⁿ) by the triangle inequality.

## Exact edge and row cancellation

`Refine.row_identity` uses total signed divisor sums on F and F+1. For every n>0, 0≤j≤n, in either orientation, the sum of high twoSigns along that row or column is **−Σ_{k=0}^n refCoeff(j,k)**. By `Refine.row_bound` its magnitude is ≤42/6^(j+n). The estimate controls the signed sum. It permits individual entries to cancel. Symmetry is used only for refCoeff.

[LinearExact.lean](../lean/src/LinearExact.lean) proves `Refine.prefix_for_prime` for every monic linear P and m≥0, namely copSum m P=729⁻ᵐ. Removing that one prime in the finite prefix recursion multiplies the preceding value by 1/729. The unconstrained prefix is zero in positive degrees. Summing over the 729 monic linear primes with μ(P)=−1 gives `linear_reference`. Only one high entry remains in a degree-one row. For **every n>0**, including n=1, the exact results are

* `Refine.linear_signed` gives twoSigns(n,1,n)=twoSigns(n,n,1)=729⁻ⁿ.
* `Refine.linear_actual` gives B(n,1,n)=B(n,n,1)=729^(1−n).

## Interior reduction

In [Interior.lean](../lean/src/Interior.lean) put ρ=1−1/1062882. `Refine.thin_residual` proves for all n≥2, j,k≤n, j+k>n and min(j,k)≤2 that |twoSigns|≤31886796·ρⁿ. The earlier [quadratic oscillation](../lean/src/Oscillation.lean) gives a two-step contraction for unit classes modulo an arbitrary monic quadratic. [ClassMean](../lean/src/ClassMean.lean) controls the common mean. [Endpoints](../lean/src/Endpoints.lean) gives 31886502·ρⁿ for the actual unsieved B, and the reference bound adds at most 294·ρⁿ. The rate is close to one and this quantitative bound is weak at moderate n.

The change to center c=n kills all terminal weights. Let I(n)=`Refine.bulk n` sum (j−n)(k−n)·twoSigns over **3≤j,k<n with j+k>n**. For n≥4, `two_missing` proves the exact identity

**T(n,n)−I(n)=(n−2)(twoSigns(n,2,n−1)+twoSigns(n,n−1,2)).**

The lower bound n≥4 prevents double counting the coincident pair at n=3. `finite_bulk` now gives

**|normalized n − partialS n − I(n)| ≤ (9/2)6⁻ⁿ + 4n²/27ⁿ + 63773592·nρⁿ.**

Each comparison error tends to zero. `Refine.full_iff_interior` proves `Twin.Full ↔ Tendsto Refine.bulk atTop (𝓝 0)` without the worker's equivalence, either full-iff-high theorem, the open cancellation predicates or the worker's combined finite estimate. `Refine.interior_iff` then uses the worker's equivalence to relate AllSignedCancellation to the same interior limit. Neither route bounds that interior sum by o(1). In particular row and column cancellation can coexist with large weighted interior contributions.
