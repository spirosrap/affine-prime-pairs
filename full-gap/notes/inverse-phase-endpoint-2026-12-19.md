# The inverse phase at the even-degree endpoint (19 December 2026)

**Status.** AI-assisted working notes for the fixed shift \(+1\) over \(\mathbb F_{729}\). The identities below are separate from the provisional bounds. This is not an independently reviewed or Lean-checked proof, and no novelty is claimed.

## Exact reduction

Use the two-Möbius notation from the [two-tail diagnostic](two-tail-diagnostic-2026-12-19.md): \(L=QZ-BC-1\), \(n=2m\), and \(K_s(L)=q^s(d_s(L)-d_{s-1}(L))\) for nonzero \(L\), with \(d_s\) the monic divisor count. Complementing divisors gives:

- If \(\deg L=n-1\), then \(d_m(L)=d_{m-1}(L)\), so \(K_m(L)=0\).
- If \(\deg L=n-2\), then \(d_m(L)=d_{m-2}(L)\), so \(K_m(L)=-qK_{m-1}(L)\).

The exact-degree mask is the difference between requiring the coefficient of \(T^{n-1}\) to vanish and requiring both top coefficients to vanish. This excludes \(L=0\); unrestricted exact hits are accounted for separately. Taking both top coefficients into account uses the conductor margin gained by lowering the denominator degree, so this alone gives no decay in \(n\).

In the switched sum, put \(r=m-1\), \(u=m-b\), \(v=m-k\), \(d=u+v\). For a primitive additive witness \(a/R\) of denominator degree \(r\), write \(aC=RP+U\) and \(aZ=RS+V\). The short-factor averages retain \(\deg U\le u\), \(\deg V\le v\) and \(W=PZ-SC=(CV-UZ)/R\) with \(\deg W<d\). On the coprime \(C,Z\) part, the surviving phase is
\[
e_q\!\left([T^{d-1}]W-[T^{-1}]\frac{W\bar Z}{C}\right),
\]
where \(\bar Z=Z^{-1}\bmod C\). The weight \(q^{-1}-\mathbf 1_{[T^u]U=0}\) stays signed. This uses the original additive witnesses, not a replacement by primitive multiplicative characters.

For fixed \(W\ne0\) of degree \(w\), the witness weight on this coprime part depends only on \(C,Z\bmod W\) and their first \(d+1-w\) coefficients below the leading terms. In each class, before the coprimality restriction, one can vary \(C=C_0+WX\) and \(Z=Z_0+WY\) with \(\deg X<k-1\) and \(\deg Y<b-1\). The inverse phase still varies on these intervals.

## Provisional bounds and what is missing

In the test cell \(b/n\to0.32,\ k/n\to0.26\), there are two working estimates on the coprime part, before restoring degree weights. The short-\(W\) estimate through \(\deg W\le0.006n\) is exponential but depends on an unchecked sharpening of an inverse trace-sum bound. A separate signed generating-function estimate for \(\deg\gcd(W,CZ)\ge\lceil3\ln n\rceil\) proposes a bound of \(O_q(n^{4-3\ln20})\). Neither is asserted as independently established. Finite checks concern identities only.

The remaining large-\(W\), small-gcd range is open. Grouping different \(W\)'s can reduce the common \(Z\)-interval to at most one point, removing the averaging used for a fixed \(W\). The noncoprime \(C,Z\) contribution is also untreated by these estimates. This checkpoint gives no full endpoint estimate or gap-one asymptotic.
