# Gap one among all monic polynomials over $\mathbb F_{729}$

**Status update · 23–24 December 2026.** The exact all-monic shift-one asymptotic at 729 is established by Du–Shen–Wang’s external theorem and its independently replayed Lean proof. See the [verification record](notes/du-shen-wang-v060-replay.md). The following notes preserve the historical route, whose separate signed cancellation remains unproved.

**Historical checkpoint · 16 December 2026.** Lean verifies several ways to express the missing cancellation and proves estimates on parts of the sum. The two factorizations are coupled by a difference of one. We still lack a bound on their remaining **joint signed contribution**. The [original theorem](../README.md) concerns a thin family of quadratic compositions. Its positive density within that family does not give the full count. The general odd-field note remains **UNVERIFIED**.

[Build and test these results](CHECKS.md) · [Frozen versions](REVISIONS.tsv) · [Sources and changes](SOURCES.tsv) · [Update paths](FILES.txt)

**17 December follow-up:** [Fourier and determinant working note](notes/fourier-and-determinant-2026-12-17.md). The note records a low-frequency reduction, a limitation of determinant completion, and a proposed conditional estimate for pairs hitting many prime-degree segments. The full asymptotic remained open by this route.

**17 December · Full-count reduction:** The [half-degree working calculation](notes/half-degree-2026-12-17/q729-half-degree-mixed.md) writes $\Lambda=K-H$ for all positive-degree monics, including prime powers. The $K\times K$ term gives the singular series; both mixed terms are $O(d\,2^{-d/2})$. Separate AI-assisted audits check the [mixed bound](notes/half-degree-2026-12-17/q729-mixed-term-independent-audit.md) and [three high-degree exclusions](notes/half-degree-2026-12-17/q729-HH-region-independent-audit.md) from the cited estimates. The remaining signed $H\times H$ sum is over $\min(a,b)>0.60d$, $\min(a,b)>0.825\max(a,b)$ and $a+b<1.575d$. In particular, it still includes $a=b=0.70d$. Its vanishing is unproved. This calculation is not formalized in Lean, and no novelty or peer review is claimed.

**18 December follow-up:** [Centered distinct-prime correlation](notes/centered-prime-pairs-2026-12-18.md). A fixed-slope four-shift input removes the whole inverse-class mean in one rank-zero block. The centered correlation with growing slopes remains open.

**19 December follow-up:** [Ambient Fourier bands for the two-Möbius branch](notes/ambient-fourier-bands-2026-12-19.md). An AI-assisted working estimate covers denominators through degree $0.45n$ in the test cell and gives a uniform degree box for the upper band. The remaining frequencies and the full asymptotic were open by this route.

**19 December · Joint-averaging follow-up:** [Fourth-moment estimate](notes/joint-moment-2026-12-19.md). The broader uniform range comes from averaging the product of the two character sums, with endpoint checks for the conductor bounds.

**19 December · Two-tail diagnostic:** [Centered signed correlation](notes/two-tail-diagnostic-2026-12-19.md). The single-tail bound saves in the first omitted both-cap case; the two tails reduce to an unproved prime-divisor-weighted Möbius contrast. This does not enlarge the published band.

**20 December follow-up:** [Signed remainders at q=729](notes/q729-signed-remainders-2026-12-20.md). This working checkpoint separates the ambient critical strip from the even-degree primitive determinant benchmark and records the still-open signed estimates.

## What would settle the question

Set $q=729$. Let $M_n$ contain all monics of degree $n$ in $\mathbb F_q[T]$. Count each $P\in M_n$ once when $P$ and $P+1$ are irreducible. Write this count as $N_n$. For monic irreducibles $\pi$ put

$$
S=\prod_\pi \left(1-\frac{1}{(q^{\deg\pi}-1)^2}\right),\qquad
\Delta_n=\frac{n^2 N_n}{q^n}-S.
$$

[`Twin.Full`](lean/src/Constant.lean) asks whether $\Delta_n\to 0$ through **all** natural degrees. The positive product is the limit of products by degree. For $n>0$, write $b_j(P)$ for the sum of polynomial Möbius $\mu(D)$ over monic degree-$j$ divisors of $P$. Let $B_{jk}$ be the uniform mean of $b_j(P)b_k(P+1)$ on $M_n$. The reference coefficient $R_{jk}$ sums $\mu(D)\mu(E)q^{-j-k}$ over coprime monics of degrees $j,k$.

The [CRT calculation](lean/src/Blocks.lean) gives $B_{jk}=R_{jk}$ for $j+k\le n$, including equality. For $0\le j,k\le n$ with $j+k>n$, a fixed pair $D,E$ has at most one hit $BE-AD=1$, with $A,B$ monic of degrees $n-j,n-k$. Even a coprime pair with **no** hit contributes to the centered discrepancy. [The signed determinant sum](lean/src/SignedDeterminant.lean) is

$$
\operatorname{allSigned}(n)=
\sum_{j+k>n}(j-.73n)(k-.73n)(B_{jk}-R_{jk}).
$$

**`Twin.full_iff_allSigned` proves that `Twin.Full` is equivalent to this sum tending to zero.** The equivalence is unconditional. The limit is unproved. Marginal estimates, density heuristics and agreement between two candidate remainders do not determine that limit.

## What Lean checks

The profiles below name exact frozen module lists. The files in [formal-reviews](formal-reviews/) are selected passages from the mathematical assessments. They distinguish separate checking from new proofs supplied by the reviewer. The revision 7 guide is the author's account. `Independent` means a separate calculation or build within this project. There is no claim of peer review or settled novelty.

| Version | Result and boundary |
| --- | --- |
| [r1-det](lean/src/Rough.lean) · 10 modules | Exact divisor inversion, the prime-power correction, determinant fibers and the finite split into low, deleted and smooth contributions. The [low review](formal-reviews/low.md) covers this common foundation. |
| [r2-low](lean/src/ActualLow.lean) · 17 | For $n>0$ the low part differs from the product through degree $n$ by at most $32n^2/2^n$. The prime-power correction is at most $4n^2/27^n$. [`full_iff_high`](lean/src/Reduction729.lean) reduces the question to `deleted + smooth` tending to zero. The [independent proof](lean/extra/low/Agreement.lean) compares two low estimates and tests the failure at $n=0$. |
| [r3-sieve](formal-reviews/sieve.md) · 26 | With no factors below degree $z$, the absolute block bound is $128/z^4$ for $n,z>0$, $8z\le n-j,n-k$ and $(n-j)+(n-k)+8z\le n$. The [uniform extension](lean/src/Uniform.lean) controls certain exceptional sets and narrow strips. This leaves the bulk. |
| [r4-signed](formal-reviews/signed.md) · 34 | Separate signed and unsigned one-variable estimates and a reduction to rectangle comparison. The [mesh extension](formal-reviews/mesh.md) gives a separated-cell criterion. The required signed cell limits remain assumptions. |
| [r5-centered](formal-reviews/centered.md) · 44 | The all-degree equivalence above and separate rough parity results. [Refine](formal-reviews/refine.md) improves the comparison error, treats linear and quadratic edges and retains an interior sum of $B-R$. The [edge approach](formal-reviews/high.md) uses actual $B$ with center $n$ and $3\le j,k<n$, $j+k>n$. |
| [r6-joint](formal-reviews/joint.md) · 72 | `allSigned` and `Edge.bulk` differ by $o(1)$. With $L=j+k-n$, [`full_iff_deep`](lean/src/Shifted.lean) changes the weight on the whole high triangle to $(L-1)(L-2)/2$. The first two layers disappear by reweighting. This gives no separate estimate on each old layer. |
| [r7-capped](formal-reviews/capped.md) · 75 | A different branch after the first 50 modules. [Interior estimates](formal-reviews/precursor.md) reduce the unsieved problem to `deleted + farTotal`. Strict caps, counterexamples and a finite expansion are proved. Four further estimates are hypotheses. |

The separate [post-r6 interior calculation](formal-reviews/interior.md) takes $h=\lfloor L/4\rfloor$ on the edge interior. Where $4^h\ge(n+1)^{10}$ it discards the short × short contribution at a total cost at most $1/(n+1)$ in the sum of absolute **weighted block totals**. The remaining mixed, balanced and unselected terms are still coupled. [`Interior729.full_iff_rest`](lean/src/Remove.lean) expresses the result. [`Twin.full_iff_rest`](lean/src/InteriorSum.lean) belongs to the other branch and uses a different sum.

## How the rough and capped routes differ

For the [rough route](lean/src/Reduction729.lean), `HighDeletion` asks for uniform exponential decay for $j+k>n$ outside the [joint plateau](lean/src/Window.lean) where both $j/n$ and $k/n$ belong to $[.600,.863]$. `SmallFactorTail` bounds the discarded smooth average by $C\delta$ with a common constant for fixed $0<\delta<1/400$ and sufficiently large $n$ depending on $\delta$. Given both, `full_iff_rough` still requires `RoughCancellation`. For each tolerance, choose an upper bound on $\delta$, then fix any smaller positive $\delta$, then take $n$ large with $z=\lceil\delta n\rceil$. The [strict-slack transfer](notes/transfer.md) uses the smaller range $0<\delta\le 10^{-9}$. A varying cutoff needs its own uniform argument. [`conditional_rectangles`](lean/src/Rectangles.lean) uses `RectangleComparison` as a third premise.

For the [strict cap identity](lean/src/StrictCap.lean), $C$ is monic of degree $r$ and $c\le r<2c$. Write $\mu(C)=Q(C)+J(C)$. The first term sums $-\mu(D)\mu(G)$ over ordered monics with $DG\mid C$ and $\deg D+\deg G\le r-c$. The second sums the same signed weight over $DGU=C$ with **all three degrees strictly below** $c$. Shared factors are allowed. [Lean counterexamples](lean/src/CapExamples.lean) use $X^3,c=2$ for wrongly relaxing the cap with $Q$ fixed and $X^2,c=1$ for wrongly including $r=2c$.

In the [specified ordered region](lean/src/CapRegion.lean), now $z=\lceil n^{4/5}\rceil$. Let $W$ include the $n^2$ factor, both smooth weights, and the normalized rough determinant brackets with their prescribed common cap. For $n\ge100$, [`capped_balance`](lean/src/CapWeighted.lean) gives

$$
\Delta_n=\mathrm{transferError}+W[Q,\mu]+W[\mu,Q]-W[Q,Q]+W[J,J].
$$

The transfer error is defined by subtraction. [`capped_rate` and `full_iff_capped`](lean/src/CapRates.lean) assume **`CapTransfer`** at order $n^{-1/5}$ and **`CapLeftProgression`, `CapRightProgression`, `CapCrossEstimate`** at order $n^{-10}$ uniformly per eligible block. All four are open in Lean. Even given them, `CappedCancellation` asks for $W[J,J]\to0$. The [unsieved cross estimate](lean/src/CapCrossBound.lean) uses $\lceil n/2\rceil$ on both sides. It does not supply the rough estimate with `jointCap`.

## Reading the informal calculations

These are working arguments. Review coverage is specific to each cited version and hypothesis. In particular the [base review](reviews/smooth-and-inverse.md) concerns $729$. The larger-field calculations in the base note are outside that verdict. The progression and character inputs are [Sawin, Theorem 1.7](https://arxiv.org/pdf/2102.09730v2#page=5) and [Sawin–Shusterman, Theorem 2.1](https://arxiv.org/pdf/1808.04001v2#page=8). The relevant complete sums use [Cochrane–Pinner, Theorem 1.1](https://www.math.ksu.edu/~cochrane/research/stepmix.pdf#page=3) and the [Weil bound as stated by Winger, Theorem 5.1](https://people-new.math.ethz.ch/~pink/Theses/2020-Bachelor-Moritz-Winger.pdf#page=19). References follow the existing audits. Their proofs were neither formalized here nor rechecked for this release.

| Reading order | Independent coverage and remaining difficulty |
| --- | --- |
| [Smooth divisors](notes/frozen-base.md) · [inverse averages](notes/inverse-averages.md) · [rough transfer](notes/transfer.md) | The [base](reviews/smooth-and-inverse.md), [transfer](reviews/transfer.md) and [projection](reviews/projection.md) arguments use Sawin's progression estimate for squarefree moduli with a unit residue and Sawin–Shusterman's translated character estimate. The base review also invokes Cochrane–Pinner for complete sums. The strict margins and order of limits matter. |
| [Signed denominators](notes/signed-denominators.md) · [error budget](notes/audit-and-budget.md) | [Reduced denominators](reviews/reduced-denominator.md), the [signed review](reviews/signed.md), [first moment](reviews/signed-audit.md) and [remainder](reviews/signed-remainder.md) treat projection, the repaired zero mode and truncation. Dropping coprimality with only a union bound can lose the saving. The two retained signed averages lack the required decay. |
| [Dispersion](notes/dispersion.md) | [Absolute Fourier bins](reviews/fourier-bin.md) can cost at least $q^{.36n-o(n)}$ on the squared scale. That lower bound concerns the majorant alone. See the [dispersion review](reviews/dispersion.md), [logarithmic gcd](reviews/logarithmic-gcd.md), [centered progression](reviews/centered.md) and [residual correlation](reviews/residual.md) for the support and phase restrictions. |
| [Balanced factors](notes/balanced.md) · [corrected conditional divisors](notes/conditional.md) | [Balanced review](reviews/balanced.md), [two marks](reviews/two-marks.md), [conditional review](reviews/conditional.md) and [logarithmic window](reviews/logarithmic-window.md). A short class can retain one representative after exclusion. The old zero prediction fails. Compensation needs the correct coprimality mask and center. Adaptive partner-dependent tests exceed the scope of separated weights. |
| [Joint inverse moment](notes/joint.md) | The [joint audit](reviews/joint.md) checks (32)–(37) subject to the finite-field Weil bound for Kloosterman sums, with separate local calculations at powers. [Further estimates](reviews/joint-extensions.md) cover selected components. The $.730n$ example has zero smooth weight. Reversing the $.10n$ marks can fall below the required cutoff. |
| [Paired rough sums](notes/paired.md) | The [partial review](reviews/paired-partial.md) stopped before the uniform estimates and implication to (43). In the expansion $LL=\mu\mu-M\mu-\mu M+MM$, the last term needs its own estimate. The [proposed .55 test](reviews/paired-UNVERIFIED.md) is unfinished and **UNVERIFIED**. |
| [Capped triples](notes/triples.md) · [adaptive transition](notes/transition.md) | The full analytic argument for (45a)–(48a) is a proposal. Compare the precise formal premises above. The adaptive normal-limit diagnostic (44) is unaudited and is unnecessary for the subsequent regrouping. |

## Where the whole-sum calculation stops

The [regrouping draft](notes/regrouping.md) is **UNVERIFIED**. It changes how the entire sum is organized. It averages a strict four-factor weight over $t=\lceil vn\rceil$ with a smooth density supported on $[.54,.59]$. The proposed cancellation for squarefree inputs with an even number of primes fails in general with repeated factors. Even in the squarefree case, retaining only triples misses other signed terms.

For $z=\lceil n^{4/5}\rceil$, the draft keeps squarefree monics with an odd number of prime factors, at least three, of degrees in $[z,.59n)$. Its $\mathcal A_n$ sums products of the smoothed signed weights over pairs $X,X+1$ both in this set, normalized by $n^2q^{-n}$. Equation (3) proposes $\Delta_n=\mathcal A_n-S+O(n^{-1/5})$. That step uses earlier analytic arguments, beyond the single-polynomial identity. **The needed limit for this statistic is $\mathcal A_n\to S$.** Neither its boundedness nor its one-variable mean gives the coupled main term. No result in this update proves the full asymptotic.
