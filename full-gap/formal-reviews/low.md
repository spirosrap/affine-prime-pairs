> **Independent mathematical audit or extension · fixed snapshot.** Selected original passages. [Source and line ranges](../SOURCES.tsv) · [Checks and limitations](../CHECKS.md) · [Open problem](../README.md).

# Independent Lean audit of the full monic gap-one problem

**16 December 2026. The low-degree estimate is proved. The full asymptotic remains open in every audited tree.** All times below are UTC. I audited fixed copies and used separate output directories. Compilation read the copied sources and fresh project objects.

## What the latest snapshot establishes

The 17-module tree proves the following statements as written. In the finite bounds the only parameter is a natural number and the only hypothesis is positivity.

~~~lean
Twin.actualLow_eq (n : ℕ) : Twin.actualLow n = Twin.low n

Twin.actualLow_bound {n : ℕ} (hn : 0 < n) :
    |Twin.actualLow n - Twin.partialS n| ≤ 32 * ((n:ℝ)^2 / 2^n)

Twin.actualLow_limit : Tendsto Twin.actualLow atTop (𝓝 Twin.S)

Twin.finite_reduction {n : ℕ} (hn : 0 < n) :
    |Twin.normalized n - Twin.partialS n - (Twin.deleted n + Twin.smooth n)| ≤
      32 * ((n:ℝ)^2 / 2^n) + 4 * ((n:ℝ)^2 / 27^n)

Twin.full_iff_high :
    Twin.Full ↔ Tendsto (fun n => Twin.deleted n + Twin.smooth n) atTop (𝓝 0)
~~~

The finite comparator is the product through degree $n$. To replace it with $S$ one can add $4/(728\cdot729^n)$ to the right side by [Audit.product_tail](../lean/src/Coefficients.lean). The sign of the power correction is determined by $0\le\mathrm{corr}-\mathrm{normalized}$. The identity behind the estimate is
\[
 \mathrm{normalized}-\mathrm{partialS}-(\mathrm{deleted}+\mathrm{smooth})
 =(\mathrm{low}-\mathrm{partialS})-(\mathrm{corr}-\mathrm{normalized}).
\]
The terms still being subtracted can be large as far as this inequality is concerned.

**The positive-degree hypothesis matters.** [Check.zero_fails](../lean/extra/low/Agreement.lean) proves that at zero the four quantities actualLow, normalized, deleted and smooth all vanish, while partialS is 1. Each putative bound at zero reads $1\le0$. The identity actualLow_eq still holds there. All limiting statements use the cofinite direction atTop on the naturals.

## What is being counted

* [Space.lean](../lean/src/Space.lean), lines 8–49 and 70–80. `Twin.primeThree` proves the required fact by ordinary decide. `K` is mathlib's splitting field of $X^{3^6}-X$ over ZMod 3, `R` is $K[X]$. `field_card`, `characteristic` and the synthesized field instance give 729 elements and characteristic three. No field or root hypotheses remain. `coeffs` is the equivalence with `Fin n → K`. `mem_M` is a biconditional with monicity and exact natural degree and `card_M` gives $729^n$. The zero polynomial cannot be monic. `pairs` filters that entire finset, `mem_pairs` uses both ordinary irreducibility predicates with $P+C(1)$, and `shift` preserves the degree and monicity for $n>0$. `N` counts the base once. `q n` is a real power, `average` divides by it and `normalized` is $n^2N(n)/729^n$. [Audit.N_one](../lean/src/ArithmeticAudit.lean) proves $N(1)=729$.
* [Constant.lean](../lean/src/Constant.lean), lines 8–16 and 75–117. `Full` is a transparent proposition defining convergence to `S`. `primes d` contains all monic irreducibles of exact degree $d$. `partialS m` uses degrees 1 through $m$, once each, and local factor $1-(729^d-1)^{-2}$. `local_density` proves the algebraic identity with $(1-2/q_d)/(1-1/q_d)^2$ for $d>0$. `partial_antitone` and `partial_lower` justify the infimum, `euler_limit` proves product convergence, and `S_pos` gives positivity, with $S\ge1-4/728$. No assumed Euler constant. The original `full_iff_ratio` and `full_iff_delta` are equivalences. [Audit.euler_all, euler_absolute and literal_iff](../lean/src/EulerAudit.lean) separately identify the unordered product over the subtype of monic irreducibles, sum the absolute local deviations, and translate Full to the literal ratio with a finite set count.
* The earlier `Gaps.main729` and `Gaps.thin` in inputs concern quadratic compositions, of size $729^{k+1}$ at degree $2^k$. The inputs lack the full older import tree. They never enter the project import graph. The contextual reports, later research notes and numerical or external analytic assertions have no status as proved dependencies here.

## Arithmetic and CRT checks

[Divisors](../lean/src/Divisors.lean) and [Inversion](../lean/src/Inversion.lean) use the set of distinct normalized factors. On monics `mem_supp` characterizes this by monic irreducible divisibility. `rad` multiplies the set, `μ` gives the parity sign exactly when the product equals the input and zero otherwise. The independent `Audit.rad_iff_squarefree` proves agreement with Squarefree on monics. No off-domain interpretation of μ on nonmonic polynomials is needed. `b_faces`, `weighted_faces` and `mark_eq` implement the subset sums for degrees $0,\ldots,n$. `row_zero` and `inversion` require $n>0,F\in M_n$. The first centered moment is $-\Lambda(F)$ for any real center. Two signs cancel in `centered`. The worker uses equal centers on the two sides. The needed specialization is established without assuming symmetry of $B$.

`Λ` weights singleton support by the prime's degree. `singleton_power`, `lambda_prime`, `lambda_power` and `lambda_bounds` validate this convention on monics. `composite_power` states a containment with a monic base of degree at most $n/2$ and exponent $n/\deg P$ using natural division. Its conclusion omits explicit irreducibility and $e\ge2$. [Audit.proper_power](../lean/src/ArithmeticAudit.lean) supplies both for the same input conditions. [Powers](../lean/src/Powers.lean) intentionally overcounts, including $d=0$ and degrees that do not divide $n$. The image union and its translate by $-1$ contain all relevant exceptions. `exceptional_card` bounds them by $4\cdot27^n$. `point_bound` needs $n>0,F\in M_n$, `error_eq` holds for all $n$, and `power_error` gives $0\le\mathrm{corr}-\mathrm{normalized}\le4n^2/27^n$ for $n>0$. `power_limit` and `full_iff_corr` then transfer the target.

[CRT](../lean/src/CRT.lean) uses $D\mid F,E\mid F+1$. `coprime_shift` forces coprimality. `crt_seed` needs monic coprime $D,E$ and gives a representative $r$ of degree below $\deg(DE)$ with residues $0,-1$. `crt_class` assumes coprimality and those divisibilities of $r$. `crt_sum` also takes $D\in M_j,E\in M_k,j+k\le n$, the degree condition and an arbitrary real weight, giving $F=DEW+r$ with $W\in M_{n-j-k}$. `fiber_card` requires just the two memberships and $j+k\le n$. Coprime fibers have size $729^{n-(j+k)}$, exactly one at equality. Noncoprime fibers are empty. `low_exact` has only $j+k\le n$ as hypothesis. The high region has only uniqueness from `fiber_unique`, given the two memberships, $n<j+k$ and two elements in the fiber.

**Boundary check.** `Audit.high_fiber` proves that above the boundary the reduced representative must itself be a monic of the required degree. `Audit.high_examples` proves at $n=j=k=1$ that $D=X,E=X-1$ are coprime but the fiber is empty (representative $-X$), while $D=X,E=X+1$ gives the singleton $\{X\}$. `Audit.linear_block` and `Audit.high_neq_reference` give $B_{11}=1>\mathrm{refCoeff}(1,1)$ at $n=1$. Extending low_exact across the diagonal is false.


## Determinant and split

* [Blocks.lean](../lean/src/Blocks.lean), lines 9–49, 71–79 and 81–135. `block_fibers` works for all $n,j,k$ and real weights. `refCoeff j k` sums $\mu(D)\mu(E)$ over coprime monic pairs of degrees $j,k$, divided by $729^{j+k}$. `B` is the unsieved average and `Bz` uses `sift z F`, the product of roughness indicators of $F$ and $F+1$.
* `det_spec` fixes $A\in M_{n-j}$, $B'\in M_{n-k}$ and $B'E-AD=1$. The correspondence is $F=AD$ and $F+1=B'E$. Reversing the determinant would change the shift. `det_coprime` gives $(A,B'),(D,E),(A,E),(D,B')$ coprime. It makes no assertion of coprimality within a single factorization. In `fiber_det` the hypotheses are $0<n$, $j\le n$, $D\in M_j$, $E\in M_k$ and arbitrary $g:R\to\mathbb R$. The two sums are related by a genuine bijection, with uniqueness from cancellation by the nonzero monics. `determinant_identity` requires only $0<n,j\le n$ and takes arbitrary $k,z$. For $k>n$ the shifted polynomial has degree $n$ so both sides vanish, as verified separately by `Audit.oversized_det` and `Audit.oversized_block`. Truncated natural subtraction in $n-k$ causes no spurious solution. The informal degree assertions should be read with $j,k\le n$.
* The summand after reindexing is $R_z(A)R_z(B')(\mu(D)R_z(D))(\mu(E)R_z(E))$, normalized by $729^n$. `rough_mul` needs no squarefreeness or coprimality. `Rough` requires prime divisor degrees at least $z$, allowing equality. The determinant identity is an algebraic reindexing. It does not estimate cancellation.
* [Window.lean](../lean/src/Window.lean) uses $h(u)=e^{-1/u}$ for $u>0$ and zero otherwise, $p(u)=h(u)/(h(u)+h(1-u))$, and window $p(1000(t-.599))p(1000(.864-t))$. These are exact real decimals. The denominator is positive since at least one argument is positive. `middle` is the closed plateau $[.600,.863]$, `J n` selects the open interval $(.599,.864)$ inside $0,\ldots,n$. `w_out` needs the ambient range, `w_middle` needs membership in the plateau, and `w_scale` needs $n>0$. The weight is $w_n(j)=(j-.73n)\mathrm{window}(j/n)=n f(j/n)$. No differentiability bounds are proved here.
* `J_pair` needs $n>0$ and both memberships. It yields $0<j,k<n$, $j+k>n$, $.136n<n-j<.401n$, and $j+k-n>.198n$. Exchange the two arguments for the bound on $n-k$. `Audit.window_eventually` supplies a plateau index with nonzero weight for every sufficiently large $n$ (the proof uses $n\ge20$). `Audit.prime_H_zero` proves that for prime inputs in $M_n$, $n>0$, the smoothed moment vanishes. The smooth term can still have contributions from composite pairs.
* `Twin.split_exact` needs only $n>0$. Write $c_j=j-.73n$. The low contribution has weights $c_jc_k$ on $j+k\le n$. The high residual `deleted` uses $(c_jc_k-w_jw_k)B_{jk}$ on the strict complement. `smooth` is the entire weighted expectation $\mathbb E_n H(F)H(F+1)$, each $H$ already containing a factor $n$. The product of weights vanishes on the low triangle. The residual vanishes when both indices lie on the plateau. No block symmetry is required. [Check.raw_high](../lean/extra/low/Agreement.lean) proves the exact identity for all $n$
\[
  \mathrm{deleted}(n)+\mathrm{smooth}(n)=
    \sum_{\substack{0\le j,k\le n\\ j+k>n}}(j-.73n)(k-.73n) B(n,j,k).
\]

## Two independent estimates for the same low triangle

### Worker proof in revision 2

1. [Mass](../lean/src/Mass.lean) derives the average of `b j` for $j\le n$ using `low_exact` at $(j,0)$. `mass_sum` uses $n>0$ and `row_zero`. Differences give masses $1,-1,0,\ldots$. `allPrimes n` is exactly the monic primes through degree $n$. `face_slice`, `face_sum` and `free_sum` use squarefree subset enumeration. The test functions in the latter two must vanish at degrees greater than $n$. Those conditions are supplied by the triangle indicator.
2. [Reference](../lean/src/Reference.lean) evaluates the finite subset sum `evalRef n U T a c`. $U$ lists available primes. $T$ bars simultaneous inclusion. The shifted triangular test includes equality. `eval_low` identifies $U=T=\mathrm{allPrimes}(n)$, $a=c=0$ with low. With $T$ empty, `eval_empty` is a mixed difference and `eval_empty_exact` equals 1 only under $a+c+2\le n$. In `insert_rules`, $P$ is absent from both $U,T$. At $d=\deg P$, $r=729^{-d}$, unrestricted insertion adds the two negative single shifts and the positive $r^2$ double shift. Barring common membership removes that double shift.
3. [Reserve](../lean/src/Reserve.lean) proves `base_all` using disjoint degree layers, bounds $\sum_{P\in T}(2^{\deg P}/729^{\deg P})^2\le1/4$ for $T\subseteq\mathrm{allPrimes}(n)$, and handles the edge in `base_error`. Off the exact interior, $n\le a+c+1$ and each of the four tests has modulus at most $n^2$. This step covers $n=1$.
4. [LowLimit](../lean/src/LowLimit.lean) uses `depleted` with $n>0$, $T\subseteq\mathrm{allPrimes}(n)$, $P\notin T,U$, $\mathrm{allPrimes}(n)=\{P\}\cup U$, and `controlled n T`. The auxiliary comparator is $\mathrm{base}(T)/(1-r)^2$. Induction decreases $n+1-(a+c)$ using $d>0$ whenever $a+c\le n$. For $a+c>n$ only the explicit comparator remains. `controlled_all` discharges the auxiliary premise by finite-set induction over $T$. At $(0,0)$ the scale $16n^2$ is multiplied by at most two. This proves `Twin.low_bound`. `Twin.low_limit` then uses `euler_limit`. The import of Deletion supplies `ctr_le`, a deterministic bound.
5. [ActualLow](../lean/src/ActualLow.lean) puts the original shifted blocks back through `actualLow_eq`. The proof of `actualLow_bound` uses this equality and `low_bound`. The proof of `finite_reduction` uses `split_exact`, `low_bound` and `power_error` directly. It does not rely on `actualLow_bound` as a named lemma. Both claims are free of analytic premises. In particular the proof term of the finite estimate does not use `euler_limit`, since its comparator is finite.

### Independent proof and a stronger error for large n

I developed this route from the 20:33 and determinant snapshots before importing revision 2. The comparison copy renames two **module files** to AuditReference and AuditLowLimit and updates their imports to prevent shadowing worker modules. The declaration names and proofs are unchanged. The shared foundation is the original field, divisor and CRT development plus the specified window and its elementary bound.

For a finite set $s$ of monic primes, let $a_s(j)$ be the mass of $\mu(D)$ for $D\in M_j$ whose support contains $s$, divided by $729^j$. Let $z_s(n)=\sum_{j\le n}(n-j)a_s(j)$. [Marked](../lean/src/Marked.lean) proves $z_\varnothing(n)=1$ for $n>0$ and, for $P\notin s$ of degree $d$,
\[
 z_{s\cup\{P\}}(d+m)=729^{-d}\big(z_{s\cup\{P\}}(m)-z_s(m)\big).
\]
[Model](../lean/src/Model.lean) expands the common-prime exclusion by inclusion-exclusion. This expresses the rectangular reference sum as a sum of signed squares. [Decay](../lean/extra/low/Decay.lean) bounds the deviation of $z_s(n)$ from $L_s=\prod_{P\in s}\frac{-1}{729^{\deg P}-1}$ by $6^{-n}W_s$, with $W_s=\prod_{P\in s}54^{-\deg P}$. [AuditReference](../lean/extra/low/AuditReference.lean) shows $\sum_s W_s^2\le3/2$ over subsets of primes through degree $n$ and identifies $\sum_s(-1)^{|s|}L_s^2$ with partialS. [Coefficients](../lean/src/Coefficients.lean) uses differences to obtain $|\mathrm{refCoeff}(j,k)|\le294\cdot6^{-j-k}$.

[AuditLowLimit](../lean/extra/low/AuditLowLimit.lean) changes the center by the exact identity $y_s(n)=z_s(n)-.27n(z_s(n+1)-z_s(n))$. This gives the same product of two centered weights after squaring. The full square has error at most $12n^2/6^n$, and the missing reference triangle costs at most $1176n^4/6^n$. This proves `Audit.low_limit` for precisely `Twin.low`. [Check.direct_limit](../lean/extra/low/Agreement.lean) lifts it to actualLow using the shared CRT result. [Check.independent_error and Check.independent_finite](../lean/extra/low/Agreement.lean) prove the same two finite assertions with the worker's $32n^2/2^n$ replaced by
\[
 E_n=\frac{12n^2+1176n^4}{6^n}.
\]
`Check.stricter` proves $E_n<32n^2/2^n$ for all $n\ge7$. Use the smaller of the two bounds at any positive $n$. `Check.to_infinite_product` proves the full error after replacing partialS by $S$, including the two additional terms $4n^2/27^n+4/(728\cdot729^n)$. `Check.centers_agree` proves that the worker's high sum and [Audit.remainder](../lean/src/High.lean), centered at $n$, differ by a sequence tending to zero. Vanishing of either sequence remains open.

## Precisely what remains unproved

The shortest open condition is the limit of the combined strict high triangle above. No separate decay of deleted and smooth follows from that equivalence. The following sufficient route uses additional hypotheses.

| Proposition | Exact outstanding obligation |
|---|---|
| `Twin.HighDeletion` | A single real $0\le r<1$ works for all sufficiently large $n$, all $j,k\le n$ with $j+k>n$ and at least one index outside the closed plateau. The unsieved $|B(n,j,k)|$ must be at most $r^n$. |
| `Twin.SmallFactorTail` | One $C>0$ works for every fixed $0<\delta<1/400$, eventually in $n$ depending on $\delta$. The average of the absolute discarded term is at most $C\delta$. |
| `Twin.RoughCancellation` | For each $\epsilon>0$ there exists $0<\eta\le1/400$ such that for every fixed $0<\delta<\eta$, eventually $|\mathrm{signedSum}(\delta,n)|<\epsilon$. The cutoff is $\lceil\delta n\rceil$. |
| `Twin.SubsequenceCancellation` | For every $\epsilon,\eta>0$ there is some fixed $0<\delta<\eta$ giving that eventual bound. This is a selection of cutoffs, with the full eventual degree sequence for each chosen cutoff. |

[Deletion](../lean/src/Deletion.lean) proves `deleted_bound` for $n\ge1$ and a nonnegative block bound $t$ on the specified region, giving $4n^4t$. `deletion_limit` requires HighDeletion. [Rough](../lean/src/Rough.lean) proves `signed_identity`, `tail_identity` and `abs_tail_bound` for arbitrary real $\delta$ and $n>0$. `signedSum` uses exactly $n^2$ times the two $f$-weights on $J_n^2$ and the determinant average, including the $729^{-n}$ factor once. `Check.sieved_agreement` proves definitional equality to the independent determinant average. `Check.criterion_agreement` proves equivalence of the two epsilon formulations. The worker's quantitative small-factor bound is stronger than the qualitative tail hypothesis used in [Audit.full_iff_sieved_det](../lean/extra/low/Bridge.lean).

[Reduction729](../lean/src/Reduction729.lean) supplies `full_iff_high` unconditionally, `full_iff_smooth` under HighDeletion, `full_iff_rough` under HighDeletion and SmallFactorTail, and `conditional_full` or `conditional_subsequence` with the relevant third premise. None of those propositions is declared as an axiom. None is supplied as a theorem. The later transfer, progression, sieve and inverse-frequency arguments in the inputs are outside this verification. A proof of the combined limit, or proofs of the sufficient premises in the stated quantifier order, are still needed.
