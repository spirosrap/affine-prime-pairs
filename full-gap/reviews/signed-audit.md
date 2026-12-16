> **Informal audit or independent derivation · no formal certification.** [Scope and assumptions](../README.md) · [Original hashes and edits](../SOURCES.tsv) · [Reproduction](../CHECKS.md). Line numbers and digest references refer to the original records.

# Signed denominators, original gcds and the loss at the full denominator

The [signed continuation](../notes/signed-denominators.md) through §5 has SHA-256 `4f2fa3455d49a68f004437e4043e9443b20e3f2e58a74c945f04b01c9e9d1991`. In this note $r\le s$ are lengths after grouping, $u=n-s$, $m=r-u$, $g$ is a denominator degree, and $q=729$.

**Verdict.** I obtain the two signed truncations under their stated coefficient assumptions. The direct logarithmic truncation can also be applied to the original unsieved blocks. The full dual denominator and the original primitive modes remain open in their respective decompositions. There is a quantitative obstacle to an argument taking absolute values inside the dual frequency bins, even for the actual signs.

## 1. Audit of the signed cofactor estimate

The first two sections agree with the [fixed reduced-denominator note](reduced-denominator.md), including the sign of the prime constant. For $Q$ with exactly two prime factors of degrees at most $u$ and $r>u$, the inclusion-exclusion tail consists only of $Q$, and the constant is $-q^{-r}$. The monic phase must be retained. In particular the $\mathbf e(AT^s/G)$ factors may differ for equal first $s$ digits.

For the third section it is essential that $\alpha_Q=\mu(Q)\theta(Q_{<})$ with $|\theta|\le1$ depending only on the product of primes below $z$. In a fixed sieve degree group, $Q=DC$ with $D=Q_{<}$ and $\ell_D=\mu(D)$ on its allowed subsets, so the degree and band cutoffs do have this form. The other side may be arbitrary bounded and separated. The coprimality of $P,Q$ is part of the extended kernel, not an extra restriction on each Fourier projection.

Writing $Q=GH$ and summing reduced numerators gives a Ramanujan sum of $BP-\varepsilon$ when $(B,G)=1$. Restrictions on $H$ are exactly squarefreeness and coprimality to $GB$, with $\theta$ still present. In the subtracted term the factor $\phi(Q)\mu(G)/(|Q|\phi(G))$ reduces to $\mu(G)\phi(H)/(|G||H|)$. These facts give the two identities (4)–(5) with normalized expectations, including $G=1$.

For $1<R\le q^{1/4}$ put $M_z=\prod_{\deg p<z}(1-(R/q)^{\deg p})^{-1}$ and $\kappa(X)=\prod_{p\mid X}(1-(R/q)^{\deg p})^{-1}$. The small part of $H$ has absolute coefficient norm $\le M_z$ even with the nonmultiplicative selector, because the selector is independent of the large part once $G,H_{<}$ are fixed. For the large part, use the formal product giving $1-X$ before taking norms. Inverting the missing local factors costs at most $M_z\kappa(G)\kappa(B)$. The extra $\phi(H)/|H|$ changes each present large-prime factor by a ratio with deviation in norm at most $|p|^{-1}(R/q)^{\deg p}/(1-(R/q)^{\deg p})$. Their sum over primes converges uniformly. This proves the inner estimate with $R^{-(r-g)} M_z^2$, including the case $r=g$ where it need not be small.

For the outer mean, uniformity modulo $G$ uses $s\ge g$ and $(B,G)=1$. The mean absolute Ramanujan factor is $\prod_{p\mid G}2(1-1/|p|)$. The divisor expansion of $\kappa$ has nonnegative coefficients and $\sum_p(\kappa(p)-1)/|p|$ is bounded. Since $\mathbb E_{G\in\mathcal M_g}\tau(G)=g+1$ and $\tau(JG')\le\tau(J)\tau(G')$, inserting $2^{\omega(G)}\le\tau(G)$ costs $O_q(g+1)$ including the $\kappa$ factor. This verifies
\[
 |\mathcal T_g^*|\ll_q(g+1)M_z^2 R^{-(r-g)}. \tag{S}
\]
No $q^{o(n)}$ divisor loss is allowed if $r-g$ is logarithmic. None is needed here.

## 2. Review of the varying cutoffs

These applications require checking uniformity separately from the fixed-$\delta$ limit in the transfer. The short-weight support bound uses $n\delta\ge1$ and $\delta\le10^{-9}$. The band survival, tail, tilted measure and degree-count estimates in the [transfer audit](transfer.md) otherwise have uniform constants. The base absolute smoothing loss is uniform. No fixed-$\delta$ bound on $2^{1/\delta}$, or a little-oh known only pointwise in $\delta$, can be imported. The calculations below do not need one.

* With $\delta=n^{-1/5}$, these hypotheses eventually hold, in particular $n\ge10^{45}$ for the displayed numerical restriction. The replacement tail after normalization is at most $O(n^{4/5}K^{-K})$. There are $O(n^{11/10})$ strip pairs, so $n^2 z^{-4}$ per pair gives $O(n^{-1/10})$. The zero mode costs a negligible factorial tail plus exponentially small $z$-tails. For $R=e^{1/z}$ the sum of $(R^d-1)/d$ for $d<z$ is bounded, and prime powers past first order cost $O_q(1)$. Hence $M_z\ll_q z$. At $r-g\ge30z\log n$, (S) costs $O_q(n^{-27})$ per degree group and denominator, at most $O_q(n^{-20})$ after $O(n^7)$ exterior costs. The asymptotic threshold is extremely large.
* With $z=\max(2,\lceil\log_q\log n\rceil)$, the total primorial degree below $z$ is $\le(q^z-q)/(q-1)$ for $z\ge2$, hence $O_q(\log n)$. Exact sieve expansion eventually fits $\sigma n$. No diagonal deletion follows from $n^2z^{-4}$ here. The coprime zero mode needs the joint signed Euler series. Correcting the two zeta inverses costs $O_q(M_z^2)$ in absolute coefficient norm, since $R^2<q$ for $R=q^{1/4}$. In particular replacing coprimality by a bare $O(q^{-z})$ error would fail on this scale. We have $\log M_z=O_q((\log n)^{1/4})$, so $M_z=n^{o(1)}$. The threshold $80\log_q n$ gives $n^{-20}$ before the $n^{1+o(1)}$ from (S) and $O(n^7)$ exterior costs. This verifies the $n^{-12+o(1)}$ bound, with the full denominator retained.

At fixed $\delta$, $z$ is proportional to $n$ and neither numerical truncation follows as stated from (S). A separate result in that order of limits is [the rough-part projection](projection.md).

## 3. Review of the simultaneous gcd partition

For $W\ne0$ and coprime squarefree $Q,P$, the unique decomposition $Q=GJ,P=HL,W=JLw$ uses $J=(W,Q),L=(W,P)$. Then $\ell=\deg J$, $v=\deg L$, $\ell+v<m$ and $(w,GH)=1$. There is **no** $(w,JL)=1$ restriction. The top digit is unchanged because $JL$ is monic. Cancel $J$ in the modulus, then $L$ against the inverse, to obtain $\mathbf e(\varepsilon w\bar H/G)$. There is no multiplicity or factor $q^{-\ell-v}$ left beyond the normalized averages. Thus (7)–(8) are exact.

With the structural restriction on both side weights, the small-part bivariate norm is $\le M_z^2$. The large-prime product has local factor $1-(X/q)^d-(Y/q)^d$ away from $GH$. Correcting the two inverse zetas gives a bounded product of interaction terms, with missing-factor cost at most $M_z^2\kappa(GH)^2$. Coefficient extraction gives $R^{-\ell-v}M_z^4\kappa(GH)^2$ up to a $q$-constant.

For (9) expand the unit restriction starting with nonzero $w$. Each pair of extracted divisors of combined degree less than $p_0$ leaves a nonzero complete projection at reduced lengths $g',t'$ and $p'=g'+t'-n>0$. Its absolute value is bounded by $1+q^{p'}$ times the hit indicator in the sense of **$1+q^{p'}\mathbf1_{\rm hit}$**. The $1$ term remains even on a miss. After averaging lengths with the original normalized monics, the hitting contribution has factor $q^{p'-g'-t'}=q^{-n}$. The hit selects a unique multiplier $B$ of degree $n-t'<g'$, and $F=BH'-\varepsilon$ gives divisors $G'\mid F,H'\mid F+\varepsilon$. The multiplicity at $F$ is at most $\tau(F)\tau(F+\varepsilon)$. The positive correction factors are bounded by those of $F,F+\varepsilon$ and those of the removed factors. The latter have bounded mean square in $\kappa$, and Cauchy and translation reduce the former to $\mathbb E_F\tau(F)^2\kappa(F)^4$. Indeed $\tau(F)^2\le d_4(F)$ by the local inequality, $\mathbb E d_4(F)=\binom{n+3}{3}$, and expanding $\kappa^4$ costs a convergent product even with $\tau(J)^2$ on squarefree divisors. This proves $O_q((n+1)^3)$ per removed degree pair and $O_q((n+1)^5)$ in (9). Use this on the squarefree support of (8).

At $R=q^{1/4}$ in choice B the total cost for $\ell+v\ge100\log_q n$ is $n^{-25}n^{o(1)}O(n^5)O(n^8)=O(n^{-12+o(1)})$. The case $\ell+v=m$ is empty because $W$ would be zero. The primitive case $\ell=v=0$ has no gain. The original $W$ decomposition and the dual projection are separate identities. A bound on each whole discarded sum is insufficient to bound their intersection.

**Simpler specialization.** If the goal is just a logarithmic reduction for the original blocks, one can apply both arguments with no rough deletion, separately. Use the base unsieved $B_{jk}$ in the smooth identity, $Q=C,P=Z$, $r=\min(j,k),s=\max(j,k)$, and both coefficients equal to $\mu$. These are of the required form with $\theta=\chi=1$, for instance with auxiliary $z=2$ solely in the generating-function bound. Here the complement is unrestricted and there are no $d,e$ sums. The actual zero mode is the coefficient of the unrestricted coprime Euler product and is $O_q(q^{-(j+k)/4})$. Thus (S) with $R=q^{1/4}$ and $M_2=O_q(1)$ gives total $O_q(n^{-14})$ at $80\log_q n$ by the same crude counting. Independently the simultaneous partition gives $O_q(n^{-14})$ at $100\log_q n$ using $O(n^6)$ exterior and length costs. These are errors of truncation only. This specialization does not justify removing an unsieved diagonal strip and does not import any rigidity of the rough inputs.

## 4. A quantitative obstruction to taking absolute values within bins

Here is a further independent calculation. Take $d=e=0$, $r=.68n,s=.72n$ for $25\mid n$. Thus $u=.28n$, $m=.40n$, $r>2u$. On primes $Q$ of degree $r$, the actual short-side coefficient is $-1$, including at these rough cutoffs. At $g=r$ let
\[
 v_Q(A)=q^{-u}\sum_{B\in\mathcal M_u}\mathbf e(-\varepsilon A\bar B/Q),\qquad
 c_Q(A/Q)=v_Q(A)+q^{-r}\quad(A\ne0).
\]
The exact reduced energy per prime is $q^{r-u}-1-q^{-r}-q^{-2r}$ by Parseval. Hence the sum $S_2$ of $|c|^2$ over degree-$r$ primes and $A\ne0$ is $q^{2r-u+o(n)}$. This already precludes strengthening the per-modulus energy input exponentially here.

For the fourth moment sum $S_4$ one has
\[
 S_4\le q^{2r-2u+o(n)}+O_q(q^r).
\]
Indeed extend $v$ to all $A$, then orthogonality gives $q^{r-4u}$ times the number of quadruples and primes with $1/B_1+1/B_2=1/B_3+1/B_4$ modulo $Q$. For equality in the rational function field, fix $B_1,B_2$ and write the common value as $a/b$ with $a\ne0$ since the polynomials are monic in odd characteristic. Then $(aB_3-b)(aB_4-b)=b^2$. The number of choices is at most $(q-1)\tau(b^2)=q^{o(n)}$ since $\deg b\le2u$. The divisor count here allows powers, by splitting into small and large primes and using stars and bars. Thus at most $q^{2u+o(n)}$ quadruples allow all primes. Otherwise each quadruple permits $O(1)$ such prime divisors of a nonzero numerator of degree at most $3u$. The correction $q^{-r}$ in $c$ does not change the bound by $|x+y|^4\le8(|x|^4+|y|^4)$.

Hölder gives $\sum |c|\ge S_2^{3/2}/S_4^{1/2}\ge q^{2r-u/2-o(n)}$ since $r\ge2u$. Write $\xi$ for a bin of the first $s$ digits. The quantity obtained by **discarding phases within bins** in the dual Cauchy proof therefore satisfies
\[
 \sum_\xi\left(q^{-r}\sum_{\substack{Q\ {\rm prime},A\ne0\\ A/Q\mapsto\xi}}
 |c_Q(A/Q)|\right)^2
 \ge q^{-2r-s}\left(\sum |c|\right)^2
 \ge q^{2r-n-o(n)}.
\]
There are at most $q^s$ bins. This lower bound on the **absolute majorant** is $q^{.36n-o(n)}$ on the squared scale, matching the exponential order of the upper bound from the reduced-degree multiplicity proof. Including more short-side terms in the same absolute majorant cannot reduce it. Even the actual long-side coefficient has mean square at least the degree-$s$ prime density, of order $1/s$. No polynomial normalization repairs this particular absolute-value strategy. The same calculation works on an open patch with $r>2u$, so this is not a lone exceptional pair. It gives **no lower bound** on the signed sum. Cancellation among representatives in each bin, against the longer coefficient, or elsewhere in the full signed average could change the answer.

## 5. Finite checks

The supplied [projection checks](../checks/research/check_projections.py) reproduced their saved output. The phase-omission test changed all ten outputs, though the script asserts only that some change. The independent [primitive checks](../checks/early/primitive_checks.py) compare exact third-root coordinates, gcd extraction and Möbius-expanded kernels over $\mathbb F_3$ at $(r,s,n)=(3,4,5),(4,4,5)$ for both signs. In the latter case 5,592 modes per sign had $w$ sharing a factor with $JL$. See results. These are algebra tests, not evidence for the needed cancellation.
