> **Research draft · UNVERIFIED.** [Scope and assumptions](../README.md) · [Original hashes and edits](../SOURCES.tsv) · [Reproduction](../CHECKS.md). Line numbers and digest references refer to the original records.

# The transition for arbitrary adaptive short-divisor tests

16 December 2026. Proposed proof for independent audit. This is a result about an adversarial test of a conditional mean. It does not bound the signed remainder for twins. No new geometric hypotheses are used.

## Provenance and scope

The earlier [conditional-divisor proof](conditional.md) is CD. The one-representative correction in CD (26) is essential. For an exclusion of degree above the monic length $v$ and reduced degree $j\le v$ its norm is at most $q^{-v+j/2}\le q^{j-v}$, even if the sole short representative exists. CD (30) keeps the difference of finite centers. The two implementations match on 28 partner rows with 10 nonzero differences.

The [audit addendum](../reviews/logarithmic-window.md) takes $q=729$, $.599n<r,s<.884n$, $u=n-s$, $a=n-r$, $0\le k\le u$, $S=s-k,\ v=u-k,\ h_*=r-n/2-k=(S+v)/2-a$. It gives the unmasked adaptive upper bound
\[
 \|Z_k\|_2\ll_q (s+1)^{3/2}q^{-\min(v,s-u)/2}+q^{-h_*},\qquad a\le S .
\]
I checked the replacement of the exclusion count by $\tau(A/G)$ at fixed reduced denominator $G$. The remaining divisor-square mean at degree $a-j$ is at most $(a-j+1)^3$. The exponent $j-v-\min(j,S-j)/2$ increases with slope at least $1/2$ and the high part above $S/2$ sums geometrically. The plateau below $S/2$ costs at most $S+1$ terms. This proves the displayed version by CD's proof.

With $S-a\ge c n$, fixed $c>0$, the auditor's obstruction applies at $0\le v\le(\delta_*-\epsilon)\log_q n$ for fixed $0<\epsilon<\delta_*=1-b+b\log b$, $b=1/\log 2$. I checked its two exponents. The high distinct-prime tail at $b\log n$ costs $n^{b-1-b\log b+o(1)}$ by factorial moments. On the other side, marking a degree-$a$ divisor gives two sources of small primes and a negative moment at $b/2$ gives the same exponent by $b\log 2=1$. The affine class after fixing the divisor still has length $S-a$. Union over $q^v$ choices of the free monic gives its $1-2/(q-1)-n^{-\epsilon+o(1)}$ lower bound. This is compatible with the comparison for prescribed tests in CD (31) with $1000\log_q n$ slack, and with the supremum bound for fixed linear slack in the audit review §5. None transfers to a sharp upper bound on a paired Möbius correlation. The variation below uses the **mass** of actual divisor hits, even where their support is large.

## New claim

Use the same box, parameters and integer conventions. Let $P\in\mathcal M_s$ and $B\in\mathcal M_u$ be independent uniform monics in $\mathbb F_q[T]$, $\varepsilon=\pm1$, $D\in\mathcal M_k$, $p_j(P)=q^{-j}\#\{A\in\mathcal M_j:(P,A)=1\}$. Put
\[
 N_D(P)=\mathbb E_B\sum_{\substack{H\mid BP-\varepsilon\\\deg H=r}}\mathbf1_{D\mid H},
\quad Z_k(P)=\sum_{D\in\mathcal M_k}\left|N_D(P)-q^{-k}\mathbf1_{(D,P)=1}p_a(P)\right|.
\]
This is the pointwise supremum over coefficients of modulus at most one chosen after seeing $P$ and before sampling $B$. There is no coprime partner mask. Write $L=\log n$, $\alpha=2\log 2-1=0.38629436\ldots$, and $\Phi$ for the standard normal distribution function. For every fixed $c>0$ assume
\[
 S-2a\ge cn,\quad 0\le v\le 4\log_q n,\quad
 \beta_n=\frac{v\log q-\alpha L}{(\log 2)\sqrt{2L}}.
\]
Then the proposed transition is
\[
 \boxed{\quad\big\|Z_k(P)-2(1-\Phi(\beta_n))\,p_k(P)p_a(P)\big\|_{2,P}=o_{q,c}(1).\quad} \tag{44}
\]
Both signs and all such integer sequences are covered, without an effective rate on the normal approximation. The same limit holds replacing $p_a$ in the definition by $p_{r-k}$ at cost $2\tau(P)q^{-\min(a,r-k)}$ pointwise by inclusion-exclusion, since here $r-k$ is linear. Equality is not used. In particular for fixed $h_*\ge c n$ in the sense of a fixed lower slope $c>0$, one can use (44) with a smaller margin at all $v\le4\log_q n$ since $S-2a=2h_*-v$. For larger $v$ the auditor's bound above applies and the normal upper tail also vanishes. This covers the whole range at fixed positive linear $h_*/n$. At $r=s=.8n$ through multiples of five and $v=\lfloor .2\log_q n\rfloor$, for example, the norm of the difference from $2p_k p_a$ tends to zero. The mean of $p_k p_a$ is at least $1-2/(q-1)$ by counting each possible common prime separately. The new threshold is strictly above $\delta_*=.08607133\ldots$.

## 1. Conditional experiment and the reason for the scale

Fix $D$, and a unit class $p_0$ modulo $D$. Use representatives below degree $k$ and $p_0 b_0=\varepsilon\bmod D$. Now $P=p_0+DU$ with $U\in\mathcal M_S$. The forced class of $B$ has probability $q^{-k}$. Write $F\in\mathcal M_v$, $B_F=b_0+DF$ and
\[
 Y_F=B_F U+R_F,\quad R_F=(B_F p_0-\varepsilon)/D,\qquad
 T=\mathbb E_F\tau_a(Y_F),\quad C=p_a(P),
\]
where $\tau_a$ counts monic degree-$a$ divisors. We have $(B_F,R_F)=1$, $q^k N_D=T$ by complementary divisors, even when $A$ and $D$ overlap. Nonunit classes give zero discrepancy. Write $z_0=\lfloor n/L^2\rfloor$ and $\omega(Y)$ for the number of distinct prime divisors of degree $\le z_0$ in this note only.

A uniform monic normally has about $L$ such primes. Under weight $\tau_a$ there are two contributions, from the divisor and the quotient, giving about $2L$. A sample of $q^v$ affine outputs may miss most of this weighted mass. The threshold at $2L$ for the unweighted upper tail has exponent $2\log 2-1$. The following estimates justify this calculation in the dependent affine experiment.

For clarity first assume $\beta_n\to\beta\in\mathbb R$. Define
\[
 d_*=(L+v\log q)/\log 2,\qquad d_\pm=\lfloor d_*\pm L^{1/3}\rfloor,\qquad
 T_\pm=\mathbb E_F\tau_a(Y_F)\mathbf1_{\omega(Y_F)\le d_\pm},\quad p=\Phi(\beta).
\]
We will prove uniformly in $D,p_0$ along this sequence
\[
 \Pr_U(T\ne T_+)=o(1),\quad
 \mathbb E_U(T_+-T_-)=o(1),\quad
 \|T_- -pC\|_{2,U}=o(1). \tag{45}
\]
There is no assumption of independence between the $Y_F$.

## 2. Two elementary tail estimates

For each fixed $F$, $m=\lfloor d_+/2\rfloor$, the expectation of $\binom{\omega(Y_F)}m$ is $\le (L+O_q(1))^m/m!$. Indeed the product of $m$ such primes fits the free length $S$, and primes dividing $B_F$ are impossible. Here and below $\sum_{\deg\pi\le t}|\pi|^{-1}=\log t+O_q(1)$ by the finite-field prime count. Since $\binom{d_+}m\gg2^{d_+}/\sqrt{d_+}$, the probability of any $F$ above this threshold is
\[
 O_q(q^v \sqrt{L}\, e^L 2^{-d_+})=o(1).
\]
This proves the first assertion in (45).

For the diagonal part of $\mathbb E T_-^2$ we need
\[
 \mathbb E_U\,\tau_a(Y_F)^2 2^{-\omega(Y_F)}
 \ll_{q,c} n^{-1}(\log n)^{O_{q,c}(1)}. \tag{46}
\]
Here is the negative-moment detail. For a monic random affine polynomial with free monic length $d\le n$, on a list excluding the slope primes and any further primes of a polynomial of degree $O(n)$, the expected $2^{-\#\text{ list divisors}}$ is $\ll_q (1+d)^{-1/2} L^{O_q(1)}$ if the list includes all remaining primes through $z_0$. The fixed degree bound in $O(n)$ is allowed in the constant. Use the sublist through $\min(z_0,\lfloor d/M\rfloor)$ for $M=2\lceil 50L\rceil$. If $d<M$ the trivial bound works. Removing the excluded primes costs $O_q(\log L)$ in harmonic sum by splitting at $\lceil\log_q n\rceil$. The remaining harmonic sum is at least $\log(1+d)-O_q(\log L)$. The even truncation of $(1-1/2)^W$ at order $M$, with $W$ the count on the sublist, is an upper bound. Its mean is the corresponding truncation for independent events of probabilities $|\pi|^{-1}$ by CRT. The absolute tail in that latter calculation is at most $\sum_{h>M}(L+O(1))^h/h!<n^{-100}$. The product bound proves the assertion. It holds conditionally for lists fixed before sampling the free variable.

Expand the square of the divisor count with $A=GJ,\ A'=GJ'$, $\deg G=g$, $(J,J')=1$, $G$ the exact gcd. The hit forces $GJJ'\mid Y_F$, with probability zero on nonunits of $B_F$ and $q^{-2a+g}$ otherwise. The quotient then has affine free length $S-2a+g\ge cn$. Its primes outside $B_F GJJ'$ cost $\ll n^{-1/2}L^{O(1)}$ in the preceding negative moment. The remaining factor is $2^{-\omega(GJJ')}$. Drop the gcd and unit restrictions in this positive bound. The count $q^{2a-g}$ cancels the hit probability. For independent monics $G,J,J'$ use distinct primes of $G$, then those of $J$ outside $G$, then those of $J'$ outside $GJ$. Applying the same estimate in reverse order costs
$(1+g)^{-1/2}(1+a-g)^{-1} L^{O(1)}$.
The sum over $g=0,\ldots,a$ is $O(n^{-1/2} L)$ before the polylogarithm by splitting at $a/2$. This proves (46) including $A=A'$ and shared prime powers. Hence the whole diagonal $F=F'$ costs at most
\[
 q^{-v}2^{d_-}n^{-1}L^{O(1)}=o(1).
\]
The $q^{-v}$ is the probability of equal samples, with no second inverse-class cost.

## 3. Normal approximation used after marking divisors

Here are details of the probabilistic input to avoid relying on an unproved independence principle. For free length $\ge c' n$ with fixed $c'>0$, count distinct prime hits through $z_0$ in a monic affine variable, excluding all primes of the slope and a prescribed polynomial of degree $O(n)$. The centered count with centering $L$ and scaling $\sqrt L$ tends to a standard Gaussian uniformly in these data. Two lists for the same free variable, with the same exclusions, each giving one root per prime and with distinct roots at each included prime, give independent limiting Gaussians. Either assertion holds also conditional on any fixed congruence at the excluded primes of bounded total degree, as long as the free length after conditioning remains linear.

Indeed for any fixed order $j$ all mixed moments through order $j$ equal those for independent-across-prime Bernoulli vectors with disjoint events of masses $|\pi|^{-1}$ per coordinate, since $j z_0=o(n)$. The sums of means and variances are each $L+O_q(\log L)$ and the cross covariance is $O_q(1)$ since $\sum_\pi|\pi|^{-2}<\infty$. For any fixed linear combination the centered cumulants of order $j\ge3$ of the independent vectors are $O_{q,j}(L)$, since at a prime they are bounded by a constant times $|\pi|^{-1}$ by the moment-cumulant formula. After scaling these vanish. Thus all moments converge to the Gaussian moments and the Gaussian is moment determinate. Equivalently apply the method of moments to each linear combination. This proves the stated convergence by the continuity theorem. The arguments apply along every sequence of the data. In particular characteristic functions converge uniformly for fixed arguments. Products with bounded functions of already exposed data may use this conditional convergence.

We will also use the following concrete consequences.

* For uniform $A\in\mathcal M_a$ with conditions on its residues at a fixed finite set of primes, $(\omega(A)-L)/\sqrt L$ has the same limit when the conditions have positive probability. This follows by taking out the bounded number of primes and applying the preceding assertion. For two independent monics of lengths $a-g$, $g$ bounded, the two counts converge jointly to independent Gaussians even with joint restrictions at a fixed finite set. Condition on each allowed residue pair first.
* On $A\mid Y_F$ with $(A,B_F)=1$, the quotient is affine with free length $S-a$ and slope $B_F$. The count on $Y_F$ is the count on $A$ plus the count outside $A B_F$ on the quotient. The latter has the conditional normal limit just proved. Thus after uniform averaging over $A$ with only fixed finite local conditions, these two fluctuations add with limiting variance $2L$. In this use, data with failed unit conditions must actually be removed or separately estimated. If also conditioning on the residue of $U$ at fixed small primes outside $A$, the same conclusion holds, as only boundedly many primes are affected and the remaining free length is linear.
* For the joint case let $F'=F+GW$, $W\ne0$, $\deg G=g$ bounded, $A=GJ,\ A'=GJ'$ as in §2. Suppose the simultaneous hits are possible and impose their lift of $U$ modulo $GJJ'$. The remaining length is $S-2a+g$. Outside the primes of $A A' B_F B_{F'} W$, the two forms have distinct roots since
\[
 B_F Y_{F'}-B_{F'}Y_F=\varepsilon(F'-F).
\]
The conditional normal limit applies to those two counts. To include the omitted primes on the first side, count all the primes of $A$ once. For primes outside $A$ dividing $A'$, the second hit forces the first polynomial nonzero unless the prime divides $W$ (a prime of $G$ is already counted). The number possibly missed here is at most $\omega((J',W))$. Averaged over uniform $J'$ it is $\le\sum_{\pi\mid W}|\pi|^{-1}=O_q(\log L)$, independently of $F,G,W$. For primes outside $AA'$ dividing $B_F B_{F'} W$, the remaining lift of $U$ gives probability at most $|\pi|^{-1}$, since a nonunit slope of $Y_F$ at such a prime has no root. The same harmonic estimate applies. The second side is symmetric. These omitted counts divided by $\sqrt L$ vanish in probability under the **averaged counting weights**, dropping restrictions on $J,J'$ for the positive error bound. The count on $A$ differs from that on $J$ by at most $g$, and likewise on the other side. Consequently with fixed finite local restrictions on $J,J'$, and with the exact coprimalities handled as below, the two full counts have independent standard Gaussian limits after centering by $2L$ and dividing by $\sqrt{2L}$. To be precise about an upper bound when some lifts are impossible, one can replace the conditional two outside counts by independent Gaussians in a bounded continuous test with arbitrarily small uniform error on **valid** data. For rectangle probabilities use uniform convergence of the bivariate distribution functions at all thresholds, by a finite grid and monotonicity with continuous Gaussian limits. Then enlarge the nonnegative Gaussian average over $J,J'$ by dropping any unwanted nonlocal exclusions. This step never constructs a lift on invalid data.

## 4. Computing the first and mixed moments

Fix a positive integer $m$ independent of $n$, and let $\mathcal P(m)$ be all primes of degree at most $m$. All errors with subscript $m$ may depend on that fixed set. Put
\[
 \kappa_D(A)=\prod_{\pi\mid A,\ \pi\nmid D}(1-|\pi|^{-1}),\quad
 C_m(P)=\prod_{\pi\in\mathcal P(m),\ \pi\mid P}(1-|\pi|^{-1}).
\]
On the fixed unit class,
\[
 \mathbb E_U C=\mathbb E_A\kappa_D(A),\qquad
 \mathbb E_U C^2=\mathbb E_{A,A'}\kappa_D([A,A']).
\]
Here and below brackets mean lcm. These are exact by $S\ge2a$. Also $\mathbb E_U|C-C_m|^2\ll_q q^{-m}$ for all large $n$ at fixed $m$. Indeed the small-prime product is the exact probability in $A$ of avoiding common small primes, and the remaining loss in mean is at most $\sum_{\deg\pi>m}|\pi|^{-2}$ since $\deg\pi\le a<S$ on a possible common factor. The difference is in $[0,1]$.

The first moment before truncation is $\mathbb E_{U}T=\mathbb E_{F,A}\mathbf1_{(A,B_F)=1}$. For the finite-$\beta$ regime one may enforce the units only through $m$ at cost
\[
 \mathbb E_{F,A}\mathbf1_{\exists\pi\mid(A,B_F),\,\deg\pi>m}
 \ll_q q^{-m}+q^{-v}L . \tag{47}
\]
For $\pi\nmid D$ the divisibility probability in $F$ is at most $q^{-\min(v,\deg\pi)}$, including an allowed single representative, and primes of $D$ are impossible. Sum with the factor $1/|\pi|$ from $A$ up to degree $a$. At fixed $m$ the residues of $F$ on $\mathcal P(m)$ are uniform for large $n$. The averaged small-prime condition therefore gives $\kappa_D(A)$ restricted to that list. It follows that $\mathbb E_U T=\mathbb E_U C+o(1)$ by taking $m\to\infty$ last.

For $T_\pm$ the same calculation gives
\[
 \mathbb E_U T_\pm=p\,\mathbb E_U C+o(1),\qquad
 \mathbb E_U (T_- C_m)=p\,\mathbb E_U(C C_m)+O_q(q^{-m})+o_{q,c,m}(1). \tag{48}
\]
For the mixed identity, on $A\mid Y_F$ the primes of $A$ cannot divide $P$, since $D Y_F=B_F P-\varepsilon$. The primes of $D$ are also impossible. At the other primes of $\mathcal P(m)$, $P$ is uniform and independent across primes in the remaining lift. Thus the conditional mean of $C_m$ is
\[
 J_m(A)=\prod_{\pi\in\mathcal P(m),\ \pi\nmid DA}(1-|\pi|^{-2}),
\]
the same as under $(A,P)=1$ without the hit. Given any of these residues, §3 supplies the conditional Gaussian for the outside count. For the valid $A,F$ replace the cutoff probability by the Gaussian distribution at $(d_\pm-\omega(A)-L)/\sqrt L$ with uniform $o_{q,c,m}(1)$ error, including bounded digit effects. Now discard the unit restrictions above $m$ at cost (47). Average over $A$ with the remaining finite restrictions and $J_m(A)$ fixed. The Gaussian convolution gives $\Phi(\beta)$ since $(d_\pm-2L)/\sqrt{2L}\to\beta$. Restoring the full $\kappa_D(A)$ costs $O_q(q^{-m})$. Thus the resulting average is $p\mathbb E_A\kappa_D(A) J_m(A)$, as claimed. For the first identity omit $C_m$ and take $m$ to infinity. In particular the middle assertion of (45) follows.

## 5. The two distinct free monics

For fixed $A,A'$ put $G=(A,A')$, $g=\deg G$. A hit implies $(B_F,A)=(B_{F'},A')=1$. The two required residues of $U$ then agree modulo $G$ exactly when $G\mid F'-F$, by the determinant displayed in §3. The CRT probability is $q^{-2a+g}$, including repeated factors. For the off-diagonal $F\ne F'$ this requires $g<v$, costs $q^{-g}$ before excluding equality, and we can use $F'=F+GW$ with $W\in V_{v-g}$ uniform and $W=0$ omitted with **its mass removed**. The net factor is $q^{-2a}$. No independence of $F,F'$ after this switch is used. The sum of contributions with $g>g_0$ is $\ll_q q^{-g_0}$ by averaging the possible common divisors of $A,A'$.

Keep $g\le g_0$ fixed and fix $m\ge g_0$. Sum over $G$ of degree $g$ with factor $q^{-2g}$ and average over $J,J'$ of degree $a-g$. On the valid hits the outside primes in §3 give an upper bound for the probability of both cutoffs,
\[
 \Phi((d_- -\omega(J)-L)/\sqrt L)\,
 \Phi((d_- -\omega(J')-L)/\sqrt L)+o_{q,c,g_0}(1)
\]
uniformly. For this upper bound one can simply omit all extra bad-prime incidences since they only increase the counts, retaining those of $J,J'$ themselves. Relax the unit restrictions and $(J,J')=1$ to primes through $m$. The last display now averages to $p^2$ times the finite-condition mass up to $o_{q,c,m,g_0}(1)$ by the finite-residue version in §3, uniformly in $F,W,G,D,p_0$. Restore $W=0$ in the resulting nonnegative upper bound. For large $n$ both $v$ and $v-g$ exceed the total degree of the finite list. At a prime of $D$ neither $B$ is divisible. At other primes dividing $G$ the two residues coincide, while at primes outside $DG$ the pair of residues is uniform by the unit linear change from $F,W$. Thus the finite unit probability is exactly the small-prime part of $\kappa_D([A,A'])$. Restoring full coprimality of $J,J'$ and the full product costs $O_q(q^{-m})$ on average for each $G$, by two independent divisibilities for the gcd and the reciprocal norm loss on a divisor of $JJ'$. There are no large primes from $G$. The $q^{-2g}$ weights sum to a bounded total. Using (46) for the diagonal and then letting first $m$ and then $g_0$ grow gives
\[
 \mathbb E_U T_-^2\le p^2\mathbb E_U C^2+o(1).
\]
In particular the norm is bounded, so $C_m$ in (48) can be replaced by $C$ by Cauchy with limiting error $O_q(q^{-m/2})$. Expanding the square proves the last part of (45).

## 6. Reassembly, tails and normalization

Since $0\le C\le1$, (45) implies $\mathbb E_U|\min(T,C)-pC|=o(1)$. The upper truncation changes the minimum only on the event in (45), and the band between truncations has vanishing first moment. For $\beta_n\to-\infty$ the upper truncation alone suffices. Use $d_+$ as defined, still between two positive constant multiples of $L$. The high tail proof is unchanged. The expected mass below $d_+$ tends to zero by the single-hit count of §3. For this upper bound drop all unit restrictions **after** bounding the conditional cutoff probability on valid data by the Gaussian expression, and average over all $A$. Here $v$ need not grow. This gives the same minimum conclusion with $p=0$. For $\beta_n\to+\infty$ the lower truncation alone works. Its diagonal bound still holds, the mixed moment has factor $p=1$, and the off-diagonal argument may bound the two cutoff probabilities by one. Hence $\|T_- - C\|_2=o(1)$ and the minimum conclusion follows by monotonicity. These arguments for every convergent subsequence in the extended reals permit the moving $p_n=\Phi(\beta_n)$ in (44).

Return to uniform $P$, without conditioning. Put $M(P)=q^{-k}\sum_{D:(D,P)=1}\min(T_D,C)$ with $T_D=q^k N_D(P)$. Then $0\le M\le p_k(P)p_a(P)$ and the uniform conditional conclusions imply $\|M-p_n p_k p_a\|_2=o(1)$ by boundedness and the averaged first absolute moment. For the full, untruncated positive mass
\[
 \left\|\sum_D N_D-p_k p_a\right\|_2\ll_{q,c}q^{-c' n}
\]
for some $c'=c'(c)>0$. Indeed group $AD$ at length $a+k\le n/2-cn/2$ and use [SD (2)](dispersion.md) with modulus $AD$, target $\varepsilon$, free length $u$, monic length $s$ and coefficients bounded by $\tau(AD)=q^{o_q(n)}$. Here $s-u>.198n,\ u>.116n$. The complete center is exactly $p_k p_a$. This step is an unrestricted weighted sum over moduli, not the variance at one prescribed divisor. Finally $Z_k=\sum_D N_D+p_k p_a-2M$, proving (44).

**Scope.** At fixed positive linear slack at the dispersion boundary, (44) identifies a limiting transition for the worst-case adaptive comparison. It has no primitive Möbius predicate and no bound for the residual scalar. In particular neither an $o(1)$ comparison with no rate per degree nor an obstruction for adversarial coefficients can be summed as a power saving for the whole problem. The direct paired calculation uses a different summation order, keeping the opposite sign inside the progression. Its low-side weight is fixed independently of the opposite factorization. It can exceed $u$ in total divisor length without contradicting (44).

## Verification status at the stop point

This file preserves the analytic diagnostic as derived before the regrouping check. It is an unaudited argument submitted to no external service. The normal-limit and truncation claims here are proposals for reassessment. The independent auditor's review concerned CD and its own logarithmic estimates, not (44). There is no numerical validation of this limiting transition in this folder. The result is not used in the regrouping argument.
