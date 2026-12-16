> **Research draft · UNVERIFIED.** [Scope and assumptions](../README.md) · [Original hashes and edits](../SOURCES.tsv) · [Reproduction](../CHECKS.md). Line numbers and digest references refer to the original records.

# Reduced denominators and the signed missing factor

16 December 2026, follow-up working note. The [strict-slack snapshot](transfer.md) is unchanged. I use (A)–(K) of the [inverse averages derivation](inverse-averages.md) and [the independent reduced-denominator note](../reviews/reduced-denominator.md), here called RD. All normalizations are given again below.

**Main progress.** RD works for arbitrary bounded separated coefficients. In the problem at hand there is a signed remaining factor of the modulus. Averaging it gives a different estimate. With a growing roughness cutoff $z=\lceil n^{4/5}\rceil$, all reduced denominators except those within $O(z\log n)$ of the full shorter modulus can be removed, including after the exterior costs. This is at a varying cutoff and uses the specific sieve and Möbius coefficients. A second version gets within $O(\log n)$ at a much smaller roughness cutoff. Neither estimate saves at the full denominator. See §§3–5.

## 1. File and normalization checks

The RD manifest verified for all three files, SHA-256 of the manifest `313596b4c488243de1dc0aa977e68b487ff2b10a8f1fbd51f11aa935ba124694`. Its program reproduced the saved test output with Python in isolated mode. The input hash `2429d700d17dd08d1f0883365e92a51584cd9d6f6a930b7c9afeed2059a405be` matches the local inverse note through §5. I separately implemented a reconstruction on the monic translate with nonconstant complex weights and a check using Ramanujan sums, including a negative test dropping the monic phase. See [program](../checks/research/check_projections.py), output. These small-field tests check algebra.

Write $q=729$, $\mathcal M_i$ for monics of degree $i$, $V_i$ for the space of degree $<i$, and $\mathbf e$ for the standard additive character of the $T^{-1}$ coefficient via trace to $\mathbb F_3$. All primes and divisors are monic. For $0<u<r\le s,\ n=s+u,\ m=r-u$, the monic projection on the shorter squarefree modulus $Q\in\mathcal M_r$, with longer variable $P\in\mathcal M_s$, is
\[
 K_Q^*(P)=\mathbf1_{(P,Q)=1}\left(q^m\mathbf1_{\varepsilon\bar P\bmod Q\ \in\mathcal M_u}-1\right).
\]
Here $\varepsilon=\pm1$ and inversion is on units. This sums every $W\ne0$ in $V_m$ with monic projection phase. Reciprocity reverses the sign of the inverse term when switching orientation, since $\deg W<r+s-1$ and $\bar P/Q+\bar Q/P\equiv1/(PQ)\pmod R$ for $R=\mathbb F_q[T]$. The scalar monic subtraction is unchanged. Orthogonality uses the full $\mathbb F_q$-linear subspace with an $\mathbb F_3$ trace pairing, not an unscaled test against one monomial. In particular $\operatorname{Tr}_{729/3}(1)=0$.

The contribution in the original normalization is $\mathbb E_{Q,P}\alpha_Q\beta_P K_Q^*(P)$ with denominator $q^{r+s}$ even when summing over all $D,E$ of fixed degrees. This is $q^{j+k+d+e}$ in the notation of (D), since $r,s$ sort $j+d,k+e$. There is no second factor of $q^{-d-e}$. When expanding $P=T^s+p$ on $V_s$, the coefficient of the character $\mathbf e(Ap/G)$ for $G\mid Q$, $A/G$ reduced of denominator degree $g$ is
\[
 \mathbf e(AT^s/G)\,c_Q(A/G),\qquad
 c_Q(A/G)=q^{-u}\sum_{\substack{B\in\mathcal M_u\\(B,Q)=1}}\mathbf e(-\varepsilon A\bar B/G)
       -\frac{\phi(Q)}{|Q|}\frac{\mu(G)}{\phi(G)} . \tag{1}
\]
In this expression $B$ denotes a new complementary variable after grouping. Substitution of $P=\varepsilon\bar B$ in the residue-ring transform introduces $q^{m-r}=q^{-u}$. Reduction of units from $Q$ to $G$ has fiber size $\phi(Q)/\phi(G)$. At $G=1$ use the constant character. For each fixed $Q$ distinct reduced fractions remain distinct on $V_s$ by $s\ge r$. For different $Q$ the monic phase can differ in the same frequency bin. My finite reconstruction using the full phase matched, and deliberately omitting it changed the answer in all ten test cases.

**Constant coefficient.** Removing the old zero mode subtracts the unit indicator. It does not remove the constant in this different Fourier transform. Inclusion-exclusion gives
\[
 c_Q(0)=-\sum_{J\mid Q,\ \deg J>u}\mu(J)/|J|.
\]
For irreducible $Q$ this is $+q^{-r}$. For $Q$ the product of two primes both of degrees $\le u$ with sum $r>u$ it is $-q^{-r}$. The first sign agrees with RD. The earlier (J) statement about cancellation applies only to the leading terms. For a prime $Q$, direct Parseval over all residues gives energy $q^{m}-1-q^{-r}$, and removing the constant leaves $q^m-1-q^{-r}-q^{-2r}$. This check excludes a normalization that would inadvertently make the high frequencies small.

## 2. Independent derivation of the RD saving

For $g\le u$, write $Q=G H$ and expand the $H$ exclusions using $J\mid H$. At $l=\deg J\le u-g$ the two terms in (1) for that divisor cancel exactly because $B/J$ runs uniformly modulo $G$. At $u-g<l\le u$ the first vector in the numerator variable has norm at most $q^{-l}q^{(g-u+l)/2}$, by injectivity of inversion on the eligible classes and Parseval over all numerators. This is at most $q^{g-u}$. At $l>u$ that vector is empty. The subtracted vector at $l>u-g$ has norm at most $q^{-l-g/2}$. This gives
\[
 \sum_{A\bmod G}^{*}|c_Q(A/G)|^2\le4\tau(Q)^2 q^{2(g-u)}
\]
including $g=u$ and $g=0$. Here $\tau$ is divisor count. For $g>u$ direct injectivity costs at most $q^{(g-u)/2}$ in norm and the subtracted vector at most 1, giving squared norm $\le4q^{g-u}$. There is no exact vanishing for general $g\le u$.

At a **fixed** degree $g$, two fractions with equal first $s$ negative digits give $[T^{-1}]{}(A/G)G'v=0$ for all $v\in V_{s-g}$. The free part of $G'$ maps isomorphically to the residue space mod $G$, multiplication by $A$ is invertible, and the top-digit pairing is perfect. Thus the rank is $\min(g,s-g)$, including rank zero at $s=g$. For each candidate $G'$ there is at most one numerator by $s\ge g$ and at most $q^{r-g}$ multiples $Q'$. This gives multiplicity $q^{r-\min(g,s-g)}$, sharper than my earlier use of the ambient modulus. At $g=0$ the bound follows by counting the moduli. At $2g=s$ the denominator and numerator are unique.

Let $\mathcal T_g^*$ denote the degree-$g$ part of the average. By Parseval and Cauchy in each bin one obtains (RD (4)) the average of the above energies over $Q$ and divisors $G$ times $q^{-\min(g,s-g)}$ as an upper bound on $|\mathcal T_g^*|^2$. There are at most $q^r$ such pairs by fixing $G$ and its complementary factor, without squarefree restrictions. Thus
\[
 |\mathcal T_g^*|\le
 \begin{cases}
 q^{g-u-\min(g,s-g)/2+o_q(n)},&g\le u,\\
 2q^{-u/2},&u<g\le s/2,\\
 2q^{g-n/2},&g>\max(u,s/2).
 \end{cases}
\]
The first case has largest exponent $-\min(u,s-u)/2$ by evaluating at $g=u$. For $.599n<r\le s<.884n$ the first two ranges cost $q^{-.058n+o_q(n)}$ in total. The third sums geometrically, so RD's $n/2-(6+\epsilon)\log_q n$ cutoff pays even $O(n^6)$ exterior cost. The equality $g=n/2$ yields no saving. The case $s=r$ presents no problem for this result. These are valid bounds for arbitrary bounded separated coefficients with the indicated squarefree support. They improve (K) even when the two lengths are the same.

## 3. Using the signs instead of discarding them in a frequency bin

Here is a further estimate requiring the actual structure of the shorter coefficient. Let $z\ge2$ be an integer. In addition to the ranges of §2 assume that for squarefree $Q$ its product $Q_<$ of prime factors of degrees $<z$ determines a complex weight $\theta(Q_<)$ of modulus at most one, and that
\[
 \alpha_Q=\mu(Q)\theta(Q_<).
 \tag{2}
\]
Set $\alpha=0$ for nonsquarefree inputs. $\beta_P$ is arbitrary of modulus at most 1. In the application $\theta$ selects a prescribed degree of the small part and the allowed bands in the sieve, since each included sieve divisor has coefficient $\mu(D)$. Importantly this selection is on the *small part only*. It does not impose an additional condition on the factorization of the large part. This also holds after switching orientation.

For $1<R_0\le q^{1/4}$ put
\[
 M_z(R_0)=\prod_{\deg p<z}(1-(R_0/q)^{\deg p})^{-1}.
\]
Then uniformly in all these data the estimate is
\[
 \boxed{|\mathcal T_g^*|\ll_q (g+1)\, M_z(R_0)^2 R_0^{-(r-g)} .} \tag{3}
\]
There is no divisor-count subexponential here. This is important near $g=r$. It applies to the **sum over all nonzero $W$**, with the exact monic phase.

**Step 1, return only the numerator to physical space.** Let $c_G(X)=\sum_{A\bmod G}^{*}\mathbf e(AX/G)=\prod_{p\mid G}(|p|\mathbf1_{p\mid X}-1)$ for squarefree $G$ (this notation is distinct from (1)). Substituting (1) and summing the reduced numerators gives the two terms of $\mathcal T_g^*$:
\[
 \mathbb E_{G\in\mathcal M_g,P\in\mathcal M_s,B\in\mathcal M_u}
 \beta_P \mathbf1_{(B,G)=1}c_G(BP-\varepsilon)\,
 \mathbb E_{H\in\mathcal M_{r-g}}\alpha_{GH}\mathbf1_{(H,B)=1},
 \tag{4}
\]
minus
\[
 \mathbb E_{G\in\mathcal M_g,P\in\mathcal M_s}
 \beta_P\,\frac{\mu(G)c_G(P)}{|G|}
 \mathbb E_{H\in\mathcal M_{r-g}}\alpha_{GH}\frac{\phi(H)}{|H|}.
 \tag{5}
\]
Here $G$ is restricted to squarefree values with the full denominator $q^g$. Indeed $Q=GH$ and the outer averaging constant is $q^{-r}=q^{-g}q^{-(r-g)}$. Coprimality of $G,H$ is automatic on support. Multiplication of the Ramanujan argument by the unit $B$ preserves it. These identities retain the monic phase and cover $g=0$ too.

**Step 2, a uniform mean over the missing factor.** Write
$\kappa(X)=\prod_{p\mid X}(1-(R_0/q)^{\deg p})^{-1}$. Both inner averages are bounded by
\[
 \ll_q R_0^{-(r-g)} M_z(R_0)^2\kappa(G)\kappa(B)
 \tag{6}
\]
with $B=1$ for (5). To prove it, take the degree $r-g$ coefficient of the normalized generating series for $H$. Factor $H=H_< H_\ge$. Conditional on $G$, the part from $H_<$ has arbitrary bounded coefficients per polynomial including the possible $\theta(G_< H_<)$, and absolute coefficient norm at $R_0$ at most $M_z(R_0)$. For primes of degree $\ge z$ outside $GB$ the large part has Euler factors
$1-(X/q)^{\deg p}$ in (4), or $1-(1-|p|^{-1})(X/q)^{\deg p}$ in (5). Complete the first product to $1-X$ via polynomial zeta. Removing primes below $z$ and those dividing $GB$ costs at most $M_z(R_0)\kappa(G)\kappa(B)$ in absolute coefficient norm. In (5) the additional ratios have product norm bounded by
\[
 \prod_p\left(1+\frac{|p|^{-1}(R_0/q)^{\deg p}}{1-(R_0/q)^{\deg p}}\right)\ll_q1 .
\]
This is uniform up to $q^{1/4}$, by the prime count. The use of zeta here is first a formal identity, followed by convergence of the corrected product. Direct absolute summation of the original large-part Euler product outside the unit disk would fail. This proves (6).

**Step 3, pay for the Ramanujan weights in mean.** When $B$ is a unit mod $G$, $BP-\varepsilon$ is uniform modulo $G$ as $P$ varies, since $s\ge g$. Therefore
\[
 \mathbb E_P|c_G(BP-\varepsilon)|=\prod_{p\mid G}2(1-|p|^{-1})\le2^{\omega(G)} .
\]
The same bound applies to $c_G(P)$. Also $\mathbb E_B\kappa(B)\ll_q1$ and $\mathbb E_G 2^{\omega(G)}\kappa(G)\ll_q g+1$. For the first, expand the positive divisor coefficients $\prod_{p\mid J}(\kappa(p)-1)$ on squarefree $J$ and use probability at most $|J|^{-1}$. For the second one may extend to all monics using $2^{\omega(G)}\le\tau(G)$ and the same expansion. Indeed $\mathbb E_G\mathbf1_{J\mid G}\tau(G)\le |J|^{-1}\tau(J)(g+1)$ by submultiplicativity and the elementary mean of $\tau$. The resulting products converge since $\sum_p(\kappa(p)-1)/|p|\ll_q1$. This proves (3) by (4)–(6). It is critical to average over $H$ **before** taking absolute values. The large missing factor is not a new cancellation assumption.


## 4. Explicit applications and the order of limits

Throughout, constants in powers of $n$ below are deliberately loose. All logs without subscripts are natural. The band construction in the frozen transfer uses $K=\lfloor\sigma/(16\delta)\rfloor$, $\sigma=10^{-6}$, and required $n\ge1/\delta$ and $\delta\le10^{-9}$. Its other $n$ thresholds can be taken independent of $\delta$ once these two inequalities hold. In detail the band degree bound needs only $z\le2\delta n$, the factorial inequalities only $K\ge62$, and the finite divisor count and correction tails are uniform for all inputs of degree $O(n)$. The progression and derivative savings absorb only uniform divisor counts and polynomial degree enumeration. The original smoothing bound CP (7) uses fixed derivatives of the chosen $f$ and constants independent of $\delta$. Thus the following varying cutoffs may be used. This is a direct recheck of the proof, not an inference by exchanging two limits.

**Choice A, keep a strip deletion.** Take $\delta=n^{-1/5}$, $z=\lceil n^{4/5}\rceil$ for sufficiently large $n$. The frozen transfer leaves its residual region and error $O_{q,f}(n^{-1/5})$ including the superpolynomial $K^{-K}$ tail. Removing $|j-k|\le n^{1/10}$ costs $O_{q,f}(n^{-1/10})$ since the number of ordered pairs is $O(n^{1.1})$ and the normalized cost per pair is $O(n^2/z^4)$. On remaining pairs apply the complementary replacement to $A,B$ only, with the same parameters. The zero inverse term estimate of §3 in the inverse note remains negligible, because the factorial bound uses $j,k>.599n$ and $\lfloor(j-z)/(z-1)\rfloor\ge\lfloor .5 n^{1/5}\rfloor$ for large $n$. The tail $q^{-z/2}$ is negligible as well.

In (3) set $R_0=\exp(1/z)$. By the prime count,
\[
 \log M_z(R_0)\le\sum_{1\le d<z}\exp(d/z)/d+O_q(1)\le\log z+O_q(1),
\]
using $e^x-1\le(e-1)x$ for $0\le x\le1$. Hence every part with $r-g\ge 30z\log n$ contributes at most $O_q(n^3 n^{-30})$ per degree group and $g$. There are at most $O(n^7)$ total costs, counting the exterior $n^2$, the ordered $j,k$, the sieve degrees $d,e$ and $g$. This proves the claim on this scale. Grouping is essential to the stated cost. The remaining width is $o(n)$, although the numerical asymptotic threshold is extremely large.

**Choice B, logarithmic distance from full degree.** Let $z=\max(2,\lceil\log_q\log n\rceil)$, $\delta=z/n$. The **entire primorial** of degrees $<z$ has degree $\le\sum_{d<z}q^d\le q^z/(q-1)=O_q(\log n)$. Thus the exact indicator $R_z$ expands without any sieve tail, using all its squarefree divisors. This applies also to $R_z(A),R_z(B)$ on the residual region. The frozen deletions apply either with the rechecked uniformity above or simply with these exact expansions, which have maximum degree less than $\sigma n$. Here (A) gives a smoothing error $O_{q,f}(z/n)$, but we **keep** the diagonal as $z^{-4}$ alone is too weak to discard a strip. The zero inverse mode is small: its coefficient sum is $\prod_{d(p)<z}(1-2/|p|)$, and the ordinary signed mean $u_j$ is at most $O_q(R_0^{-j} M_z(R_0))$ by the same Euler argument as above. The common-prime correction needs a sharper bound than $q^{-z}$ for this choice. For the restriction $(C,Z)=1$ in the zero mode, sum **both** signed coefficients jointly. The normalized bivariate series is
\[
 \prod_{d(p)\ge z}\big(1-(X/q)^{d(p)}-(Y/q)^{d(p)}\big).
\]
Its absolute coefficient norm at $R_0=q^{1/4}$ is $\ll_q M_z(R_0)^2$ after factoring out the two zeta inverses as in CP §1 and restoring the low-prime exclusions. This gives $O_q(R_0^{-j-k}M_z(R_0)^2)$, which suffices. No assumption about the two translated polynomials enters this independent average.

With $R_0=q^{1/4}$, $\log M_z(R_0)\ll_q q^{z/4}\ll_q(\log n)^{1/4}$. Hence (3) removes **all $r-g\ge 80\log_q n$** at total cost $O_q(n^{-12+o(1)})$, including the $O(n^7)$ costs. No diagonal hypothesis is needed. This conclusion is for the actual grouped short-side signed coefficient, with a varying roughness level. It is not a bound of that strength for arbitrary separated weights or for each fixed $\delta$ as $n$ runs to infinity.

In both choices the maximal degree $g=r$ still occurs. The fact that the set of retained $g$ has density zero does not help. The CP density-of-exceptions result concerns $j,k$, not this new variable.

## 5. A different reduction on the original inverse frequencies

Projection to a reduced denominator in the $P$ variable is **not** the same as reducing $W/Q$ prime by prime. The next argument uses the latter idea on both sides at once. It gives a second reduction, not an assertion that two truncations commute.

Keep the degree groups and cutoff from choice B. Both sides now have coefficients of form (2), say $\mu(Q)\theta(Q_<)$ and $\mu(P)\chi(P_<)$. The following also works for the analogous band coefficients. For monic coprime $G,H$ of degrees $g,t$ with $p_0=g+t-n>0$ put
\[
 \mathcal K(G,H)=\sum_{\substack{w\in V_{p_0}\\(w,GH)=1}}
 \mathbf e\left(\varepsilon w\bar H/G-[T^{p_0-1}]w/T\right).
 \tag{7}
\]
As usual $[T^{p_0-1}]w/T$ means the extracted scalar divided by $T$. These denominators have positive degrees since $g\le r<n,\ t\le s<n$. Thus $w=0$ never occurs.

In the nonzero packet set $J=(W,Q),\,L=(W,P)$, $Q=GJ,\ P=HL,\ W=JLw$. All four polynomial factors are squarefree and pairwise coprime on support. Writing $l=r-g,\ v=s-t$, necessarily $l+v<m$. The only condition left on $w$ is $(w,GH)=1$; it may share factors with $JL$. There is no inclusion-exclusion sign attached to this partition. Monicity makes the leading scalar identical, and the inverse phase reduces exactly to that of (7). Consequently the group is the sum over $l,v\ge0,\ l+v<m$ of
\[
 \mathbb E_{G\in\mathcal M_g,H\in\mathcal M_t}
  \mathbf1_{(G,H)=1}\mathcal K(G,H)\,
 \mathbb E_{\substack{J\in\mathcal M_l,L\in\mathcal M_v}}
 \mathbf1_{(GJ,HL)=1}\alpha_{GJ}\beta_{HL}. \tag{8}
\]
The expectation does not divide by the number of coprime pairs. Both normalizations are full monic counts.

For the inner average, take the normalized coefficient of bidegree $(l,v)$. The contributions of the two small parts, including all restrictions, have absolute coefficient norm at most $M_z(R_0)^2$. For primes of degree at least $z$ outside $GH$ the local factors are $1-(X/q)^d-(Y/q)^d$. After multiplying and dividing by the two one-variable factors, the correction product has bounded norm because $R_0^2<q$. Removing low and forbidden primes in the one-variable products costs at most $M_z(R_0)^2\kappa(GH)^2$. Thus the inner average is
\[
 \ll_q R_0^{-(l+v)}M_z(R_0)^4\kappa(GH)^2 .
\]

To exploit this without paying $q^{p_0}$, the following first absolute moment is useful:
\[
 \mathbb E_{G,H}\mathbf1_{(G,H)=1}|\mathcal K(G,H)|\kappa(GH)^2\ll_q(n+1)^5 . \tag{9}
\]
It suffices to consider squarefree $G,H$ here and in (8). Expand $(w,GH)=1$ by Möbius inversion, starting with $w\ne0$. A term fixes $J'\mid G,L'\mid H$ with $\deg(J'L')<p_0$. After canceling $J'L'$ the unrestricted nonzero sum at $G'=G/J',H'=H/L'$ again has the monic phase. Its absolute value is bounded by 1 plus
\[
 q^{p'}\mathbf1_{\varepsilon\overline{H'}\bmod G'\in\mathcal M_{n-\deg H'}},
 \qquad p'=\deg G'+\deg H'-n>0 .
\]
For each fixed pair of removed degrees, averages over $J',L'$ of $\kappa^2$ cost $O_q(1)$ after dropping restrictions, by the same positive divisor expansion. The 1 costs a bounded mean as well. For the indicator use $q^{p'-\deg G'-\deg H'}=q^{-n}$. Each contributing pair corresponds uniquely to two divisors $G'\mid F$, $H'\mid F+\varepsilon$ for a degree-$n$ monic $F$, since the complementary multiplier of $H'$ is precisely the prescribed representative of degree $n-\deg H'<\deg G'$. Bound by
\[
 \mathbb E_F \tau(F)\tau(F+\varepsilon)\kappa(F)^2\kappa(F+\varepsilon)^2
 \le \mathbb E_F\tau(F)^2\kappa(F)^4\ll_q(n+1)^3 .
\]
For the last inequality $\tau(F)^2\le d_4(F)$ locally by $(e+1)^2\le\binom{e+3}3$, and $d_4$ counts four ordered monic factors, with mean $\binom{n+3}3$. Expand $\kappa^4$ in positive squarefree divisor coefficients and use $\tau(JF')^2\le\tau(J)^2\tau(F')^2$ and convergence as before. There are at most $(n+1)^2$ length pairs. This proves (9) (with squarefree support), and shows that the pole-removing benefit survives the full original inverse packet.

Taking $R_0=q^{1/4}$ under choice B, all terms of (8) with $l+v\ge 100\log_q n$ have combined normalized cost $O_{q,f}(n^{-12+o(1)})$ or smaller: there are $O(n^8)$ exterior and length costs, the first moment costs $O(n^5)$, and $R_0^{-100\log_q n}=n^{-25}$. The remaining $w$ are units modulo both reduced factors. This is a genuine simultaneous reduction of the gcds. It does not estimate the primitive term $l=v=0$. The large norms of individual character sums are not evidence that the signs in (8) fail to cancel.
