> **Research draft · UNVERIFIED.** [Scope and assumptions](../README.md) · [Original hashes and edits](../SOURCES.tsv) · [Reproduction](../CHECKS.md). Line numbers and digest references refer to the original records.

# Audit guide and exact error budget for signed denominators, v1

Frozen 16 December 2026. **Unverified research derivation. The full asymptotic at 729 remains open in this work.** The development through the two signed estimates is [signed-denominators.md](signed-denominators.md), with [inverse-averages.md](inverse-averages.md) for the Fourier derivation. The [strict-slack transfer v1](transfer.md) and [base](frozen-base.md) are dependencies. No use is made of the unverified additive-twists vanishing argument. This document fixes the scope of the two cutoffs, records negative tests and identifies the exact missing estimate.

## 1. Norms, region, projection order

Fix $q=729$ and let $n$ grow through all positive integers. For $z\ge2$ let $R_z$ mean absence of prime divisors of degree $<z$. Put $S=\prod_p(1-(|p|-1)^{-2})$, $|p|=q^{\deg p}$, and $\Delta_n=n^2q^{-n}N_n-S$ for the degree-$n$ monic prime-pair count at shift $1$. The smooth filter $f$ is that of the base §4. The normalized determinant block $D_{jk}(\varepsilon)$ is $q^{-n}$ times the sum of $\mu(C)\mu(Z)R_z(A)R_z(B)R_z(C)R_z(Z)$ on monic $BZ-AC=\varepsilon$, with respective degrees $n-j,n-k,j,k$ for $A,B,C,Z$.

Sort $j\le k$, and use sign $+1$ for the original order and $-1$ for the swapped order, counting equality just once with $+1$. Use the transfer residual region $\mathcal R$:
\[
 .6<x=j/n\le y=k/n<10500/12167,\quad
 x>(16501/20000)y,\quad x+y<1.575,\quad
 H(x,1-y)+H(1+x,1-x)-(1-x)\log27>-1/20000
\]
with $H(a,b)=a\log a-b\log b-(a-b)\log(a-b)$. The three excluded equalities are covered by strict slack. The surviving example $x=.68,y=.72$ has entropy exponent $.22404\ldots$ and lies strictly in this region.

In each block retained, expand the two complementary flags as in transfer §1 (or exactly for choice B). A selected squarefree $D\mid A,E\mid B$ has degrees $d,e$, respectively. Combine the two variables $DC,EZ$ and sort their lengths $r\le s$, reversing the inverse sign if they are exchanged. Each is squarefree, because the sieve factors are on primes below $z$ and the marked factors are rough. The smaller coefficient is $\mu(Q)\theta(Q_<)$ determined by the small part of the modulus and the analogous statement holds on the larger side. There is a unique split, so no multiplicity. Here $u=n-s,\ m=r+s-n=r-u$. Every grouped mean has denominator $q^{r+s}$. No factor $q^{-m}$ may be inserted in the remaining frequency sum.

For each group there are two **alternative** retained sums:

* The sum of the projections $\mathcal T_g^*$ of the entire nonzero packet at the retained degrees $g$ in signed-denominators §§1–4. $\mathcal T_g^*$ is exactly (4) minus (5) there, including contributions where the two modulus variables are not coprime. Coprimality is recovered in the complete projection. The character on $T^s$ cannot be dropped when using Fourier bins.
* For choice B alternatively use the retained terms of (8) there, with $l+v<100\log_q n$. These partition **original** modes by their two gcds on the initially coprime squarefree support. The reduced numerator is prime to $GH$, not necessarily to $JL$. Equation (9) there is asserted on squarefree $G,H$ with the full monic denominator, exactly as used in (8). Its physical majorant is $1+q^{p'}\mathbf1_{\rm hit}$ even on a miss.

Call the result of either chosen retention, summed over $d,e$ and the retained ordered degree pairs with multiplier $n^2 f(j/n)f(k/n)$, $\mathcal V_n$. Use one version throughout. The two truncations cannot simply be intersected. In particular neither gives permission to remove the primitive or the full-denominator term.

## 2. Quantifiers and losses

For choice A put $\delta=n^{-1/5}$, $z=\lceil\delta n\rceil$, omit $|j-k|\le n^{1/10}$, and retain $r-g<30z\log n$. For choice B put $z=\max(2,\lceil\log_q\log n\rceil)$, $\delta=z/n$, keep even the exact diagonal, and retain $r-g<80\log_q n$ (or the alternative gcd cutoff above). The following are deductions as $n\to\infty$ with fixed $q,f$:
\[
 \Delta_n=\mathcal V_n+
 \begin{cases}
 O_{q,f}(n^{-1/10}),&\text{A},\\
 O_{q,f}(z/n),&\text{B}.
 \end{cases}
\]
In particular the unresolved estimate is $\mathcal V_n=o_{q,f}(1)$. These identities convey no smallness of $\mathcal V_n$.

| Source | Choice A | Choice B |
|---|---|---|
| Base (1), (6) incl. proper powers and reference tails | $O_{q,f}(q^{-n/200000})$ | same |
| Base (7), absolute smooth tail | $O_{q,f}(n^{-1/5})$ | $O_{q,f}(z/n)$ |
| Transfer (T) on deleted blocks, and complementary replacement on the rest | $O_{q,f}(n^{4/5}K^{-K}+n^4q^{-n/200000})$ | $O_{q,f}(n^4q^{-n/200000})$ by exact expansion |
| Strip after rough restriction | $O_{q,f}(n^{2+1.1}z^{-4})$ | no strip deletion |
| Original $W=0$ | exponentially small by joint product at $R=\exp(1/z)$ up to polynomial losses | exponentially small by joint product at $R=q^{1/4}$ up to subexponential losses |
| Discarded $g$ in signed estimate (3) | $O_q(n^{-20})$ including $O(n^7)$ costs | $O_q(n^{-12+o(1)})$ including $O(n^7)$ costs |
| Alternative simultaneous gcd tail, in place of the $g$ tail | not used | $O_q(n^{-12+o(1)})$ including $O(n^8)$ costs and (9) |

Here $K=\lfloor10^{-6}/(16\delta)\rfloor$. In A, $n\ge10^{45}$ is needed just for $\delta\le10^{-9}$, and no practical onset is claimed. In B the primorial degree is $O_q(\log n)$, so exact inclusion-exclusion uses only divisors of degree $\le10^{-6}n$ eventually. This removes any need to extrapolate a fixed-$\delta$ little-oh in B. In A the degree bound uses $(4K+6)z<10^{-6}n$, band estimates use only $K\ge62$, short product degrees and a uniform harmonic sum bound, and the tilted divisor tails have uniform subexponential costs. The base absolute tail counts 19 distinct primes and its constants use only the filter, field and fixed listing thresholds. The progression and derivative errors are uniform in all polynomial data, including the $o_q(n)$-size exclusion lists, and retain strict slack in the exponent. This explains why varying $\delta$ is permissible for these estimates. We do not remove repeated large prime factors using a constant depending on $2^{1/\delta}$. Nor do we import the base fixed-$\delta$ exceptional-pair argument or its rectangle approximation constants. In A the strip count is direct and in B it would fail. The lower-degree sieve projections of the separate fixed-cutoff argument are not needed in either table column.

### Explicit failure of the absolute zero-mode repair and signed replacement

In each fixed sieve degree group before orientation, $W=0$ contributes a scalar times
\[
 V_{j,k}(z)=q^{-j-k}\!\sum_{(C,Z)=1,\ \deg C=j,\deg Z=k}(\mu R_z)(C)(\mu R_z)(Z).
\]
Indeed the coprimalities with small factors are automatic and the scalar is the sum of $\ell_D\ell_E/|DE|$ over coprime choices in those degrees. Its absolute value is at most 1 by counting monics. Removing $(C,Z)=1$ with absolute error $O_q(q^{-z})$ is a valid individual bound, but **fails as a proof of negligibility** for choice B. In that case $q^{-z}$ is between $1/(q\log n)$ and $1/\log n$ eventually. Even the $O(n^4)$ original costs overwhelm this estimate. It is the bound that fails to suffice, not a claim that the actual error is large.

Instead the bivariate series for $V$ has local factor $1-(X/q)^d-(Y/q)^d$ for $d=\deg p\ge z$ and factor 1 otherwise. Factor $(1-X)(1-Y)$ formally and restore the low-prime omissions by the two inverse products. The interaction factor at a retained prime differs from 1 by $-(XY/q^2)^d/[(1-(X/q)^d)(1-(Y/q)^d)]$. Its absolute coefficient norm change is $O_q((R/q)^{2d})$ uniformly up to $R=q^{1/4}$. Summing over primes converges uniformly. Thus
\[
 |V_{j,k}(z)|\ll_q R^{-j-k}M_z(R)^2 .
\]
Here $M_z$ is defined in signed-denominators §3. Even allowing $O(n^6)$ total costs this is $O_q(n^6 z^2 e^{-1.198n/z})$ in A, more precisely stretched exponential, and $O_q(n^{6+o(1)}q^{-1.198n/4})$ in B. This argument is for the original zero mode. The **dual** constant after subtraction is generally nonzero, including $q^{-r}$ for a prime shorter modulus. It is covered by the signed estimate at $g=0$.

## 3. Independent checks of adjacent work

I read the [transfer review](../reviews/transfer.md), [fixed-cutoff projection](../reviews/projection.md), [reduced-denominator proof](../reviews/reduced-denominator.md) and [signed audit](../reviews/signed-audit.md). The RD manifest and the transfer audit's captured input manifest verified. The RD, cross-check and projection programs reproduced their saved outputs. The SHA-256 references read for the review, fixed projection and signed audit respectively are
```
50ee9ca5baf68209a6ea46b440aba46372a462df4e672f6b5e9dce2d1b85dc20
9d5902e6ff5631f5b4e4a83d50016a2f882d61979406beb9c71771ac648a6894
f1eac7e7aae41f1e46f250c2fb873966b110ab465cfd12c9aef58016a9a8d7cc
```

**Overlap.** In the progression test the modulus is $DC$. It is only $(D,EJ)=1$ that is forced in addition to the automatic coprimalities with rough $C$. A repeated factor of $EJ$ is a unit modulo $DC$. Our separate direct enumeration reproduces the raw values $4,-4$ for $n=6,j=k=4,q=3,z=2,D=1,E=J=T+1$, so imposing $(E,J)=1$ changes a nonzero term.

**Fixed rough-part projection.** Keep the original orientation $j\le k$ and $Y=BZ-\varepsilon$. For $G\mid C$ the Ramanujan sum is $c_G(Y)$. Summing these over every divisor of $C$ gives $|C|\mathbf1_{C\mid Y}$. Thus one may include $(B,C)=1$ from the start, but no additional $(Z,C)=1$ is needed or assumed inside that specific expansion. If $C=Z=T^2+1$, $B=T$ over $\mathbb F_3$, $Y=BZ-1$, then $c_1(Y)=1$ and $c_C(Y)=-1$ although $C,Z$ share all their roots. This can use $z=1$ as a purely algebraic check. Only after summation is the contribution zero. Likewise (4) and (5) of the signed note do not retain a separate $(P,Q)=1$ after Fourier expansion. This differs from (8), where we start with the original inverse and its required units.

For fixed sieve divisors, summing over all small parts $D_0\mid D$ of the reduced denominator gives $\sum_{D_0\mid D} c_{D_0}(B_0P-\varepsilon)=|D|\mathbf1_{D\mid B_0P-\varepsilon}$. It cancels exactly the projection's $|D|^{-1}$. The $|E|^{-1}$ changes $B_0$ averaging into averaging over multiples of $E$. The original zero contribution summed that way has a factor $\mathbf1_{(P,D)=1}$ from the $D$-unit indicator, which cannot be dropped for arbitrary inputs. I agree with this regrouping even if the grouped shorter/longer order is reversed, since the expansion is first on the residue ring.

I checked the fixed-$\delta$ argument's internal estimates separately. For $H\mid G\mid C$, $p=\deg H\le\gamma=\deg G\le j$, the normalized count for $H\mid Y$ pays for $|H|$ because $k\ge p$. When $p\le\rho k$ the positive space length exceeds $.1n$ and conditional two-flag replacement is valid. The uniform binomial test with $y_0=(1-\rho)/(2\rho)$ uses the extra base $[27^2 y_0(1+y_0)]^\sigma$, not monotonicity in a small modulus. The exponent in the unperturbed bound uses $k>.6n$ here because the original pair survived transfer. Otherwise $p>.495n$ and $p-b>.095n$, with $b=n-k<.4n$. The absolute sieve replacement must be averaged over $H$ in this latter case. With $A'=Y/H$, the lengths $n-p,b$ exceed $.136n$ and the free space has dimension $p-b$, so the transfer sieve applies after averaging. Dropping $(B,C)=1$ costs at most $\omega(C)q^{-z}$ before the nested sums. The entropy test is monotone in its first argument on $[.6,j/n]$ here; below $.6$ the crude binomial test suffices. For the nested costs, marking a prime gives the bound $O_q((j/z)^3/j)$ for the rough squarefree mean of $3^{\omega(C)}$. The two unused lengths cost $O_q((1+n/z)^2)$ by summing rough means, including the degree-zero mass. These facts give the claimed $O_q(E_\delta\delta^{-2}z^{-4})$ sieve loss.

For large missing rough length $l=j-\gamma$ the signed mean conditioned on $G,B$ differs from $u_l$ by $O_q(nq^{-z})$ by the prime union bound. The remaining absolute mass is $O_q((1+n/z)z^{-4})$: at $p\le n/2$ use the $k-p>.1n$ conditional sieve, and at $p>n/2$ use the $p-b>.1n$ four-factor determinant sieve and sum the extra rough cofactor mass. On $vz\le l<(v+1)z$ the sum of the factorial main bounds is $\le1/v!$. Hence I obtain the same fixed-order window $0\le j-\gamma<\lceil10\log(1/\delta)\rceil z$ with the additional smaller-degree tests in that note. One takes the limsup in $n$ **first**. The error $q^{-z/2+o_q(n)}$ stated there gives no varying-cutoff conclusion on its own. That window is indexed by the rough part of the denominator with all the small parts recombined. This is different from truncating total $g$ after sorting the grouped lengths, and both approaches leave the full denominator.

## 4. The absolute-bin obstruction

At $25\mid n$, $r=.68n,\ s=.72n,\ u=.28n$, with no small sieve divisors, restrict the short variable to primes. The prime energy formula of signed-denominators §1 gives $S_2=q^{2r-u+o(n)}$ after summing over prime moduli and nonzero numerators. For $S_4$ the normalized complete fourth moment of the reciprocal sum introduces $q^{r-4u}$. Equality of the two sums of reciprocals in the rational function field costs $q^{2u+o(n)}$ quadruples: fix the first pair with sum $a/b\ne0$ in odd characteristic, then $(aB_3-b)(aB_4-b)=b^2$. Polynomial divisors, including powers and unit choices, cost $q^{o(n)}$. Other quadruples require a prime factor of degree $r$ of a nonzero polynomial of degree $\le3u$, hence $O(1)$ choices. This gives $S_4\le q^{2r-2u+o(n)}+O(q^r)$, unchanged by the small $q^{-r}$ correction. Hölder implies $S_1\ge S_2^{3/2}/S_4^{1/2}\ge q^{2r-u/2-o(n)}$ since $r>2u$.

There are at most $q^s$ bins. Squaring the mass with **absolute values inside each bin** and averaging the short variable therefore costs at least $q^{-2r-s}S_1^2\ge q^{.36n-o(n)}$. I agree with the signed audit. This does not give a lower bound on the signed correlation. In particular it matters that the monic phases be retained and that frequencies be recombined before norm estimates. The endpoint has no missing-factor gain in either version.

## 5. Reproduction

The program checks_extra.py checks joint Euler coefficients, the overlap and shared-factor examples, and the two-gcd partition in exact third-root coordinates. Its $4,4,1$ example has 5,592 nonzero modes per sign with a factor of $JL$ still dividing $w$. Discarding such modes would be an unsupported restriction. These are algebra tests with small fields and enlarged auxiliary scales. They establish no asymptotic. The external dependency list records hashes of separately frozen inputs.
