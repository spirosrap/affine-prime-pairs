> **Research draft · UNVERIFIED.** [Scope and assumptions](../README.md) · [Original hashes and edits](../SOURCES.tsv) · [Reproduction](../CHECKS.md). Line numbers and digest references refer to the original records.

# Removing short divisor weights from the large centered terms

Local continuation, 16 December 2026. Candidate proofs for audit, with a finite test suite. The [centered snapshot](dispersion.md), abbreviated SD, is unchanged. This continuation uses its (2), (9)–(13). The complete norm result below uses elementary estimates. The additional scalar result uses the published progression input as evaluated in the earlier [frozen base §2](frozen-base.md). The full asymptotic is still open in this work.

## 1. A complementary switch that cancels the center

Fix $q=729$, $\mathcal M_d$ the monics of degree $d$ over $\mathbb F_q$, norm $|D|=q^{\deg D}$. Take $n=s+u,\ .599n<r\le s<.884n,\ 0\le g\le r$, $\varepsilon=\pm1$, and $n$ sufficiently large. Write $\lambda=\log_q n$. For $E\in\mathcal M_e$ with $0\le e<60\lambda$, put $v=u-e$, $P\in\mathcal M_s$, $F\in\mathcal M_v$, $X=EFP-\varepsilon$. Use uniform monic averages. For a function $b$ on $\mathcal M_t$ put
\[
 \mathcal D_{t,E}(b;P)=\sum_{\substack{H\in\mathcal M_t\\(H,E)=1}}b(H)
 \left(\mathbb E_F\mathbf1_{H\mid X}
 -q^{-t}\mathbf1_{(H,P)=1}\right).
\]
There is **no** implicit squarefree restriction in this operator. For SD (9) it was imposed by the weight.

Take $.501n\le t\le g$ and a divisor weight $b(H)=\sum_{D\mid H,\ \deg D\le t-.5005n} b_D$, $\max |b_D|\le q^{o_q(n)}$ uniformly in the family. No multiplicativity is needed. Then
\[
 \|\mathcal D_{t,E}(b;P)\|_{2,P}\ll_q q^{-.0004n}. \tag{14}
\]
The threshold in $n$ also depends on the uniform subexponential envelope. All constants below permit the fixed numerical cutoffs. Write $a=n-t$. In the hit put $A=X/H$ of degree $a$. A selected $D\mid H$ means $AD\mid X$, including any repeated factors. The hit forces $(AD,E)=1$. Group the products $AD$ of degree $a+d\le .4995n$, $d=\deg D$. Each has weight at most $\tau(AD)\max|b_D|=q^{o_q(n)}$ by the uniform divisor bound. Apply SD (2) with the modulus $AD$, length $v$, class $\varepsilon/E\bmod AD$ and the same monic translate $P=T^s+p$. The exponent $a+d-(s+v)/2$ is at most $-.0005n+e/2$, and $\min(v,s-v)>.11n$ eventually. The coefficient phases are $\mathbf e(AT^s/G)$ in the Fourier notation of SD, with the numerator there unrelated to the complementary monic $A$ here.

Define $p_m(Y)=q^{-m}\#\{I\in\mathcal M_m:(I,Y)=1\}$. After (2) the difference of main terms is exactly
\[
 \sum_{d}\sum_{\substack{D\in\mathcal M_d\\(D,PE)=1}}
 \frac{b_D}{|D|}\left[p_{a}(PE)-p_{t-d}(PE)\right]. \tag{15}
\]
The first $p$ comes from $A$, the second from the complete center with $H=DI$. In particular even the **first** one excludes primes of $E$. Each $p_m(Y)=\phi(Y)/|Y|+O(\tau(Y)q^{-m})$ by inclusion-exclusion, and both lengths exceed $.115n$. The sum of absolute coefficients per length after division by $|D|$ is at most the envelope. This proves (14) after the polynomial costs. No equality of the two finite-length densities was assumed.

The complementary switch also gives a test for failure of this approach. For $t=.68n$ and $e=0$, the dispersion exponent on a selected factor $D$ of degree $.18n$ is zero, and for $.19n$ it is positive. Calling the whole Möbius weight a short divisor expansion without controlling this tail would invalidate (14).

## 2. A balanced factorization for the actual grouped coefficients

Here use choice B of the [signed budget](audit-and-budget.md). The integer $z=\max(2,\lceil\log_q\log n\rceil)$ has small primorial $\Pi=\prod_{\deg p<z}p$ of degree $O_q(\log n)$. Allow arbitrary $|\theta|\le1$ on divisors of $\Pi$, depending on the degree group but fixed independently of $P,F$. The actual short weight is $\alpha_Q=\mu(Q)\theta((Q,\Pi))$, where parentheses denote the monic gcd. This equals the earlier small-part selector on squarefrees. For nonsquarefree inputs use the gcd with $\Pi$ even in the separated terms below.

For $.501n\le t\le g$ define $U_t=\lfloor(t-.501n)/2\rfloor$ and
\[
 M_t(H)=-\sum_{\substack{D_1D_2\mid H\\\deg D_i\le U_t}}\mu(D_1)\mu(D_2),
\quad
 R_t(H)=\sum_{\substack{D_1D_2\mid H\\\deg D_i>U_t}}\mu(D_1)\mu(D_2).
\]
These use ordered factors and allow the remaining factor of $H$ to be 1. Here $R_t$ is local notation for a convolution, distinct from the rough flag $R_z$ of SD. Then $\mu(H)=M_t(H)+R_t(H)$ on **every** monic of degree $t$. In fact with $\mu_{\rm lo}$ supported in degrees $\le U_t$, $\mu_{\rm hi}=\mu-\mu_{\rm lo}$, one has
$\mu_{\rm hi}*\mu_{\rm hi}*1=\mu-2\mu_{\rm lo}+\mu_{\rm lo}*\mu_{\rm lo}*1$ by $\mu*1$ being the convolution identity. At $t>U_t$ the middle term vanishes. The sign of $M_t$ matters.

For fixed $t,E,g$ and a function $b$ on degree $t$ define
\[
 W_{t,E}[b]{}(H)=
 q^{-(r-t)}\mu(E)b(H)
 \sum_{\substack{J\in\mathcal M_{g-t},\,L\in\mathcal M_{r-g}\\
             JL\ {\rm squarefree},\ E\mid JL,\ (H,JL)=1}}
    \mu(L)\theta((HJL,\Pi)). \tag{16}
\]
Then $W_{t,E}[\mu]$ is exactly $w_{H,E}$ in SD (9), since $\mu(J)^2=1$ on support. In particular the factor $\mu(E)$ in (16) is in addition to $1/|E|$ outside the operator. There is **no** $H$-squarefree condition in (16). It would be unjustified to retain such a condition by default when applying (14) to $M_t$.

**Claim for the complete norm.** In the retained SD sum (11), replace $\mu$ inside (16) by $R_t$ at every $t\ge .501n$, leaving the lower $t$ alone. Call the resulting function $L_g^{\rm bal}(P)$. Thus it sums $|E|^{-1}\mathcal D_{t,E}(W_{t,E}[b];P)$ over exactly $0\le e<60\lambda$, $E\in\mathcal M_e$ and $n/2-100\lambda<t\le g$, $b=\mu$ below $.501n$ and $R_t$ otherwise. Then
\[
 \|L_{g,\alpha}^{\rm rem}-L_g^{\rm bal}\|_{2,P}\ll_q q^{-.00005n},\qquad
 \mathcal C_g=\|L_g^{\rm bal}\|_{2,P}^2+O_q(n^{-17}) \tag{17}
\]
where the second formula uses $g=r-o(n)$ in the retained range and $\mathcal C_g$ of SD (13) with gcd degree $<\lceil50\lambda\rceil$. No claim is made about individual gcd classes in (17).

**Proof.** We must bound (16) on $M_t$. For fixed $J,L$ expand $(H,JL)=1$ by $\sum_{I\mid JL,\ I\mid H}\mu(I)$. For $\deg I>.0001n$ sum first over $J,L$ for a fixed $H$ and a fixed $I\mid H$. The normalized proportion with $I\mid JL$ is at most $\tau(I)/|I|$, by assigning its primes to $J,L$. Discard $E\mid JL$ for this upper bound. Thus the aggregate error in the weight is $\le q^{-.0001n+o_q(n)}$, since $\tau(H)$ and $|M_t(H)|\le\tau(H)^2$ are uniformly subexponential. In the operator the total absolute hit plus center at fixed $P$ is bounded by $1+\mathbb E_F\tau(X)=q^{o_q(n)}$. This pays for the high-$I$ error without a per-$J,L$ uniform estimate.

For the remaining $I$, freeze $J,L$. Expand the bounded function of $(HJL,\Pi)$ over divisors $K\mid\Pi$ testing $K\mid H$. This is ordinary Möbius inversion on the divisors of $\Pi$, applied to $D\mapsto\theta((DJL,\Pi))$. Its coefficients have size $\le\tau(\Pi)$. The product with $I\mid H$ and $D_1D_2\mid H$ requires only
\[
 [I,K,D_1D_2]\mid H,\qquad
 \deg[I,K,D_1D_2]\le .0001n+O_q(\log n)+t-.501n\le t-.5005n
\]
eventually, with brackets for lcm. The weight at a given lcm is $q^{o_q(n)}$ since all four divisors divide the lcm and the coefficients are subexponential. This includes overlap of small primes. Apply (14) at fixed $J,L$ and average, with $q^{-(r-t)}$ paying for all choices. Summing $|E|^{-1}$ costs 1 per degree and there are polynomially many lengths. The two errors prove the first assertion of (17). SD §§4–6 bound the complete norm by $O_q(n)$ and supply (12)–(13), proving the second.

At $r=g=.68n$ and $t=g$, the high term now requires two signed factors of $H$ of degree strictly larger than $\lfloor.0895n\rfloor$. The identity moves the prime contribution into the canceled short model together with compensating composite contributions. **It gives no estimate for the prime restriction by itself.** The terms $M_t$ and $R_t$ can also be individually nonzero on inputs where $\mu(H)=0$. There is no inference that the signed prime and composite norms add.


### Extension of (17) to choice A

Use $\Pi$ formally, possibly huge, with $z=\lceil n^{4/5}\rceil$. Keep $K\mid\Pi$ in the selector inversion only through degree $\sigma n$, $\sigma=10^{-6}$. Each coefficient is bounded by $\tau(K)$ by Möbius inversion on the divisors of **$K$**, so the retained coefficients and the lcm argument are still uniform. The high-$I$ argument precedes the inversion. The omitted terms at $H$ require the existence of a divisor supported on primes below $z$ of degree $>\sigma n$. Call this property bad. On each $\mathcal M_m$, $m\le n$, its probability is
\[
 \le R^{-\sigma n}\mathcal M_z(R),\qquad
 \mathcal M_z(R)=\prod_{\deg p<z}(1-(R/q)^{\deg p})^{-1},
\quad R=e^{1/z}.
\]
Indeed sum the divisibility probabilities and tilt. The product is $O_q(z)$ by the prime count and $\sum_{d<z}(e^{d/z}-1)/d=O(1)$. Thus this probability is $O_{q,B_0}(n^{-B_0})$ for each fixed $B_0>0$.

In the weight, $M_t$, the $I$ sum, and the omitted $K$ sum together cost at most $\tau(H)^5$ on bad inputs only. For uniform $H$ every fixed moment of $\tau$ is polynomial in $n$, by the prime-exponent inequality $\tau^k\le d_{2^k}$ with $d_j$ the ordered $j$-fold divisor count. This follows by the ratio comparison in SD §6 with $k$ replacing 5. Consequently the center costs faster than any power by Cauchy. For the hit use that $H\mid X$ and bad $H$ imply bad $X$. Summing in $H$ costs at most $\tau(X)^6\mathbf1_{\rm bad}(X)$. Under uniform $P,F$ and fixed $E$ the law of $X$ has density at most $q^e\tau(X+\varepsilon)$ with respect to uniform degree $n$, by counting factorizations of $(X+\varepsilon)/E$. Jensen and Hölder bound the squared norm by
\[
 q^e(\mathbb E_n\tau^{48})^{1/4}(\mathbb E_n\tau^4)^{1/4}
       \Pr_n({\rm bad})^{1/2}
\]
using translation on monics for the second moment factor. This is faster than any fixed negative power even with $q^e\le n^{60}$. All other costs are polynomial. Thus (17) holds for A with the first error replaced by $O_{q,B_0}(n^{-B_0})$ for every fixed $B_0>0$, and the second error unchanged. This handles the unsieved repeated factors by a moment argument. A bare $q^{o(n)}$ bound multiplying the smooth tail would not suffice.

## 3. Use the longer sign before taking a norm

I checked the [centered-correlation addendum](../reviews/centered.md). I obtain the same scalar removal through $t\le\rho s$, $\rho=16501/20000$, in both regimes. A second progression using the free variable $F$ extends the **union** of the two tests.

For clarity, let $|\alpha|\le1$ be arbitrary on squarefree $Q$ and vanish otherwise. Let $\beta(P)=\mu(P)\chi((P,\Pi))$, $|\chi|\le1$ with no dependence on $H,E,F,Q$ or $P$ beyond the small part. Use either A or B. With $e<60\lambda$, all terms of SD (9) at
\[
 t\le T(s):=\max(.6n,\rho s) \tag{18}
\]
contribute $O_{q,B_0}(n^{-B_0})$ to the scalar $\mathbb E_P\beta(P)L_{g,\alpha}(P)$ for each fixed $B_0>0$. This holds also with an arbitrary subset of these **lengths** kept. It is not a deletion theorem for the unpaired norm. All $t$ are integers and both equalities are covered. At $s=.72n$, $\rho s=.594036n$ and (18) gives $.6n$.

**The input.** I use [Sawin, Theorem 1.7](https://arxiv.org/pdf/2102.09730v2#page=5) in the form of frozen base (2) and transfer (1). For a squarefree degree-$t$ modulus with $2\le t\le N\le n$, unit class, $0\le i\le N$, the sum of $b_i(Y)=\sum_{P'\mid Y,\ \deg P'=i}\mu(P')$ on $\mathcal M_N$ in that class differs from its unit mean per class by at most
\[
 O_q((n+1)^2)\binom{t}{N-i}\binom{N+t}{N-t}27^{N-t}. \tag{19}
\]
The mean itself is at most $q^{N-i-t+o_q(n)}$ by the inverse zeta series with primes of the modulus omitted. The indicated representation and repeated roots in $Y$ are checked in the base. This estimate is used on the original squarefree **$H$**, before any balanced replacement. No use is made of a prime power modulus version of (19).

**Convolution and loss.** Extend $\beta$ by the same rule on all monics. For $\psi=1*\beta$ one has $\beta=\mu*\psi$, $|\psi(V)|\le\tau(V)$ and $\psi(V)$ is supported on primes below $z$, in the sense that every prime of $V$ must have degree below $z$. For a large prime dividing $V$, pair divisors with or without one copy, higher exponents giving zero in $\beta$. For $\ell=\deg V>\sigma n$ the total absolute weight on $P$ is bounded by $\tau(P)^2\mathbf1_{\rm bad}(P)$. The preceding moment argument makes its norm smaller than any fixed negative power, using $R=e^{1/z}$ also in B. For each $t$ the absolute sum of the centered kernels at fixed $E$ restricted to squarefree $H$ costs $O_q(n^8)$ in norm by SD §5. SD (10) pays the $E$ sum, so Cauchy suffices. This also checks the auditor's treatment of the long convolution tail.

**Test $t\le\rho s$.** For $\ell\le\sigma n$ put $P=VP'$ with $P'$ monic of degree $s-\ell$. For each fixed $F$, the hit requires $(EFV,H)=1$, then $P'$ lies in a unit class modulo $H$. The center requires $(V,H)=1$ and $(P',H)=1$ even if $F$ is a nonunit. At $t=0$ the centered kernel vanishes for $e\le u$. At $t=1$ every nonprincipal character has vanishing positive-degree monic sums, hence inverse series 1 and zero discrepancy for the Möbius sign. Otherwise use (19) with $N=i=s-\ell>t$. Both principal and center terms cost $q^{-\ell}q^{-(s-\ell)+o_q(n)}$ per $V$ after the $q^t$ count of $H$. The discrepancy costs, apart from polynomial factors,
\[
 q^{-\ell}\binom{s-\ell+t}{s-\ell-t}27^{-(s-\ell-t)}
 \le q^{-\ell}[(1+y)^{1+\rho}(27y)^{-(1-\rho)}]^s
   (27y/(1+y))^\ell,\qquad y=(1-\rho)/(2\rho).
\]
The inequality follows by the binomial test and $27y(1+y)>1$. At $s>.599n$ even charging $27^{\sigma n}$ saves more than $1/200000$ in the base-$q$ exponent. This part agrees with the auditor. Neither the average over $F$ nor its monic leading term costs a count of $q^v$.

**Additional test $t\le .6n$.** It is enough to consider the residual $t>\rho s$, so $t>2$ for large $n$. Now sum over $F$ **and** $P'$ inside the class. Set
\[
 N=n-e-\ell,\qquad i=s-\ell,\qquad N-i=u-e=v .
\]
The hit requires $(EV,H)=1$, then $Y=FP'$ is in the unit class $\varepsilon/(EV)\bmod H$. Its weight is precisely $b_i(Y)$ including all repeated factors. In particular the condition on $F$ is enforced by the unit class. No restriction $(E,V)=1$ is imposed. Always $N>t$ for large $n$. The normalization is $q^{-s-v}=q^{-\ell}q^{-N}$, before summing $V$, after which each $V$ has factor $\psi(V)$. After $q^t$ choices of modulus the main and center estimates are as above. The discrepancy from (19) is bounded up to a polynomial by
\[
 q^{-\ell}2^t\binom{N+t}{N-t}27^{-(N-t)}
 \le q^{-\ell}\left(2^{.6}(4/3)^{1.6}9^{-.4}\right)^n
     (27/4)^{e+\ell}.
\]
Indeed use binomial parameter $1/3$ so the test increases with $t$. The bracket saves $>.00041$ in base $q$ per $n$, and $e<60\lambda,\ell\le\sigma n$ leave strict slack. For either test the remaining sum $\sum_{\ell\le\sigma n}q^{-\ell}\sum_{V\in\mathcal M_\ell}|\psi(V)|=O(n^2)$, the $E$ sum uses SD (10), and there are $O(n)$ lengths $t$. This proves (18). The logarithmic loss in $e$ only multiplies the second estimate by a polynomial.


## 4. What the review permits

I read [the dispersion review](../reviews/dispersion.md) at SHA-256 3283812ebafe162b42e84b364c39d25d192dc82da88ffdbcff8cb3004b0d12c5. The inventory, captured seven-entry manifest, all 15 provenance files and both test outputs checked again from the captured tree. I get the same scope and the following safeguards.

* SD (2) uses the whole weighted modulus sum with $1/|D|$ and the translated character. Small-denominator energy after the divisor average costs at most $4(t+1)^7q^{2(g-v)}$. The square root and at most $s+1$ degrees cost at most $2(s+1)^{9/2}$ before the rank saving, within the stated $2(s+1)^6$. Only primes outside the reduced denominator are expanded in the unit restriction. A modulus of degree exactly $v$ has zero centered kernel. At $2t=s+v$ the estimate supplies no decay. In the separate conditional CRT calculation it is the **lcm** degree that cannot exceed $s$.
* In SD (3), $AJ$ can have overlap. Its degree $<.401001n$ and $u>.116n$ leave the two stated margins. In SD (4), the prefix weight comes from complement pairing, and the tilt exponent 2 beats $2\log 2$. The result controls an average over $B$. At $g=r$, (6) needs prime support and (7) needs *all* moduli in the sum to be rough squarefrees. With a positive small-part degree the latter fails. With zero small part on both sides and choice A the bound from (7) and Cauchy is $O_q(n^{-3/5} n^{-2/5})=O_q(n^{-1})$ per group, insufficient against $O_f(n^4)$ degree and weight costs.
* SD (9)–(12) hold for arbitrary bounded squarefree-supported short coefficients. The hit factor is $1/|E|$ times $w_{H,E}$. The center persists when $e>u$. At the two discarded equalities the errors are bounded respectively by $O_q(n^{-51}\log n)$ and $O_q(n^{-63})$ in norm. The $O_q(n)$ estimate before squaring then allows SD (13) via the $G$-mask. This is the norm to which (17) applies. The addendum's $t\le\rho s$ test (its variable is the centered degree, here $t$) and (18) apply only against $\beta$, **before** an unpaired Cauchy estimate. Even if (17) is used, apply (18) to the original $\mu$ weights first when discarding those lengths. The order avoids using (19) on the nonsquarefree support introduced by the balanced replacement.
* To check the centered addendum's **new** mask, let $V_H$ be the terms at $H$ after (18), still on the original squarefree support. Fix $t,E$ and a common divisor $D$ of degree $c$. Summing absolute kernels over $D\mid H$ costs at most $q^{-c}+\mathbb E_F\tau(X)\mathbf1_{D\mid X}$. Conditional on $P$ the event costs $\le q^{-\min(c,u-e)}$. Cauchy, followed by summing over $D$ with counting measure and $P$ with probability measure, bounds the squared norm by $2q^{-c}+2q^{-\min(c,u-e)}\mathbb E_{P,F}\tau(X)^3$. The density bound used above and Hölder give $\mathbb E_{P,F}\tau(X)^3\le q^e\binom{n+15}{15}$. Minkowski over $E$ costs $\sum_e(e+1)q^{-e/2}=O_q(1)$ by SD (10), and the $t$ sum costs at most $n+1$ before squaring. At $c\ge\lceil36\lambda\rceil$ also $u-e\ge36\lambda$ eventually, hence total cost $O_q(n^{18-36})$ including all $c$ and cross lengths. The same proof applies to the auditor's larger range $t>\rho s$. This concerns $H$, with all the relevant $E$ summed. The old logarithmic mask involved $G$. These masks are not interchangeable.

Thus the original weighted scalar may use the high range $t>T(s)$ in (16) with $b=R_t$, at error $O_q(n^{-50})$ per group including the SD exclusion tail. In that range the two marked factors in $R_t$ both have degree $>.0495n$ up to the integer convention (in fact $> (t-.501n)/2$). A new high-part norm after this scalar cut can be compared to its balanced version by §2, applied on just the high lengths. It cannot be equated to the original complete norm by this argument.

## 5. A shorter sufficient coprime correlation with degree averaging

There is a simpler route to a signed coprime test if we recombine **before** Cauchy. This section uses the full smooth identity with no intersection of projection masks. It avoids multiplicative losses from the number of sieve groups, reduced degrees and short-side marked degrees. In particular the rate on a *differently normalized, degree-summed* average below is different.

Use the fixed smooth $f(x)=(x-.73)w(x)$ in frozen base §4, supported in $[.599,.864]$ with zero endpoint values and $w=1$ on $[.6,.863]$. Write $I_n=\{i:.599n<i<.864n\}$, $f_i=f(i/n)$, and
\[
 h(X)=\sum_{r\in I_n} f_r\!\!\sum_{\substack{H\mid X\\\deg H=r}}\mu(H),\qquad
 h_{\rm bal}(X)=\sum_{r\in I_n} f_r\!\!\sum_{\substack{H\mid X\\\deg H=r}}R_r(H).
\]
All $X$ below are monic of degree $n$. For any $s\in I_n$ put $u=n-s$, and $\mathcal A_s h(P)=\mathbb E_{B\in\mathcal M_u}h(BP-1)$, $P\in\mathcal M_s$. Then
\[
 \|\mathcal A_s(h-h_{\rm bal})\|_2\ll_{q,f}q^{-.0003n}. \tag{20}
\]
**Proof.** The relevant case of (14) is $E=1,t=r$. It does not need $r\le s$ here. In fact in that proof the auxiliary modulus has degree $\le .4995n<s$ for any $s\in I_n$, $a=n-r>.136n$ and $u>.136n$. Thus one may also take $r>s$. Apply it to $M_r$, supported as a divisor expansion through degree $2U_r\le r-.501n$. Its coefficients are bounded by $\tau$ of the selected product. It remains to bound its center, now with no selector. For each $P$, that center equals
\[
 -\left(\frac{\phi(P)}{|P|}\right)
 \left(\sum_{\substack{\deg D\le U_r\\(D,P)=1}}\frac{\mu(D)}{|D|}\right)^2
 + O_q(q^{-.501n+o_q(n)}).
\]
Indeed the remaining degree in $H$ is at least $.501n$ and inclusion-exclusion estimates the unit density. The sum in parentheses is exactly $q^{-U_r}[X^{U_r}]\prod_{p\mid P}(1-X^{\deg p})^{-1}$ by telescoping the factor $1-qX$. By stars and bars this is $q^{-U_r+o_q(n)}$ uniformly, since $\omega(P)=o_q(n)$ and $U_r>.049n-1$. This proves (20) after the length sum. The proof is identical for the translate $BP+1$.

Let $\Delta_n=n^2q^{-n}N_n-\prod_p(1-(|p|-1)^{-2})$ for the count of all monic $F,F+1$ irreducible. From the prior smooth identity, expanding the second $h$ by divisors first, one gets
\[
 \begin{split}
 \Delta_n&=n^2\sum_{s\in I_n} f_s\,\mathbb E_{P\in\mathcal M_s}
              \mu(P)\mathcal A_s h_{\rm bal}(P)+O_{q,f}(q^{-n/200000})\\
 &= n^2\mathbb E_{X\in\mathcal M_n} h_{\rm bal}(X)h_{\rm bal}(X+1)
           +O_{q,f}(q^{-n/200000}). \tag{21}
 \end{split}
\]
The second equality follows by applying the opposite-sign version of (20) to the other side against $R_r(H)$, whose norm is polynomial by $|R_r(H)|\le\tau(H)^2$. These reductions use the smooth base (6) as the sole outside prime-pair input. No rough sieve, new geometric claim or unproved independence is used in (20). In particular products of many small factors can be present. Neither $R_r$ nor $h_{\rm bal}$ is claimed to be a prime indicator.

**Squared test.** Put $\mathcal K_s(w)=\|\mathcal A_s h_w\|_2^2$ where $h_w$ uses $w_r(H)=\mu(H)$ or $R_r(H)$ throughout. Then
\[
 \left|n^2\sum_s f_s\,\mathbb E_P\mu(P)\mathcal A_s h_w(P)\right|
 \le n^2\left(\sum_s |f_s|^2\right)^{1/2}\left(\sum_s\mathcal K_s(w)\right)^{1/2}.
\]
Thus $\sum_s \mathcal K_s(w)=o_{q,f}(n^{-5})$ is sufficient in either version. By (20) the two sums differ exponentially little, since each norm is polynomial by Jensen, $|h_w(X)|\ll_f\tau(X)^3$ and the density of $BP-1$ is $\tau_u(X+1)$. This target keeps all $r,r'$ cross terms, including their signs. It is stronger than what is needed of the final scalar.

**Removing common factors in this specific test.** On expanding the square with $B,B'$ independent, put $X=BP-1,\ X'=B'P-1$. The marked divisors are $H\mid X,H'\mid X'$ in $I_n$. For fixed $D\in\mathcal M_c$, the absolute sum on one side over $D\mid H$ costs at most
\[
 \|f\|_\infty\mathbb E_B\tau(X)^k\mathbf1_{D\mid X},\qquad
 k=1\ \text{for }\mu,\quad k=3\ \text{for }R .
\]
The sum over marked lengths is already included. Square using conditional Cauchy and $\Pr_B(D\mid X)\le q^{-\min(c,u)}$. Sum in $D$ to bound the exact-gcd cost at length $c$ by
\[
 \|f\|_\infty^2 q^{-\min(c,u)}
 \mathbb E_{B,P}\tau(X)^{2k+1}
 \le \|f\|_\infty^2 q^{-\min(c,u)}
      \binom{n+2^{2k+2}-1}{2^{2k+2}-1}.
\]
The last inequality uses translation and Hölder with the extra divisor count for the product law. Hence at $c\ge c_w=\lceil C_w\lambda\rceil$, $C_\mu=32,C_R=272$, the total absolute cost is $O_{q,f}(n^{-16})$ per $s$ in both cases. The equality belongs to the discarded part and $u>c_w$ eventually. This is a fresh bound after summing lengths, with no reference to earlier masks.


### A coprime test after exact extraction

For $c<c_w$ write $D=(H,H')$, $H=DK$, $H'=DK'$. The condition is $(K,K')=1$ and there is no general coprimality of $K$ with $D$. For each $D\in\mathcal M_c$ and unit $p_0\bmod D$ take representatives $p_0,b_0$ of degree $<c$ with $p_0 b_0\equiv1\bmod D$, using 0 for both when $D=1$. Use independent uniform $V\in\mathcal M_{s-c}$ and $F,F'\in\mathcal M_{u-c}$. Put
\[
 Z_D(F,V)=(p_0b_0-1)/D+b_0 V+p_0 F+DFV .
\]
This is monic of degree $n-c$. Let
\[
 \mathcal J_s(w;D,p_0)=
 \mathbb E_{V,F,F'}\!
 \sum_{\substack{K\mid Z_D(F,V),\ K'\mid Z_D(F',V)\\(K,K')=1\\
               r=c+\deg K,\ r'=c+\deg K'\ \in I_n}}
 f_r\overline{f_{r'}}\,w_r(DK)\overline{w_{r'}(DK')},
 \qquad r,r'\in I_n .
\]
Both marked degrees are required to belong to $I_n$. Write $\mathbb E_{p_0}^{\rm all}$ for the $q^{-c}$-normalized sum over the **units**, so that its mass is $\phi(D)/|D|$. Then
\[
 \mathcal K_s(w)=\sum_{0\le c<c_w} q^{-c}
    \mathbb E_{D\in\mathcal M_c}\mathbb E_{p_0}^{\rm all}\mathcal J_s(w;D,p_0)
    +O_{q,f}(n^{-16}). \tag{22}
\]
Indeed the exact common divisor forces $P$ unit modulo $D$, $B,B'\equiv b_0\bmod D$. Then $P=p_0+DV,\ B=b_0+DF,\ B'=b_0+DF'$. The two independent forced residues cost $q^{-2c}$, and the sum over $D$ restores one $q^c$. There is no extra probability for $K,K'$ as these are actual divisor sums. If $F=F'$ the coprime sum vanishes eventually because $r+r'-2c>n-c$ and the two divisors are of the same polynomial. This retains all original polynomial identities. Eliminating $P$ by cross multiplication alone need not retain them.

The right side of (22) summed over $s$, excluding the error, being $o_{q,f}(n^{-5})$ would suffice. For instance a uniform upper bound $o_{q,f}(n^{-6})$ on each real $\mathcal J_s$ suffices by $\sum_c q^{-c}=O_q(1)$. Individual bounds are stronger than needed. This rate applies to the **length-summed** expression with its weights and shifted residue classes, not to the original fixed-$g$ target. Even the $D=1$ test is unproved for the full signs.

## 6. Cancellation with an exact coprimality mask

Here is a further unconditional estimate for a signed component of the surviving sum. It does not follow formally from an unmasked norm bound. For any $r,s\in I_n$, one can impose the entire restriction $(H,H')=1$ inside the **short model** in (20), in the following precise averaged form. Let $B'$ be a second independent uniform monic of degree $u$, $X'=B'P-1$. Allow coefficients $b_{H'}(P,B')$ of modulus $\le q^{o_q(n)}$ uniformly, supported on $H'\mid X'$, and let $\gamma(D)$ be any scalar function of the monic gcd, $|\gamma|\le1$. Then
\[
 \left|\mathbb E_{P,B,B'}\sum_{\substack{H\mid BP-1\\\deg H=r}}
       \sum_{H'\mid X'} M_r(H)b_{H'}(P,B')\gamma((H,H'))\right|
       \ll_q q^{-.00008n}. \tag{23}
\]
Dependence on the given uniform envelope in the threshold for $n$ is understood. The other-side coefficient is arbitrary as stated but cannot use $B$. In particular it can select prime hits, the actual sign, or the balanced model. A mask depending on both divisors in an arbitrary way is not asserted.

**Small common divisors.** For each monic $D$ with $d=\deg D\le .0001n$ I claim
\[
 \left\|\mathbb E_B\sum_{H\mid BP-1,\ \deg H=r}
 M_r(H)\mathbf1_{D\mid H}\right\|_{2,P}\ll_q q^{-.0004n}. \tag{24}
\]
The divisor expansion uses $[D,D_1D_2]$, of degree at most $d+2U_r\le r-.5009n$, coefficients bounded by $\tau$ of the lcm squared. Thus (14) applies as in (20). For the **center**, separate the parts $D_i=d_i Y_i$ supported on primes dividing $D$ and away from $D$, respectively. Nonzero weights force $d_i\mid\operatorname{rad}D$, $(Y_i,D)=1$. Then
$[D,D_1D_2]=[D,d_1d_2]Y_1Y_2$, even with $(Y_1,Y_2)\ne1$. If $(D,P)>1$ the center vanishes. Otherwise approximate the unit proportion of the leftover factor by $\phi(P)/|P|$ at total cost $q^{-.5009n+o_q(n)}$, using the same inclusion-exclusion, or the harmonic lcm bound $\sum_{\deg L\le r-.5009n}\tau(L)^2/|L|=O(n^4)$. For fixed $d_1,d_2$, the two independent signed sums are
\[
 \sum_{\substack{\deg Y_i\le U_r-\deg d_i\\(Y_i,PD)=1}}\mu(Y_i)/|Y_i|.
\]
Each has modulus at most $q^{-U_r+d+o_q(n)}$ by telescoping as in (20). The common weight $\mu(d_1)\mu(d_2)/|[D,d_1d_2]|$ has modulus at most one, and at most $\tau(D)^2$ choices occur. This proves (24).

Use $\gamma((H,H'))=\sum_{D\mid H,\ D\mid H'}(\mu*\gamma)(D)$ with coefficients of modulus at most $\tau(D)$. For small $D$ sum over $H'$ first on the second side. This costs at most $q^{o_q(n)}$ uniformly by the divisor bound. Conditional independence of $B,B'$ given $P$ and (24) suffice after summing over at most $O_q(q^{.0001n})$ such $D$. We are not fixing a $P$-dependent $D$ inside (24).

**Large common divisors.** For each fixed $P,B$ any such divisor must divide $X=BP-1$. For every $D\mid X$ of degree $>.0001n$, $\Pr_{B'}(D\mid X')\le q^{-\min(\deg D,u)}\le q^{-.0001n}$. There are at most $\tau(X)$ choices. All divisor counts and model weights are uniformly subexponential. Hence the large-$D$ terms cost $q^{-.0001n+o_q(n)}$ even in absolute value. This proves (23).

**Consequences for the coprime terms.** Use $\gamma(D)=\mathbf1_{D=1}$ or a fixed exact gcd indicator. In the corresponding *unconditional monic average*, replacing $\mu$ by $R_r$ on either or both sides costs $O_q(q^{-.00008n})$ per fixed first length, with any uniformly subexponential coefficients on the other side as in (23). Polynomial length sums can use $O_{q,f}(q^{-.00007n})$. This works separately on the actual coprime contribution of (22) at $D=1$. It does not condition on a prescribed residue $p_0$ after extraction. Equation (23) estimates a signed component which already contains the full prime-on-one-side term because $M_r(H)=-1$ for a prime $H$. It pairs this with specific composite contributions. When $H$ has a prime of degree $>r-U_r$, the remaining degree is $<U_r$, so two disjoint factors each of degree $>U_r$ cannot occur and $R_r(H)=0$. Removing that subfamily without the compensating composite weights would not be justified.

## 7. Independent package check, variance and a surviving obstruction


For the latter, the reassembly $a_H(B)=\sum_{E\mid B,\ \deg E<60\lambda} w_{H,E}$ correctly includes the signs, and the probability of $E\mid B$ supplies exactly $1/|E|$ including on the center. Its hypotheses are the SD box, $g$ fixed, $\rho s<t\le g$, both orientations, $u>70\lambda$ for sufficiently large $n$. The absolute sum over $H$ at fixed $P,B$ is at most $O_q((1+\log n)^2)(\tau(BP-\varepsilon)+n+1)$ using SD (10) without the external $1/|E|$ on selected divisors of $B$. At $b_*=\lceil70\lambda\rceil$ the event $\deg(B-B')<u-b_*$ has probability $q^{-b_*}$ eventually. The probability that two distinct positions among $P,B,B',BP-\varepsilon,B'P-\varepsilon$ share a gcd of degree $\ge b_*$ is $O_q(q^{-b_*})$. For independent monics count common divisors directly. For cross hits condition on $P$ and use a unit class in each free monic. For two outputs, unless $B=B'$ a common divisor divides $B-B'$ and has degree below $u$. The same-side pairs with the output are coprime. Hölder with powers $2,4,4$ for the event and the two absolute sums, and the bound $\mathbb E\tau(BP-\varepsilon)^4\le\binom{n+31}{31}$, give $O_q(n^{-19.5}(1+\log n)^4)$, hence $O_q(n^{-18})$, even with the additional mask on $H,H'$. This is distinct from the earlier $G$ comparison. For the unsieved $\mu$ grouping in §5 the same event argument works with $A(P,B)\le\|f\|_\infty\tau(X)$ directly. For $R$ the higher moments must be paid, or one may use $b_*=\lceil8300\lambda\rceil$ instead since $\mathbb E\tau(X)^{12}\le\binom{n+8191}{8191}$. The norm masks are not intersected without a fresh estimate.

**Prime sector.** In the auditor's case $g=r>\rho s$, zero small parts, $2r>n$ and $r\le s$, let $\lambda_r=\pi_r q^{-r}$ and $W(P)=\mathbb E_B\sum_{H\in\mathcal P_r}\mathbf1_{H\mid BP-\varepsilon}$. At most one such divisor occurs. For each prime $H$, $\deg B=u<r$ ensures a unit, and uniform $P\bmod H$ gives $\mathbb E W=\lambda_r$ and $\Pr(I_H)=q^{u-r}$ for the single possible monic inverse $B$. Thus the sum of the centered prime terms is
$-(W-\lambda_r)-q^{-r}\#\{H\in\mathcal P_r:H\mid P\}$. The count is at most one, so its squared norm is $\operatorname{Var} W+O(q^{-r})$. The sign on the nonunit correction is negative. The equal-prime cost is $O_q(q^{-u}/r)$ by expanding each square. The simultaneous unit misses of two distinct primes have probability at least $1-2q^{u-r}-2q^{-r}$, hence the absolute product sum inside the $P$ mean is $\gg_q r^{-2}$. This does not give such a lower bound on the sum of absolute covariances, nor on the signed variance. SD (6) gives the upper order $O_q(n^{-2})$ for the squared prime norm, consistent with that limitation.

**What (23) cancels.** In the uncentered formulation, take $\varepsilon=1$ and fix $r\le s$ as above in $I_n$. Put $I_H^B=\mathbf1_{H\mid BP-1}$. Without a factor $f_r$, the prime-prime hit contribution with exact coprimality is
\[
 \mathbb E_{P,B,B'}\sum_{H\ne H'\in\mathcal P_r} I_H^B I_{H'}^{B'}
 =\lambda_r^2+\operatorname{Var} W-\lambda_r q^{-u}.
\]
Indeed a common prime determines the same $B$ for both hits. This is $\gg_q r^{-2}$ even after moving to hits alone. By (23) with $b_{H'}=\mathbf1_{H'\in\mathcal P_r}$ and exact coprimality, the sum with $H$ composite of degree $r$ and weight $M_r(H)$ against the prime hit on the other side equals this same positive expression up to $O_q(q^{-.00008n})$. The sign at primes is $-1$. This gives an exponentially accurate signed compensation **within the model**, without evaluating the variance. The model may differ from $\mu$ on composites, so the comparison does not bound the full correlation. It identifies why simply discarding prime or composite terms after taking absolute values is untenable.


## 8. Applying a new mask proof to the actual centered high correlation

One can go further than (17) for the auditor's *new* centered mask. The argument below is separate from (23) because the centers now have to be kept throughout, and the sign and selector restrictions involve $JL$. It does not refer to a mask on $G$.

Take either cutoff and the actual shorter coefficient from §2. Sum only $t>T(s)$ and $e<60\lambda$. Let $V_H[b]{}(P)$ be the contribution for a given $H$ in (16) times the centered kernel, summed over all those $E$ with weight $|E|^{-1}$. Here $b$ can be $\mu,M_t,R_t$ at the appropriate length. Extend to all $H$ using (16). For **any** fixed scalar gcd mask $|\gamma(D)|\le1$ let
\[
 \mathcal Q(b,b')=
 \mathbb E_P\sum_{H,H'}\gamma((H,H'))\,V_H[b]{}(P)\overline{V_{H'}[b']{}(P)} .
\]
Uniformly in the parameters and mask, for every fixed $B_0>0$,
\[
 \mathcal Q(\mu,\mu)=\mathcal Q(R,R)+O_{q,B_0}(n^{-B_0}). \tag{25}
\]
In B the error here can be taken $O_q(q^{-.00005n})$. This includes exact coprimality and the separate $36\lambda$ small-gcd mask. It is cancellation of the parts containing a short model, not a bound on the new right hand side.

**Proof.** First $\|\sum_H |V_H[b]|\|_2\ll_q (n+1)^{C}$ with an absolute fixed power, for instance $C=600$. To see this, $|b(H)|\le 1+2\tau(H)^2$, and (16) costs at most $|b(H)|\tau(E)/|E|$ by the allocation argument SD (10), even for nonsquarefree $H$. At fixed $t,E$ the absolute hit costs at most $3\mathbb E_F\tau(X)^3$ before the $E$ factor, the absolute center at most $3\mathbb E_{\mathcal M_t}\tau^2$. Jensen and the $q^e\tau(X+\varepsilon)$ density estimate bound the hit norm squared by $9q^e\mathbb E_n\tau^7\ll_q q^e(n+1)^{127}$. Use $\sum_e(e+1)q^{-e/2}=O_q(1)$ then sum the lengths. There is also a uniform pointwise $q^{o_q(n)}$ bound on the absolute sum by divisor counting. These bounds do not assume squarefreeness of the separated model inputs.

It suffices to bound $\mathcal Q(M,b')$ for $b'=\mu$ or $R$ and the conjugate counterpart. On the $M$ side truncate the $I$ expansion of §2 at $.0001n$ and the $K$ expansion at $\sigma n$. In B every $K$ fits eventually. The errors in §2 and its A extension were proved with the **sum of absolute contributions over $H$** for these tails. More explicitly, for $I$ use the pointwise bound $q^{-.0001n+o_q(n)}$ after the $J,L$ average even when every discarded incidence is counted positively. For $K$ use the bound from $\tau(H)^5\mathbf1_{\rm bad}(H)$, with the absolute hit and center summed separately. Thus Cauchy against the partner's polynomial norm pays for these errors **before** expanding the mask. This order avoids multiplying the A tail by an exponential count of common divisors.

Now expand $\gamma$ by the common-divisor coefficients $(\mu*\gamma)(D)$. For $d=\deg D\le .0001n$ the additional condition $D\mid H$ increases the lcm degree in §2 to at most
\[
 t-.501n+.0001n+.000001n+.0001n < t-.5005n .
\]
The lcm coefficient is still uniformly subexponential. Apply (14) to this whole centered expression including $D\mid H$. The normalizations for $J,L$ pay for all their choices, and the $|E|^{-1}$ sum costs 1 per length. After summing over $t,e$ this gives norm $q^{-.0004n+o_q(n)}$ for each fixed $D$. The restricted partner costs at most the absolute polynomial norm above. Sum in $D$ and use $\tau(D)=q^{o_q(n)}$.

For the large $D$ it is enough to fix $P,H'$ and consider only $D\mid H'$. The truncated lcm model, including the expansion sums, has size $q^{o_q(n)}$ at each $H$, since the selected divisors all divide $H$. The absolute center over multiples of $D$ therefore costs at most $q^{-d+o_q(n)}$ at each $t,E$ before $|E|^{-1}$. For the hit, the condition $D\mid EFP-\varepsilon$ is impossible unless $EP$ is a unit modulo $D$. Otherwise it forces one class of $F$, so the cost is $\le q^{-\min(d,u-e)+o_q(n)}$ by counting divisors of the output. Both estimates are $\le q^{-.0001n+o_q(n)}$ in this range. The divisor count of $H'$, all lengths and the absolute partner cost are harmless. This proves (25). In particular the mask has not been moved inside (17) without proof.

For the actual $\mu$ on the high range there is a further check on the **unmasked** center. At fixed $P,J,L$ the center sums normalized $\mu(H)$ with a bounded small-part selector and exclusions from $PJL$. Its modulus at degree $t$ is bounded by
\[
 (1+R)R^{-t}\mathcal M_z(R)^2
 \prod_{\substack{p\mid PJL\\\deg p\ge z}}
      (1-(R/q)^{\deg p})^{-1}.
\]
Split the small part off, complete the other inverse zeta product and bound the correction by its absolute coefficient norm. In A take $R=e^{1/z}$. The last product is at most $\exp(O_q(n(R/q)^z))=O_q(1)$. In B take $R=q^{1/4}$ and use $q^{o_q(n)}$ from the number of distinct factors, with $\mathcal M_z(R)=n^{o(1)}$. The center therefore costs faster than any negative power after the length and $E$ costs. For a gcd mask one can first expand in $D$ as above. For small $D$ a center restricted to $D\mid H$ vanishes if $D$ is nonsquarefree or intersects the excluded primes. Otherwise write $H=DH_1$, acquiring $q^{-d}$ and an extra exclusion of primes of $D$. The same estimate holds at $t-d$ with a modified bounded selector. Summing these estimates for $d\le .0001n$ against $|(\mu*\gamma)(D)|$ costs at most $\sum_d(d+1)$ **after retaining $q^{-d}$**, so even the A tail suffices. Large $D$ cost $q^{-d+o_q(n)}$ by the preceding argument with $D\mid H'$. This permits dropping the actual signed center in such a correlation. It would be wrong to transfer this last assertion to the prime restriction, whose center has order $1/r$, or to arbitrary bounded $\alpha$.

**Remaining estimate.** For the grouped approach apply (18) in the paired scalar, then the new norm and its independently checked $36\lambda$ mask from §4. In that **signed** small-gcd correlation one may replace both functions by the balanced versions by (25). The ordinary $O_q(n^{-16})$ upper target, or $o_q(n^{-8}(\log n)^{-6})$ in B only, is still missing. For the distinct unsieved approach (21)–(22), the target is $o(n^{-5})$ after summing the length-averaged squared tests in $s$. Do not combine the two normalizations. Even exact coprimality in (25) or (23) does not justify statistical independence of the remaining factors.


## 9. Where the residual test resists a second derivative split

For the $D=1$ case of (22) consider a fixed pair of marked degrees $r,r'$ in the $\mu$ formulation. Fix complementary $A,A'$ of degrees $a=n-r,\ a'=n-r'$, with $(A,A')=1$, as well as $B,B'$ of degree $u$. Assume $(A,B)=(A',B')=1$. Then $BP=1\bmod A,\ B'P=1\bmod A'$ determines one class of $P$ modulo $AA'$. Its degree-$s$ monics, when $l=s-a-a'\ge0$, vary by $AA'v$ for $v\in V_l$. The two marked forms have slopes $BA',B'A$, degrees $r,r'$ and combined degree of forms plus slopes $2(n+u)$. At $l\le0$ there is at most one choice. Even for $l>0$ and the most favorable generic case with no extra restrictions, the crude binomial majorant analogous to frozen base (4) fails to save. For $x=l/(6(n+u))$ the optimized log cost divided by $2(n+u)$ is
\[
 -x\log x-(1-x)\log(1-x)-x\log27.
\]
At $(r,r',s)=(.68,.68,.72)n$ one gets $x=1/96$ and the log cost is about $.06035n$, **positive**. On the entire smooth support with $l>0$, $x\le37/426$ by taking all three lengths to $.864n$. At this endpoint the expression is still positive, as $426^{426}>37^{37}389^{389}27^{37}$. By strict concavity and the zero value at zero it is positive throughout. This checks only the cost of this particular majorant. It gives no lower bound for the character sum, and dropping the exact coprimality condition in a signed sum is not a valid reduction. A better argument would need to use averaging in some of $A,A',B,B'$ or a stronger character estimate.

**Next discriminating test.** In the $D=1$ correlation, compare the full signed $\mu$ contribution with the $R$-weighted one and the separate mixed $M$ pieces, retaining exact coprimality. The immediate algebraic test is (23) on the mixed pieces. A sharper question is whether one can replace part of $R$ by a short divisor weight after conditioning on the other factorization. Test that any proposed substitution preserves the coprimality mask and the complete center, in particular on products of two primes both above $U_r$ and on nonsquarefrees. On semiprimes with both primes above $U_r$, $M_r=-1$ and $R_r=2$ for distinct primes. At primes with no short divisor the same $M_r$ occurs with $R_r=0$. Consequently a function of divisors through $U_r$ alone cannot certify the required parity. For degree-summed tests retain the signs and all length cross terms in (22). Neither a small finite ratio nor agreement of the two model versions proves the needed uniform decay.

## 10. Reproduction and negative controls

The [negative-test program](../checks/research/negative_tests.py) and complete case data have SHA-256 digests
~~~
cca368f73b37af5d0783f921e467ccc6421014fac8d1cf548919de52ce62dcba  negative_tests.py
79c4dc569c932dcabfce13d2a7b4cca9ee4a917115b32f86700a94c49833cb8b  negatives.tsv
~~~
These cover **all** inputs with both successful and failing predictions. The TSV has two blocks with separate headers. The field is $\mathbb F_3$ and polynomial strings are constant term first, so 01 denotes $T$. Values are exact rationals or integers.

1. In the density test $(n,s,e,t,d)=(6,4,1,4,1)$, $a=2$, enumerate all $E\in\mathcal M_1,P\in\mathcal M_4,D\in\mathcal M_1$. Both predictions retain $(D,PE)=1$. Replacing $p_a(PE)$ by $p_a(P)$ in the contribution $|D|^{-1}\mathbf1_{(D,PE)=1}p_a(PE)$ is **false in 216 of 729** cases. At $E=T,P=T^4+1,D=T+1$ the shortcut predicts $7/27$. Direct enumeration of $A\in\mathcal M_2$ gives $4/27$, agreeing with the corrected formula. On the same length grid even the two correct finite densities in (15) differed 186 times. The argument uses an error bound for that difference.
2. The tail test runs over $1\le t\le6$, all $H\in\mathcal M_t$ and integers $0\le U<(t+1)\mathbin{//}2$ with integer floor division as in the script. Forcing the separated high convolution to vanish on nonsquarefrees is **false in 501 of 3,144** cases. For $t=2,U=0,H=T^2$ that shortcut predicts zero. Direct ordered enumeration gives 1, from $D_1=D_2=T$. The low model is $-1$, and cancellation restores $\mu(T^2)=0$. These are auxiliary parameters testing identities, not a simulation of the asymptotic cutoff.

The further programs test lcm expansions with overlapping factors, two masks on 729 pairs over $\mathbb F_3$, finite conditional centers, progression grouping, and exact $D,p_0$ extraction with $n=6,s=4,r,r'\in\{4,5\}$ and artificial weights $1,-2$, $U=1$. In the prime-sector test at $(n,s,r)=(6,4,4)$ the prime mean and variance are $2/9,28/2187$, and the distinct-prime term is $82/2187$. The model against the prime sector is $-1/81$, not exactly zero. The asymptotic claim in (23) has a large-$n$ hypothesis. Strict numerical inequalities are checked by integer powers or rational logarithm bounds. Passing these tests establishes no limiting estimate.
