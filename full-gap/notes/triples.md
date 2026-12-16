> **Research draft · UNVERIFIED.** [Scope and assumptions](../README.md) · [Original hashes and edits](../SOURCES.tsv) · [Reproduction](../CHECKS.md). Line numbers and digest references refer to the original records.

# The full high-degree sum with three capped factors

16 December 2026. Working proof for external checking. This is a new reduction of the **entire** high-degree sum, with no assertion that the surviving signed sum is small. The key change from [paired (38)–(43)](paired.md) is to use a bound on the **sum** of two mark degrees. This reshapes the support on both sides at once. I keep the original determinant and its normalization throughout.

## 1. Complete scalar and hypotheses

Fix $q=729$ and use monics in $\mathbb F_q[T]$. Let $\mathcal M_n$ be the degree-$n$ monics and let $N_n$ count all $X\in\mathcal M_n$ for which $X,X+1$ are irreducible. Use
\[
 \Delta_n=n^2 q^{-n}N_n-\prod_{\pi\ \mathrm{prime}}(1-(q^{\deg\pi}-1)^{-2}).
\]
Let $f(x)=(x-.73)w(x)$ with the smooth function in [base §4](frozen-base.md), $0\le w\le1$, supported in $[.599,.864]$, identically one on $[.6,.863]$. Fix $\sigma=10^{-6},\ \delta=n^{-1/5},\ z=\lceil n^{4/5}\rceil,\ K=\lfloor\sigma/(16\delta)\rfloor,\ E=K^{-K}$. Write $R_z(X)$ for the absence of prime factors of degree $<z$, and $\mu$ for polynomial Möbius. Let $r\le s$, $a=n-r,\ b=n-s$. Define
\[
 [h,l]=q^{-n}\!\!\sum_{\substack{A,C,B,Z\ {\rm monic}\\
 (\deg A,\deg C,\deg B,\deg Z)=(a,r,b,s)\\ BZ-AC=\varepsilon}}
 R_z(AC)R_z(BZ)\,h(C)l(Z).
\]
The bracket depends on $n,r,s,\varepsilon$. Write $\mathcal R_n$ for the following indices. At $x=r/n,y=s/n$ require
\[
 .6<x\le y<10500/12167,\quad x>.82505y,\quad x+y<1.575,\quad
 H(x,1-y)+H(1+x,1-x)-(1-x)\log27>-1/20000
\]
with $H(t,u)=t\log t-u\log u-(t-u)\log(t-u)$. Take $\varepsilon=\pm1$ when $r<s$ and only $+1$ when $r=s$.

By base (6)–(7) followed by [transfer (T)](transfer.md), with the uniformity checks of the [varying-budget snapshot](audit-and-budget.md), before deleting any strip or projecting frequencies,
\[
 \Delta_n=n^2\sum_{\mathcal R_n}f(x)f(y)[\mu,\mu]
 +O_{q,f}(n^{-1/5}+n^{4/5}E+n^4q^{-n/200000}). \tag{45a}
\]
This invocation depends on the previous mathematical arguments from the progression and derivative results linked there. It is independent of additive-twist geometry or an exceptional-gap assertion. The rough tail uses the smooth filter before sorting or removing blocks. Here $n$ runs through all sufficiently large integers, including $n\ge10^{45}$ for the small-$\delta$ hypothesis. No practical onset or exchange of a fixed-$\delta$ limiting error is asserted.

## 2. Algebra of the cap

For monic $C$ of degree $r$ and integer $r/2<t<r$ set $k=r-t$. Put
\[
 Q_{r,t}(C)=-\sum_{D\mid C,\ \deg D\le k}(\mu*\mu)(D),\qquad
 J_{r,t}(C)=-\sum_{\substack{Y_1Y_2Y_3=C\\\deg Y_i<t\ (1\le i\le3)}}\mu(Y_1)\mu(Y_2).
\]
All factorizations are ordered with multiplicities. Then
\[
 \mu(C)=Q_{r,t}(C)+J_{r,t}(C). \tag{46a}
\]
Indeed the unrestricted triple sum without the minus sign is $\mu(C)$. For a fixed first factor of degree less than $r$ the sum over the other two is zero by $\mu*1$. Hence the portion with first degree at least $t$ is $\mu(C)$, as is the portion with second degree at least $t$. The portion with third degree at least $t$ is $-Q_{r,t}(C)$. The three sets are disjoint since $2t>r$. Subtract from the unrestricted sum. In particular $J_{r,t}$ **vanishes** if $C$ has even one prime of degree $\ge t$. Also any two factor degrees in its triples sum to more than $k$. These are exact support facts even on nonsquarefrees. The coefficient in $Q$ has modulus $\le\tau(D)$ and that in $J$ at most $\tau(C)^2$.

## 3. Replacing both signs including the cross term

For each retained pair choose $r/2<t<r$, $s/2<w<s$ integral, $k=r-t,\ j=s-w$ both at least $.04n$. Require
\[
 l=a+k=n-t\le .6n,\qquad m=b+j=n-w\le .6n
\]
and at least one of
\[
 l+m\le(1-5\sigma)n,\qquad k+\tfrac32 m\le(1-10\sigma)n,\qquad
 j+\tfrac32 l\le(1-10\sigma)n . \tag{47a}
\]
There is a simultaneous prescription through the whole region. Take
\[
 l=m=\left\lfloor\max\left\{(.5-3\sigma)n,\ \frac{n+a-10\sigma n}{2.5}\right\}\right\rfloor,\qquad
 t=w=n-l .
\]
For the first maximum branch use the first inequality and for the second branch use the second. Since $a<.4n$ these choices give $l<.56n$ and $t>.44n>s/2$. Since $a\ge b$ we have $j\ge k>.099n$ eventually. Both outer complementary factors are shorter than the caps. At $(x,y)=(.68,.72)$ the two caps are $.472004n$ up to upward rounding. A different permitted choice there is $l=.6n,\ m=.479n$ up to flooring, giving $.4n$ and $.521n$ up to rounding. These are alternative decompositions. The two cap pairs cannot be intersected.

With $Q=Q_{r,t}, Q'=Q_{s,w}, J=J_{r,t}, J'=J_{s,w}$,
\[
 [J,J']=[\mu,\mu]-[Q,\mu]-[\mu,Q']+[Q,Q'] .
\]
Each of the last three terms separately is $O_{q,N_0}(n^{-N_0})$ for every fixed $N_0>0$, uniformly over the stated choices. Here is how the proofs apply.

* For $[Q,\mu]$ expand the two marked factors of $D$. Every length pair has total $d\le k$, so $a+d\le.6n$. The fixed-length statement of paired (38) applies without needing the individual cutoffs to be equal. The two signs over the marks are bounded, fixed before sampling the opposite side. The analogous swapped estimate applies to $[\mu,Q']$. The normalized progression contribution is $O_q(q^{-.0004n})$ per fixed pair, including the possible one representative when the degree is below the modulus. This is before paying the absolute sieve replacement. There are at most $(n+1)^2$ length pairs.
* For $[Q,Q']$ expand both sides. For each fixed tuple of four lengths with totals $d\le k,e\le j$ the free-factor count of paired (42) works verbatim. In that proof $x_1=a-f_1,\ y_1=r-d-g_1,\ t_1=b+e+j_1$ with all sieve lengths below $\sigma n$. The second test gives $3t_1/2-x_1-y_1\le-6.5\sigma n$ and the first gives $y_1\ge t_1$. For the third swap sides. The nonunit cases are excluded exactly, and the finite proportion $p_{x_1}$ in the first orientation is replaced by $\kappa$ at cost $\tau(\text{modulus})q^{-x_1}$, or use the corresponding other free length. The inverse packet retains $\mathbf e(NT^{y_1}/Q_{\rm mod})$ for every nonzero numerator in that proof, even if the modulus has repeated factors. These costs are $O_q(q^{-\sigma n})$ inside the normalized count eventually. The quotient is monic. The normalization $q^{-n}$ leaves precisely reciprocal norms on four marks and four sieve divisors after averaging the remaining free factor. Removing rough primes from the leading unit density and from the cross coprimality costs $O_q(n q^{-z})$ at fixed lengths as in paired §4. No within-side overlap is prohibited.
* The only changed main calculation is the signed harmonic sum over mark lengths. Write $u_i=\mathbb E_{Y\in\mathcal M_i}\mu(Y)R_z(Y)$. In place of the squared rectangular prefixes use
\[
 \sum_{i+h\le k}u_i u_h
 =[X^k]{}(1-X)\prod_{\deg\pi<z}(1-(X/q)^{\deg\pi})^{-2}
 \ll_q z^2 e^{-k/z}.
\]
Indeed use the Euler series for $\mu R_z$, then extract the coefficient after division by $1-X$. Bound the two neighboring coefficients of the positive product by evaluation at $\exp(1/z)$ as in paired §4. Use the same formula at $j$. The cross-term main contribution after summing lengths is $O_q((n+1)^4 z^4 e^{-(k+j)/z})$, paying the four sieve lengths. There is no main-term cancellation assertion at fixed mark lengths.
* For the absolute replacement in all three estimates the free rough flags have length at least $.136n$, and the rough marks are kept. The squarefree restriction on the progression modulus costs only the large-prime-square exception. Paired (41) bounds these losses by
\[
 B_n=O_q\left(\binom{n+2^{28}-1}{2^{28}-1}^{1/2}(nE/z+q^{-z})^{1/2}\right)
\]
per fixed mark tuple **before** expanding sieve lengths. Thus one bound per original block for all errors is
\[
 O_q\big((n+1)^4 B_n+(n+1)^2 q^{-.0004n}
 +(n+1)^8(q^{-\sigma n}+n q^{-z})
 +(n+1)^4z^4 e^{-(k+j)/z}\big).
\]
All are superpolynomially small since $K\asymp n^{1/5}$ and $k,j\ge .04n$. None uses a uniform $q^{o(n)}$ against the stretched exponential in the sieve excess.

## 4. Exact unpaid balance

Combining the preceding results gives
\[
 \boxed{\quad\Delta_n=n^2\sum_{\mathcal R_n} f(x)f(y)
   [J_{r,t},J_{s,w}]+O_{q,f}(n^{-1/5}).\quad} \tag{48a}
\]
Indeed there are at most $(n+1)^2$ ordered pairs with the indicated sign convention and the prefactor is $n^2$. Taking $N_0=10$ in §3 suffices, even before using any cancellation among the degree pairs. The last two errors of (45a) are negligible. Each $J$ contains all allowed triples, with two signs and one unweighted factor. In the sum on the right only polynomials all of whose prime factors lie between $z$ inclusive and the respective cap exclusive can occur, for the simultaneous prescription in §3. This holds also for the complements $A,B$ by their degree bounds. At a given pair the two triple length vectors have four free degrees, so the total weighted cost before absolute estimates on individual vectors can reach $O_f(n^8)$ including normalization by $n^2$. No bound in this note gives $o(1)$ for that scalar. Proving it equivalent to the original goal via (48a) does not itself estimate it.

**Qualification of the earlier joint-inverse examples.** In [joint (32)–(37)](joint.md) the point $(r,s)=(.730,.610)n$ has $f(r/n)=0$. It exhibits an inequality only. Use $(n,r,s,i,j,k)=(1000,731,610,116,116,232)h$ for any positive integer $h$. The two high lengths exceed $115h$, $a=269h,u=390h,m=a+i+j=501h$, and $k-(r-n/2)=h$. The margins $m-u,u-k,s-m,n+u-3m+k/2$ are $(111,158,109,3)h$. The smooth product equals $-3/25000$ and the sorted point passes all retained tests. At the reversed central order $(r,s)=(.72,.68)n$ both $.10n$ lengths are below the reversed cutoff $\lfloor.1095n\rfloor$ eventually. They supply no high deletion. These estimates apply to a separate unsieved norm formulation, not deductions that remove individual tuples of (48a).

**Finite stress tests.** Over $\mathbb F_3$ the [program](../checks/research/check_triples.py) checked 3,144 cases in the admissible range of (46a). Changing the cap test inside $J$ to non-strict while holding $Q$ fixed fails 2,417 cases. Extending to $2t=r$ fails on 321 of 819 examples. Already $C=T^2,r=2,t=1$ gives $\mu=0,Q=1,J=0$. The output also includes actual two-sided expansions and checks the nonzero degree examples above. The signs in the full determinant recombine exactly in each test. These are finite algebra checks only.

## 5. The unsieved subfamily and its center

I checked the separate joint auditor's interim extensions against the frozen [joint-inverse derivation](joint.md). The following is an independent scope check. The parameters in this section belong to the unsieved [balanced-factor norm (22)](balanced.md) in either order. They are not the caps or the rough sums in (48a).

Fix $P\in\mathcal M_s,\ B,B'\in\mathcal M_u$ independent uniform, $u=n-s$, $X=BP-\varepsilon,\ X'=B'P-\varepsilon$. Write $X=AYZH_0$ with degrees $a=n-r,i,j,n-m$, $m=a+i+j$, $i,j>\lfloor(r-.501n)/2\rfloor$. The partner $H'\mid X'$ can have arbitrary coefficients of modulus $\le q^{o_q(n)}$ depending on $P,B',H'$ but independent of $B$. A mask $\gamma((YZH_0,H'))$ has $|\gamma|\le1$. Assume fixed $\delta_1>0$, $m\ge u$. For a selected divisor degree $d$ require
\[
 0\le d\le u-\delta_1 n,\qquad n+u-3m+d/2\ge\delta_1 n .
\]
This gives $m<n/3+u/2<.534n<s$ in this box. Thus the extra mixed-term extension is unnecessary here. That extension itself follows by expanding the unit exclusions of the partner modulus outside the first modulus of degree $m_0$. At exclusion length $h\le s$, factor the exclusion from $P$ and apply joint (33) to output length $s-h$, affine dimension $u\le m_0$, with the changed unit target. The cost after weighting is $q^{-h}q^{1.5m_0-(s-h)-u}=q^{1.5m_0-n}$. Above $s$ the excluded multiple is impossible and the comparison tail per term is $\le q^{-s}$. With $\Delta=n+u-3m_0+d/2$ one has $2n-3m_0=\Delta+s-d/2\ge\Delta+u-d$, so this mixed error imposes no new loss. At gcd degree above $u-d$ the raw diagonal cost before the expectation in joint (35) is $q^{2d-u}$ times the one-divisor hit, whose expected indicator is at most $q^{-d}$. Replacing the diagonal by a second independently normalized hit would change the bound.

Suppose $b(A,Y,Z)$ is a fixed weight of modulus at most one supported where $AYZ$ admits a divisor as above. Choose one deterministically per ordered triple without observing $P,B,B'$ or $H_0$. The conclusion for the conditional hit
\[
 T(b)=\mathbb E_B\sum_{AYZH_0=X}b(A,Y,Z)\gamma((YZH_0,H'))
\]
bounds its **difference** from
\[
 C(b)=q^{-m}\sum_{A,Y,Z}b(A,Y,Z)\mathbf1_{(AYZ,P)=1}
    \mathbb E_{U\in\mathcal M_{n-m}}\gamma((YZU,H')) . \tag{49}
\]
All sums have the prescribed degrees. To check the normalization, expand $\gamma$ with coefficients $\mu*\gamma$ at $W\mid H'$ and allocate $I=(W,Y),J_0=(W/I,Z),K_0=W/(IJ_0)$. Then $K_0\mid H_0$ and the restrictions on $Y,Z$ use $(Y/I,J_0 K_0)=(Z/J_0,K_0)=1$. The selected divisor $D$ of $AYZ$ has the complementary modulus $AYZ K_0/D$. Grouping costs at most $\tau(AYZ K_0)^2$ by counting decompositions of the known product after removing $K_0$. The inverse switch costs $q^{-d}$ on undoing the scale. Its ungrouped center is exactly $q^{-m-\deg K_0}\mathbf1_{(AYZK_0,P)=1}$ per triple if $\deg K_0\le n-m$, else zero. Since $(H',P)=1$, the extra unit condition on $K_0$ is automatic. This is precisely the allocated term of (49).

For $\deg W<\xi n$, $\xi=\min(\delta_1/10,.001)$, the margins of joint (32) after grouping are at least $\delta_1 n$, $s-m-\xi n$ and $(\delta_1-3\xi)n$. The $q^d$ choices of $D$ cancel the scale. Summing over $W$ costs $O_q(q^{\xi n})$ and dividing $W$ costs $q^{o_q(n)}$. For the larger $W$, the raw hit costs $q^{-\min(\deg W,u)}$ in $B$ and the center costs at most $\tau(W)^2q^{-\deg W}$ by the allocation. The partner divisor sum is uniformly subexponential. These give the exponential bound with $\eta=\min(\delta_1/100,.0001)$ of joint (37) after averaging over $P,B'$ and summing against the partner, also with absolute values after the conditional $B$ average. The large-$W$ bounds use the actual divisors of the partner.

If $b=c(A,Y)\mu(Y)\mu(Z)$, $|c|\le1$, and the divisor may be selected in $AY$, the center has a free $Z$ sum. After fixing $W,I,J_0,K_0$ the sum over $Z$ with $J_0\mid Z$ and the displayed unit conditions is either zero or $\mu(J_0)$ times the unrestricted Möbius sum at degree $j-\deg J_0$ excluding primes of $PJ_0K_0$. By the inverse zeta identity its unnormalized size is $q^{o_q(n)}$. Hence the center costs $\le q^{-j+o_q(n)}$ per allocation on the small part. This gives a genuine signed deletion, also valid with the two marks exchanged separately. It does not cover their union by simply adding bounds without the intersection.

For selections using both signed factors there is no such inference. For example $b=\mathbf1_{\text{eligible}}\mu(Y)^2\mu(Z)^2$ has a nonnegative center for the coprime mask, which gives the inner mean $\mathbf1_{(YZ,H')=1}p_{n-m}(H')$. For the full unrestricted $b_0=\mu(Y)\mu(Z)$ the center is negligible. If $b_1$ restricts it to eligible triples and $b_2=b_0-b_1$, the remaining term is therefore **$T(b_2)-C(b_2)$**, even though it was the $b_1$ discrepancy that was bounded.

At $(n,r,s,a,u,i,j)=(1000,731,610,269,390,125,126)h$ the whole-position degrees $0,125,126,251,269,394,395,520$ times $h$ miss the interval $(340,390)h$. Selecting a degree-$100h$ divisor of $Y$ times $A$ gives $d=369h$, $u-d=21h$, last margin $14.5h$, allowing $\delta_1=.01$. This imposes no restriction on $Z$. If all three positions are prime this test has no permitted divisor. The central $(.68,.72)$ order with $i=j=.1n$ fails even the continuous test since $n+1.5u-3m=-.14n$. Polynomially many degrees with fixed slack sum to an exponentially small error for the covered **unsieved** discrepancies, including the $O(n^4)$ choices of $s,r,i,j$ when partner degrees are summed internally. The untouched centered patterns and the other lengths prevent the use of this estimate to claim the required $o(n^{-5})$ in the balanced norm. I take no credit from this deletion in (48a).

## 6. A lower bound for one absolute majorant on the actual remainder

This test concerns (48a) with the simultaneous prescription in §3. Expand both $J$ into ordered triples. Take absolute values of the full summands, including the four Möbius factors and the two smooth weights, **before** recombining ordered factorizations. Denote this nonnegative sum including $n^2q^{-n}$ by $V_n$. Then
\[
 V_n\gg_q n^8 z^{-8}\gg_q n^{8/5}. \tag{50}
\]
This is a lower bound only for that majorant. It uses the actual translate equation. It says nothing comparable about the magnitude of the signed sum or a majorant after recombination.

**Choice of cells.** Use just the positive shift, $.679\le x\le.681,\ .719\le y\le.721$. The smooth product is bounded below by a positive constant. All cells lie in the retained region. For example $H(x,1-y)\ge H(.679,.279)$ by monotonicity here, and $H(1+x,1-x)\ge H(1.679,.319)$ by increasing the two arguments separately in this range. Subtracting $.321\log 27$ still gives a positive lower bound. The cap is the second branch of §3. Write $C=Y_1Y_2Y_3,\ Z=W_1W_2W_3$. Choose
\[
 t-\sigma n/2\le\deg Y_1,\deg W_1\le t-\sigma n/4,\quad
 .099n\le\deg Y_2\le .101n,\quad .119n\le\deg W_2\le .121n .
\]
The remaining two lengths lie in $(.095n,.14n)$ eventually. In particular all eight positions are linear, all six triple factors are strictly below the cap, and there are $\gg n^6$ length cells including $r,s$. None of the four signs is being estimated by its signed average here. Taking the absolute value replaces each by a squarefree indicator. Dropping these indicators on rough inputs changes the normalized answer per cell by a superpolynomially small amount by (41) of the paired proof.

**Counting one positive cell.** Hold $Y_2,Y_3,W_2,W_3$ rough. The remaining four flags on $A,Y_1,B,W_1$ can be replaced with the sieve upper polynomials to superpolynomial accuracy by that same argument. Crucially $Y_1,W_1$ now have **no sign**. Apply the free-factor count of paired (42) with $Y_1$ as the free quotient on the left, $W_1$ on the right. Before paying for sieve divisors the margin is
\[
 a+\deg Y_1-\tfrac32(n-\deg W_1)
 \ge a+\tfrac52 t-\tfrac32 n-\tfrac54\sigma n
 \ge 8.75\sigma n.
\]
The sieve loses at most $3.5\sigma n$. The unit and large-prime losses are as in §3. After averaging, the four fixed positions therefore supply the product of their rough mean values, each $\gg_q z^{-1}$ by the one-variable sieve in transfer §1 (or by the independent survival lower bound since the upper sieve dominates it in the independent model and the actual excess has mean $O_q(E/z)$). The remaining leading factor is
\[
 \sum_{F,G,I,J_0}\frac{\ell_F\ell_G\ell_I\ell_{J_0}}{|FGIJ_0|}
 \mathbb E_{B_1\in\mathcal M_{b-\deg I}}
 \kappa(B_1 I J_0)\mathbf1_{(FG,B_1 I J_0)=1}. \tag{51}
\]
Only here $F,G,I,J_0$ are the four sieve divisors as in the paired proof. The symbol $J_0$ is unrelated to the signed function $J_{r,t}$.

For each fixed sieve tuple the expectation may be computed with independent divisibility flags at every prime for $B_1$, up to $O_q(q^{-.03n+o_q(n)})$ uniformly. If $(FG,IJ_0)>1$ both sides vanish. Otherwise expand the unit exclusion on $FG$ and write
$\kappa(B_1 I J_0)=\kappa(I J_0)\sum_{D\mid B_1,\ (D,I J_0)=1}\mu(D)/|D|$.
Terms $\deg D\le .05n$ fit the free length together with the exclusions. For larger $D$ the absolute expectation is bounded on both sides by $\sum_{\deg D>.05n}|D|^{-2}$ times $\tau(FG)$, since the joint probability is at most $1/|D|$. The normalized sieve sums cost only polynomially.

Set $\rho=|\pi|^{-1}$. At a prime, the no-selection factor after averaging $B_1$ is $1-\rho^2$. Selecting $h\ge1$ positions on one side alone gives local harmonic factor $\rho^h(1-\rho)$, selecting on both gives zero. Dividing by the baseline gives $\rho^h/(1+\rho)$ on one side. These are exactly the joint zero-entry probabilities of four residues $(a_0,c_0,b_0,z_0)$ conditioned on $b_0z_0-a_0c_0=\varepsilon$ over the residue field. Indeed for field size $Q$ the total count is $Q^3-Q$, fixing one entry to zero gives $Q(Q-1)$ possibilities, and fixing both entries of the same product to zero gives $Q-1$. Thus (51) equals $\prod_\pi(1-\rho^2)$ times the expectation of the four sieve upper polynomials in this independent-across-primes model, up to exponentially small error. Their product majorizes survival pointwise. At a prime below $z$ survival has probability $1-4\rho/(1+\rho)+2\rho^2/(1+\rho)$, positive and $1-4\rho+O(\rho^2)$. Its product is $\asymp_q z^{-4}$ by the prime count. This gives $\gg_q z^{-8}$ per fixed cell after all errors. Summing with $n^2$ proves (50).

The obstacle in using the same calculation on the signed sum is exact. The completion above freed the two **first signed** positions, and the sieve for the four unweighted positions contains no Möbius substitute for them. With their signs intact, the free positions would instead have degrees $\deg Y_3,\deg W_3$ far below the required completion lengths. A route using (50) to bound the signed sum from below would be invalid.

## 7. Reproduction and next test

See [the finite checks](../checks/cases.json) for the cap, probability and margin tests.


The next discriminating test is to keep the signed factorization coefficients in (48a) grouped by the polynomial **before** any positive norm. In particular, a structural identity or a second-moment saving must withstand tuples where both free third factors are short and each side has a long signed factor. The main scalar has a single rough cutoff, no simultaneous Fourier mask and no hidden exceptional degree-pair deletion.
