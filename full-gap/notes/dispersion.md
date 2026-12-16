> **Research draft · UNVERIFIED.** [Scope and assumptions](../README.md) · [Original hashes and edits](../SOURCES.tsv) · [Reproduction](../CHECKS.md). Line numbers and digest references refer to the original records.

# Retained phases and dispersion by complementary divisors

Local research, 16 December 2026, version 1 for audit. This is a proposed elementary argument with proofs below, open to correction. No twisted geometric estimate is assumed. The count of all monic prime pairs at 729 is **unresolved here**.

## 1. What the absolute obstruction measures

Fix $q=729$, work in $\mathbb F_q[T]$, and use monic primes and divisors. Write $\mathcal M_d=T^d+V_d$ with $V_d$ the polynomials of degree below $d$, $|D|=q^{\deg D}$, and use normalized means on these spaces. The additive character $\mathbf e$ uses the trace to $\mathbb F_3$ of the $T^{-1}$ coefficient, divided by 3 in the exponent of $\exp(2\pi i\,\cdot)$. Take $1\le u<r\le s,\ n=s+u,\ a=n-r$, and $\varepsilon=\pm1$. The full reduced denominator of the nonzero inverse packet for a squarefree modulus $Q\in\mathcal M_r$ has primitive coefficients
\[
 c_Q(A/Q)=\mathbb E_{B\in\mathcal M_u}\mathbf1_{(B,Q)=1}
   \mathbf e(-\varepsilon A\bar B/Q)-\mu(Q)/|Q|,\qquad (A,Q)=1 .
\]
Indeed the packet is the function $\mathbf1_{(P,Q)=1}(q^{r-u}\mathbf1_{\varepsilon\bar P\bmod Q\in\mathcal M_u}-1)$ on the residue ring. Extend by zero on nonunits before taking its transform. The last term in the coefficient comes from subtracting the **old** zero mode. The transform at zero is in general nonzero.

For $|\alpha_Q|\le1$ supported on squarefrees define
\[
 L_\alpha(P)=q^{-r}\sum_Q\alpha_Q\sum_{A\bmod Q}^{*}
 c_Q(A/Q)\mathbf e(AT^s/Q)\mathbf e(Ap/Q),\qquad P=T^s+p,\quad p\in V_s.
\]
A star restricts to units. If $\xi$ is the vector of the first $s$ negative Laurent digits of $A/Q$, then
\[
 \mathcal N_r=\|L_\alpha\|_{2,P}^2=
 \sum_\xi\left|q^{-r}\sum_{Q,A:\xi}^{*}\alpha_Q\mathbf e(AT^s/Q)c_Q(A/Q)\right|^2 . \tag{1}
\]
This is normalized Parseval with counting measure on bins. The scalar against $\beta$ is $\mathbb E_P\beta_P L_\alpha(P)$ and costs at most $\|\beta\|_{2,P}\sqrt{\mathcal N_r}$. The phase can differ among fractions in a bin. Over 729 testing the top digit against 1 alone does not give the annihilator, since the trace of 1 is zero. All scalar multiples are available and the trace pairing is perfect.

I verified the three entries and reproduced the program in the [auditor's standalone note](../reviews/fourier-bin.md). Its SHA-256 is b9a30332aaa935668c67c547635b1b0f332803648db506440b35e7b27b1ea3b0, its manifest SHA-256 is 1690149fabf2fd530dc052a9696e6e83ea964bb20072667ef4758e26d0728d36. The kernel and normalization agree, including the plus $q^{-r}$ correction for a prime $Q$ at primitive frequencies. Here is my check of the lower estimate for its **absolute majorant**, obtained by replacing summands inside the bin by their absolute values. Assume additionally $r\ge2u$ and $|\alpha_Q|=1$ at all degree-$r$ primes. The prime kernel has $q^u$ hits among $q^r-1$ units and mean $q^{-r}$. Removing the dual constant leaves energy $q^{r-u}-1-q^{-r}-q^{-2r}$. Thus $S_2\ge q^{2r-u}/(4r)$ for the sum of squares over prime moduli and primitive numerators, by the prime count. In the uncorrected fourth moment completion costs $q^{r-4u}$ and includes numerator zero. Equal reciprocal sums in the function field with first sum $b/c=(B_1+B_2)/(B_1B_2)$ satisfy
$(bB_3-c)(bB_4-c)=c^2$, with $b\ne0$ by monicity and odd characteristic. This gives at most $(q-1)D_q(u)q^{2u}$ quadruples with $D_q(u)$ the maximum monic divisor count for a nonzero polynomial of degree at most $4u$. In all other cases the cleared numerator has degree at most $3u$ and at most two prime factors of degree $r$ even at $r=2u$. Including the $q^{-r}$ correction by the fourth-power triangle bound gives $S_4\le8((q-1)D_q(u)+3)q^{2r-2u}$. Hence the majorant squared is at least
\[
 q^{-2r-s} S_2^3/S_4\ \ge\
 \frac{q^{2r-n}}{512r^3((q-1)D_q(u)+3)} .
\]
This uses at most $q^s$ bins. The divisor count is $q^{o_q(n)}$ uniformly, by splitting primes at $\lfloor(\log_q n)/2\rfloor$ and allowing powers. At $(r,s)=(.68,.72)n$ on multiples of 25 this forces exponential order at least $.36n-o_q(n)$ in base $q$ on the squared scale. At $2r=n$ this argument gives no exponential growth. There is **no** lower bound here on (1). The [auditor's further off-diagonal calculation](../reviews/signed-remainder.md) separates a sufficient small-gcd target. My approach recombines the whole bin sum, with all its signs, before applying estimates.

## 2. A dispersion estimate with repeated auxiliary factors

The following version extends the rank and energy argument of the [reduced-denominator note](../reviews/reduced-denominator.md). It will be applied **after switching to the complementary divisor**. Let $0\le v<s$, $t\le s$, $D\in\mathcal M_t$ arbitrary, $b_D$ any unit residue modulo $D$, and
\[
 Y_D(P)=|D|\mathbb E_{F\in\mathcal M_v}\mathbf1_{FP\equiv b_D\bmod D}
    -\mathbf1_{(P,D)=1}.
\]
For $D=1$ use $Y_1=0$. For weights $|w_D|\le W$ independent of $P,F$, with $W\ge0$, one has $Y_D=0$ when $t\le v$, and otherwise
\[
 \left\|\sum_{D\in\mathcal M_t}\frac{w_D}{|D|}Y_D(P)\right\|_{2,P}
 \ll_q W (s+1)^C
 \left(q^{-\min(v,s-v)/2}+q^{t-(s+v)/2}\right) . \tag{2}
\]
One may take $C=6$ and an absolute multiplier 2, using $\binom{t+7}7\le(t+1)^7$ below. No squarefreeness or compatibility between the $b_D$ is required. In particular the range is $t<(s+v)/2$ for a saving in the second term. The normalization $1/|D|$ matters.

**Proof.** For $G\mid D$, $g=\deg G$, at a reduced numerator $A$ modulo $G$ the residue coefficient is
\[
 h_D(A/G)=\mathbb E_{F\in\mathcal M_v}\mathbf1_{(F,D)=1}\mathbf e(-A b_D\bar F/G)
 -\frac{\phi(D)}{|D|}\frac{\mu(G)}{\phi(G)} .
\]
This follows by the bijection on units and the surjective reduction of units from $D$ to $G$, valid for prime powers. The complete unit sum at a primitive numerator equals $\mu(G)$ by ordinary inclusion-exclusion. The term $G=1$ uses the constant character. The actual bin entry always includes **$\mathbf e(AT^s/G)$**.

If $g>v$, Parseval over all numerators and injectivity on unit $F$ give squared energy at most $q^{g-v}$ for the first vector, and the subtracted vector on primitive numerators has norm at most 1. Thus energy is at most $4q^{g-v}$. For $g\le v$ first impose $(F,G)=1$. Expand the remaining exclusions with $J$ dividing the product of the distinct primes of $D$ outside $G$. For $l=\deg J\le v-g$, the $F=J F'$ run uniformly modulo $G$ after rescaling, so this term cancels its portion of the complete unit average. For $v-g<l\le v$ the first vector has norm at most
$q^{-l}q^{(g-v+l)/2}\le q^{g-v}$ by the same injectivity. For $l>v$ it is empty. In either tail the subtracted portion has norm at most $q^{-l}\le q^{g-v}$. Summing in $J$ gives energy at most $4\tau(D)^2 q^{2(g-v)}$. This includes $g=v$ and $g=0$.

At fixed $g$ a bin admits at most $q^{t-\min(g,s-g)}$ triples $(D,G,A)$. Indeed fixing a representative $A/G$, another denominator $G'$ satisfies $[T^{-1}]{}(A/G)G'w=0$ for all $w\in V_{s-g}$. Varying the free part of the monic $G'$ gives rank $\min(g,s-g)$ by the perfect pairing modulo $G$ and the unit $A$. There is at most one numerator per denominator, and $q^{t-g}$ multiples. The constant bin is immediate. This proof uses neither separability of $G$ nor coprimality between $G,D/G$.

Cauchy in each bin and Parseval on $V_s$ yield a squared bound for each $g$ of $W^2 q^{-\min(g,s-g)}$ times its energy bound averaged over $D$, summed over the divisors of degree $g$. In the small range this costs at most $\mathbb E_D\tau(D)^3\le\binom{t+7}7$ times $4q^{2(g-v)}$ before the rank saving. Indeed $(e+1)^3\le\binom{e+7}7$ for each prime exponent by the ratio test, and ordered eightfold divisor counts have that mean. In the large range the mean number of divisors of a fixed degree is 1. On taking square roots the first exponent is at most $-\min(v,s-v)/2$ by monotonicity up to $g=v$. For $g>v$ it is $-v/2$ up to $s/2$, then $g-(s+v)/2$. Sum over the $t+1$ choices to get (2). The Cauchy bound here only needs unit modulus of the monic phase. Its use in the equality identifying the norm is essential.

### Independent verification up to $2t\le s$

For $D_1,D_2$ with $\deg[D_1,D_2]\le s$ put $G=(D_1,D_2)$, $l=\deg G$. Conditional on $P=P_0\bmod G$, the two residues are independent lifts by CRT and uniformity. On nonunits modulo $G$ both kernels vanish. For unit $P_0$ the conditional mean for $D=D_i$ is
\[
 |G|\mathbb E_F\mathbf1_{F\equiv b_D/P_0\bmod G}\mathbf1_{(F,D)=1}
 -\prod_{\pi\mid D,\ \pi\nmid G}(1-|\pi|^{-1}).
\]
This handles unequal prime powers. For $l\le v$ expand the outside exclusions. Degrees through $v-l$ cancel and each later term costs at most $2q^{l-v}$ by counting a single possible lift. Thus the absolute covariance about zero is at most $4\tau(D_1)\tau(D_2)q^{l-v}$. For $l>v$ the positive part before subtraction is at most $q^{l-v}$ and has unconditional mean at most 1, giving the same bound by one supremum and one first moment. Averaging $|G|$ over lengths costs at most $\min(t_1,t_2)+1$ by summing over common divisors. This gives $Wq^{-v/2+o_q(n)}$ for one length with $2t\le s$, including equality, when $s=O(n)$. No assertion of CRT independence beyond the lcm boundary is needed in (2).


## 3. Positive majorants after the complementary switch

From here on take $.599n<r\le s<.884n$, $u=n-s$, $a=n-r$, both signs, and $X=BP-\varepsilon$ with $B\in\mathcal M_u,\ P\in\mathcal M_s$. All estimates are uniform over these choices for sufficiently large $n$. We may pass to positive functions of $X$ **after** the signed Fourier inversion. Write $R_z$ for absence of prime factors of degree $<z$. Fix $\sigma=10^{-6}$, $2\le z\le \sigma n/1000$ integral, $K=\lfloor\sigma n/(16z)\rfloor$, $\epsilon_K=K^{-K}$. Use
\[
 M_z=\prod_{\deg\pi<z}(1-|\pi|^{-1})\asymp_q1/z,\qquad
 H_z(P)=\prod_{\pi\mid P,\ \deg\pi\ge z}(1-|\pi|^{-1}).
\]
No unexplained exchange of limits in $z$ is needed below. The weights $U=\sum_{J\mid\,\cdot}\ell_J$ and $T$ of [transfer §1](transfer.md) satisfy $0\le R_z\le U$, $0\le U-R_z\le T$, and both have coefficients of modulus at most one on squarefree small-prime products of degree $<\sigma n$. Under independent flags at probabilities $1/|\pi|$ with any primes disabled, their expectations are respectively the survival probability times $1+O_q(\epsilon_K)$ and $O_q(\epsilon_K)$. Indeed the individual band sums are at most 2, truncation orders $2(K+i)$, and the sum of next binomial means is bounded by $\sum_{i\ge0} 2^{2(K+i)+1}/(2(K+i)+1)!\ll\epsilon_K$ with survival bounded below per band. The band degree bound is $(4K+6)z<\sigma n$. These estimates are uniform.

**First estimate.** Put $V_z(P)=\mathbb E_B\sum_{Q\mid X,\ \deg Q=r}R_z(Q)$. Then
\[
 \|V_z-M_z H_z\|_{2,P}\ll_q \epsilon_K/z+q^{-.04n}. \tag{3}
\]
For the proof switch to $A=X/Q\in\mathcal M_a$, so that a term $J\mid Q$ becomes $AJ\mid X$. In particular imposing $(A,J)=1$ would lose valid terms. For $U$ or $T$, group $D=AJ$ by degree $t\le a+\sigma n$. Its weight is at most $\tau(D)=q^{o_q(n)}$. Apply (2) with $v=u,b_D=\varepsilon$. Here $u>.116n$, $s-u>.198n$, and $t-n/2<-.098n$. Thus up to $O_{L^2}(q^{-.04n})$ the resulting function for $U$ is
\[
 \left(q^{-a}\sum_{A\in\mathcal M_a}\mathbf1_{(A,P)=1}\right)
 \sum_{(J,P)=1}\ell_J/|J|.
\]
The first factor is $\phi(P)/|P|+O(q^{-a}\tau(P))$ by inclusion-exclusion. The second is the independent expectation with primes dividing $P$ disabled. Multiplication gives $M_z H_z(P)(1+O_q(\epsilon_K))$ up to an exponentially small error. Using $T$ gives the corresponding excess bound. Squeezing proves (3). For large $z$, $1-H_z(P)\le n q^{-z}$, but we keep $H_z$ when this is ineffective. If the whole primorial has degree $\le\sigma n$, exact inclusion-exclusion gives (3) with no $\epsilon_K/z$ term.

**Second estimate.** Let $\omega_z(X)$ count distinct prime divisors of degree $\ge z$. For every $1\le z\le n$,
\[
 \left\|\mathbb E_B 2^{\omega_z(X)}\right\|_{2,P}\ll_q 1+n/z . \tag{4}
\]
Here is a short-divisor proof avoiding an exponential dependence on $n/z$. Put $h=n/4$. There is a pointwise majorant by $\sum_{H\mid X} w_H$ on squarefree $z$-rough $H$ of degree $\le h$, with nonnegative coefficients satisfying
\[
 \max w_H=q^{o_q(n)},\qquad
 \sum_H w_H/|H|\ll_q 1+n/z .
\]
First ignore primes of degree $>h/2$, costing at most $2^8$. If the remaining eligible primes have total degree $\le h$, all their subsets are counted with unit weight. Otherwise list them in increasing degree, breaking ties arbitrarily. Stop at the largest prefix with total degree $\le h$, hence $>h/2$. Let $y$ be the next degree, so the omitted count among the remaining primes is $\le n/y$. At least half the subsets of the prefix have degree $\ge h/4$ by complement pairing. Put $Y_i=(h/2)2^{-i}$ and choose $i$ with $Y_i/2<y\le Y_i$. Count all squarefree $H$ from eligible primes of degree $\le Y_i$ with $h/4\le\deg H\le h$ at additional weight $2^{1+2n/Y_i}$, summing such weights over all bands with $Y_i\ge1$. This pays for every omitted subset. Include the common $2^8$ above. Whenever this increment applies, the distinct primes of $H$ total at least $n/16$, so $Y_i\to\infty$ uniformly by finiteness of the set of primes of bounded degree. This proves the subexponential maximum bound, also for $z=1$.

For the unweighted terms the product of $(1+|\pi|^{-1})$ over eligible primes is $\ll_q 1+n/z$ by $d\#\mathcal P_d\le q^d$. For increments, tilt each prime by $\exp(32\deg\pi/Y_i)$. This multiplies that product by at most a constant since $\sum_{d\le Y_i}(\exp(32d/Y_i)-1)/d\le e^{32}-1$. The degree lower bound pays $\exp(-2n/Y_i)$, so the remaining series decays geometrically or faster since $2\log 2<2$. This proves the harmonic bound. Now use (2) for each length $\le n/4$, with main contribution bounded by that harmonic sum and $L^2$ error $\ll_q q^{-.04n}$. This proves (4) for the average in $B$, with no pointwise statement of concentration for a single $X$.

## 4. Consequences for the full denominator with its phases

Let $c^{\rm Ram}_Q(Y)=\prod_{\pi\mid Q}(|\pi|\mathbf1_{\pi\mid Y}-1)$ for squarefree $Q$. Retaining the monic phase in (1) and summing **all primitive numerators** gives
\[
 L_\alpha(P)=q^{-r}\sum_Q\alpha_Q\left[
 \mathbb E_B\mathbf1_{(B,Q)=1}c^{\rm Ram}_Q(BP-\varepsilon)
 -\mu(Q)q^{-r}c^{\rm Ram}_Q(P)\right]. \tag{5}
\]
Multiplication of the argument by the unit $B$ preserves the Ramanujan sum. Do not restrict $(P,Q)=1$ in (5). For a shared prime the corresponding factor on the first side is $-1$, and cancellation with other projections is possible. The entire second term costs $\le q^{-r}\tau(P)$ pointwise by expanding in divisors and counting multiples of each. This does not discard the $-1$ from the first term.

* **Prime moduli.** If $\alpha$ is supported on degree-$r$ primes, then
\[
 \sqrt{\mathcal N_r}\ll_q 1/n,\qquad \mathcal N_r\ll_q n^{-2}. \tag{6}
\]
Indeed on primes every $B$ is a unit. The first term is exactly $\mathbb E_B\sum_{Q\text{ prime},\,Q\mid X}\alpha_Q-q^{-r}\sum_{Q\text{ prime}}\alpha_Q$, with $\deg Q=r$ throughout. The constant costs $\le1/r$, and the first summand is dominated in modulus by $V_z$ with the **auxiliary** $z=\lfloor\sigma n/1000\rfloor$ for large $n$. Apply (3) with $H_z\le1$. This compares to the auditor's $\mathcal B_{\rm pr}^2$ with exactly the same normalized prime restriction for unit-modulus weights, even at the sample pair. No assertion of $o(1/n)$ in norm follows from this positive sieve.
* **All rough squarefree moduli.** If $|\alpha_Q|\le R_z(Q)$ on squarefrees and zero otherwise, then in the range of (3)
\[
 \sqrt{\mathcal N_r}\ll_q (1+n/z)/z . \tag{7}
\]
For $H\mid Q$ use $|c^{\rm Ram}_Q(X)|\le\sum_{H\mid Q}|H|\mathbf1_{H\mid X}$. The term $H=Q$ costs $\|V_z\|_2$. For $H$ proper, write $Q=HJ$. The proportion of rough monics at **any positive degree** $l$ is at most $1/z$ up to a field constant. To see this, let that proportion be $\rho_l$, $\rho_0=1$. Logarithmic differentiation of the rough generating series gives $l\rho_l\le\sum_{i=0}^{l-z}\rho_i$, using $\sum_{d\mid h}d\#\mathcal P_d=q^h$. Induction gives $\rho_l\le1/z$ for $l\ge z$, and $\rho_l=0$ for $0<l<z$. Thus the $J$ sum at length $r-\deg H>0$, after the $q^{-r}|H|$ normalization, costs at most $1/z$. Dropping other restrictions gives $(1/z)\mathbb E_B 2^{\omega_z(X)}$, bounded by (4). This proves (7), in particular for the actual $\mu R_z$ at $d=e=0$. At $z=\lceil n^{4/5}\rceil$ it gives $O_q(n^{-3/5})$ in norm. At fixed $\delta$ and $z=\lceil\delta n\rceil$ the estimate is $O_q(\delta^{-2}/n)$, with sufficiently small $\delta$ (take $\delta<10^{-9}$ to absorb rounding). At $z\asymp\log_q\log n$ this estimate need not tend to zero.
* **Arbitrary bounded squarefree weights.** The same divisor expansion with no restrictions, counting all $J$ including $J=1$, costs at most $\mathbb E_B 2^{\omega_1(X)}$, hence $O_q(n)$ in norm by (4). Even the full sum over all multiples of the denominators of a *fixed reduced degree* $g\le r$ in the earlier projection satisfies this last polynomial bound. Indeed in (4) and (5) of the [previous signed note](signed-denominators.md) the missing factor has mean of modulus at most 1. The first term is dominated by the same divisor calculation at $g$. The second costs $\le q^{-g}\sum_{H\mid P,\ \deg H\le g}1\le q^{-g}\sum_{i=0}^g q^i\ll_q1$. This extension does not sum over $g$.

These are groupwise bounds. If there is no small part in either modulus, $\|\mu R_z\|_{2,P}\le z^{-1/2}$, so (7) costs $O_q((1+n/z)z^{-3/2})$ for the scalar. Even in this one group the exterior normalization and $O(n^2)$ degree pairs require much more by a uniform absolute summation argument. There is no monotonicity of (1) under adding other moduli. In particular (6) cannot be applied to bound the composite part by dropping it.


## 5. Exact centering inside the small-gcd problem


### Review of the two removals and quantifiers

Use the earlier box, $u<g\le r$, $G\mid Q$ of degree $g$, primitive $A\bmod G$, general squarefree-supported $|\alpha|\le1$, and $|\beta|\le1$. Define $L_{g,\alpha}$ and $\mathcal N_g$ as in (1) with the additional sum over such $G$, fractions $A/G$, phase $\mathbf e(AT^s/G)$ and coefficient $h_Q(A/G)$ of §2 with $v=u,\ b_Q=\varepsilon$. Thus $L_{r,\alpha}=L_\alpha$. With $x_i$ the phased summands before $q^{-r}$, the energy is $\sum_i|x_i|^2\le4q^r q^{g-u}$ since $\#\{(G,Q/G)\}\le q^r$. Equal **fractions** include distinct $Q$ containing the same reduced denominator. Each row admits at most $q^{r-g}$ such partners, so $2|xy|\le|x|^2+|y|^2$ gives absolute cost at most $4q^{-u}$ after $q^{-2r}$.

For distinct fractions equal first $s$ digits give $0\ne AG'-A'G$ of degree strictly below $2g-s$. If this is nonpositive the distinct pairs are empty. Otherwise any common divisor $D$ has $c=\deg D<2g-s$. For fixed $D\mid G$ write $G'=DU$. The congruence test in §2 uses the unit $A$ modulo $G/D$ and gives rank $s-g$ on the free part of $U$, since $g-c>s-g$. Counting rows with $c\ge c_0$ costs at most $\tau(G)q^{r-g+2g-s-c_0}$, allowing all $Q'$ containing each $G'$. The pair relation is symmetric, so the same product inequality and the exact mean $\mathbb E_{G\in\mathcal M_g}\tau(G)=g+1$ on extending the energy bound to all factorizations give absolute cost
$4(g+1)q^{2g-n-c_0}$. At $c=2g-s$ equality is excluded by the cross-product degree, not by the rank count. These removals do not require $r\ge2u$.

Denote the remaining real signed off-diagonal by $\mathcal O_g(c_0)$ as in (2) of that remainder. With $c_0=\max(0,\lceil2g-n+20\log_q n\rceil)$ one gets
\[
 |\mathcal O_g(c_0)-\mathcal N_g|\le4q^{-u}+4(g+1)n^{-20}. \tag{8}
\]
In particular the remaining sum need not be nonnegative, though its negative part is small. At $(.68,.72)n$, $g=r$, the digit and retained bounds are respectively $c<.64n$ and $c<\lceil.36n+20\log_q n\rceil$. Equations (6)–(7) give the corresponding upper bounds on this signed sum up to (8), only for the indicated coefficient supports.

For example in choice B of the [budget](audit-and-budget.md), $z=\max(2,\lceil\log_q\log n\rceil)$, each sorted pair in the transfer remainder, each allowed sieve degree group $d,e$ and orientation, and each $g$ with $0\le r-g<80\log_q n$ has $g>u$ eventually. A uniform **upper** bound $\mathcal O_g(c_0)\ll_q n^{-16}$ for the actual short-side coefficients suffices. The square root costs $O(n^{-8})$ and $O(n^7)$ includes the exterior weights. In fact the total primorial degree gives $d,e=O_q(\log n)$ and there are $O_q(\log n)$ retained $g$. Therefore **$o_q(n^{-8}(\log n)^{-6})$ as a uniform upper bound suffices** in B by $O_{q,f}(n^4(\log n)^3)$ costs. Neither target is proved. The signed scalar can cancel further against $\beta$ or among groups.

I also checked the audit's order of operations. In a fixed group $DC,EZ$ are sorted by lengths after sieving $A,B$, the inverse sign changes on exchanging them and the monic subtraction is unchanged. The small parts are unique by roughness and squarefreeness. The original zero contribution imposes coprimality and factors into a small scalar of modulus at most 1 and the joint coefficient of $\prod_{\deg\pi\ge z}(1-(X/q)^{\deg\pi}-(Y/q)^{\deg\pi})$. Dividing the local factors by the separate inverse zeta factors gives correction $1-xy/((1-x)(1-y))$ with $x=(X/q)^{\deg\pi},y=(Y/q)^{\deg\pi}$. This has summable norm change on the bidisk through $q^{1/4}$, so the two omitted low-prime products are the only growing costs apart from the two linear polynomials. An absolute $O(q^{-z})$ coprimality loss alone would fail in B. The signed missing factor bound uses the actual $\mu(Q)\theta(Q_<)$, not arbitrary weights. At $R=e^{1/z}$ in A the two product costs are $O_q(z^2)$, so the discarded degrees cost at most $O(n^{7+1+2-30})$ after all counts. At $R=q^{1/4}$ in B they are $n^{o(1)}$, giving $O(n^{7+1-20+o(1)})$. The original simultaneous-gcd alternative uses $8+5-25=-12$ instead and is separate. The A strip costs $n^{2+1.1-3.2}$, the band error costs $O(n^{4/5}K^{-K})$ and the smooth errors are $O(n^{-1/5})$ in A and $O(z/n)$ in B. Since $K$ grows as a positive constant times $n^{1/5}$ in A and B has an exact primorial expansion, these leave the two claimed errors $O_{q,f}(n^{-1/10})$ and $O_{q,f}(z/n)$ subject to the earlier transfer and base inputs. Exact cutoff equality is discarded in the denominator tail. None of these checks extends a fixed-$\delta$ little-oh by exchanging limits.

### Third removal, by cancellation after exact centering

**Claim.** In the same box, for every $0\le g\le r$ and all bounded squarefree-supported $\alpha$, define
\[
 w_{H,E}=q^{-(r-t)}
 \sum_{\substack{J\in\mathcal M_{g-t},\ L\in\mathcal M_{r-g}\\
 Q=HJL\ {\rm squarefree},\ E\mid JL}}
 \alpha_Q\mu(J)\mu(E),\qquad t=\deg H\le g .
\]
Outside these ranges or for $(E,H)\ne1$ set it to zero. For $e=\deg E\le u$ put
\[
 Z_{H,E}(P)=\mathbb E_{F\in\mathcal M_{u-e}}\mathbf1_{H\mid EFP-\varepsilon}
             - |H|^{-1}\mathbf1_{(P,H)=1},
\]
using only $(H,E)=1$. For $e>u$ keep just the negative term. For $e\le u$ this is $Y_H(P)/|H|$ from (2) with $b_H=\varepsilon/E\bmod H$. Then
\[
 L_{g,\alpha}(P)=\sum_{t\le g}\sum_{H\in\mathcal M_t}
      \sum_{E}\frac{w_{H,E}}{|E|} Z_{H,E}(P). \tag{9}
\]
Only $0\le e\le r-t$ occur. The factor $L$ in $Q=HJL$ is a monic cofactor, independent of the function name $L_{g,\alpha}$.

**Proof of (9).** Invert with the exact phase as in (5), using $G=HJ$. The subtracted term is precisely the same first term with $B$ uniform on the whole residue ring modulo $Q$ instead of monics of degree $u$. To check this, on units average $c_G^{\rm Ram}(P-\varepsilon\bar B)$ over $B\bmod Q$ with the full denominator. Each primitive numerator produces $(\phi(Q)/|Q|)\mu(G)/\phi(G)$ times its character at $P$. For unit $B$ multiplying the argument by $B$ does not change the Ramanujan sum. Now expand
$c_G^{\rm Ram}(BP-\varepsilon)=\sum_{H\mid G}\mu(G/H)|H|\mathbf1_{H\mid BP-\varepsilon}$.
The hit forces $(H,B)=1$ even if $P,Q$ share factors. Expand only the other unit restriction with $E\mid JL$. For monic $B$ the required divisibility $E\mid B$ pays $|E|^{-1}$ when $e\le u$, and is impossible above $u$. For the complete average it pays $|E|^{-1}$ at every such degree, independently of the condition mod $H$, by CRT. The complete hit probability modulo $H$ is $|H|^{-1}\mathbf1_{(P,H)=1}$. Together $q^{-r}|H|$ gives exactly the factor in $w$. This centers **each** divisor sum without incorrectly setting the dual constant to zero.

For $E$ squarefree there are at most $2^{\omega(E)}$ ways to allocate it to $J,L$ and each costs $|E|^{-1}$ in the normalized count, so
\[
 |w_{H,E}|\le \tau(E)/|E|,\qquad
 \sum_{\deg E=e}|E|^{-1}\sup_H|w_{H,E}|\le(e+1)q^{-e}. \tag{10}
\]
This is a bound on the grouped weight, with $H$ held fixed.

**Quantitative truncation.** Keep exactly
\[
 e<60\log_q n,\qquad t>n/2-100\log_q n,\qquad t\le g. \tag{11}
\]
Write the resulting function as $L_{g,\alpha}^{\rm rem}$. Then uniformly
\[
 \|L_{g,\alpha}-L_{g,\alpha}^{\rm rem}\|_{2,P}\ll_q n^{-50}. \tag{12}
\]
For the $E$ tail, at each $t$ sum $|Z|$ only over squarefree $H$ as required by $w$. The center costs at most 1. For fixed $E,F$ in a hit the sum costs at most $2^{\omega_1(X')}$ with $X'=EFP-\varepsilon$ monic of degree $n$. If $d=\omega_1(X')$, a product of the smallest $\lfloor d/2\rfloor$ distinct primes has degree $\le n/2$. Thus
\[
 4^d\le4\sum_{\substack{I\mid X',\ I\ {\rm squarefree}\\\deg I\le n/2}}16^{\omega_1(I)}.
\]
Each divisibility probability in $P$ is zero or $|I|^{-1}$ because $s>n/2$. The Euler product over primes through degree $n/2$ gives mean $O_q((n+1)^{16})$. Hence the norm costs $O_q((n+1)^8)$ by the triangle inequality also after averaging $F$. Summing (10) over $e\ge60\log_q n$ and $t$ gives $O_q(n^{9-60}\log n)=O_q(n^{-50})$. This includes $e>u$ where only the center exists.

For $e<60\log_q n$, eventually $e<u$, and for $t\le n/2-100\log_q n$ apply (2) with $v=u-e$ and the actual maximum weight in (10), by homogeneity. The second exponent is $t-(n-e)/2\le-70\log_q n$, while $\min(v,s-v)>.11n$. Summing all $t$ and the convergent series in (10) costs $O_q(n^{7-70})$. This proves (12), including both cutoff equalities. The polynomial norm bound of §4 shows that the **squared norms** of $L_{g,\alpha}$ and $L_{g,\alpha}^{\rm rem}$ differ by $O_q(n^{-49})$. This is a cancellation result in the sum over $G$, with no nonzero-mode omission at the start.

## 6. Logarithmic common-divisor cutoff and compatibility

The [logarithmic-gcd addendum](../reviews/logarithmic-gcd.md) needs the [sibling arithmetic module](../checks/early/reduced-denominator-lemma/checks.py). Its finite check matched after that dependency was supplied.

**Independent check.** Here only $1\le u<r\le s$, $n=s+u$, $0\le g\le r$, both signs and bounded squarefree-supported $\alpha$ are needed. Let $U_G$ denote the term at a single $G$ in $L_{g,\alpha}$, **after** summing all primitive numerators and all multiples $Q$ under the $q^{-r}$ normalization. Thus $U_G$ is exactly formula (1) of the addendum by §5, including the unit subtraction, and $\mathcal N_g=\mathbb E_P|\sum_G U_G|^2$. For fixed $D\in\mathcal M_c$, $0\le c\le g$, put $F_D=\sum_{D\mid G}|U_G|$. The subtracted part of each kernel has modulus at most 1 since $|c_G^{\rm Ram}(P)|\le\phi(G)$. There are at most $q^{r-g}$ multiples per $G$. For the hit term count multiples of $[D,H]$ in the divisor expansion of the Ramanujan sum. Even when that lcm has degree $>g$ the upper bound $q^g/|[D,H]|$ holds. It follows that
\[
 F_D(P)\le q^{-c}\left(1+\mathbb E_B\tau(X)|(D,X)|\right),\qquad X=BP-\varepsilon .
\]
For fixed $P$, expand $|(D,X)|\le\sum_{I\mid D,\ I\mid X}|I|$. A possible class of $B\bmod I$ is unique and unit. Its probability is $|I|^{-1}$ through degree $u$ **including equality**, and at most $q^{-u}$ above it. Consequently $\mathbb E_B|(D,X)|\le\tau(D)\max(1,q^{c-u})$. Weighted Cauchy on the second term gives the factor $\mathbb E_B\tau(X)^2|(D,X)|$ times this last bound. Before a second supremum sum in $D$. For fixed $X$,
\[
 \sum_{\deg D=c}\tau(D)|(D,X)|\le
 \sum_{I\mid X,\ \deg I\le c}|I|\tau(I)q^{c-\deg I}(c-\deg I+1)
 \le q^c(c+1)\tau(X)^2 .
\]
Since each exact-gcd pair is included in $\sum_{\deg D=c}F_D^2$, its aggregate absolute cost after averaging $P$ is bounded by
\[
 2q^{-c}+2(c+1)q^{-\min(c,u)}\mathbb E_{B,P}\tau(BP-\varepsilon)^4
 \le 2q^{-c}+2(c+1)q^{-\min(c,u)}\binom{n+31}{31}.
\]
The last expectation is over a product law. On uniform $X\in\mathcal M_n$ the density is $\tau_u(X+\varepsilon)$, the degree-$u$ divisor count, by exact factorization. Hölder with $5/4,5$ and translation invariance bound the expectation by the uniform fifth moment of $\tau$. Locally $(e+1)^5\le\binom{e+31}{31}$ follows by comparing consecutive ratios via $(1+x)^5\le1+31x$ on $[0,1]$, giving the ordered 32-fold mean above.

This includes $g=0$ with $G=1$ and the possibly nonzero dual constant, $c=0$, $c=g$ including equal denominators, $r=s$, $g\le u$, and nonsquarefree $D$ contributing nothing to $F_D$. For choice A or B and the retained $g=r-o(n)$ we have $u>.116n$ and eventually $g,u\ge c_*=\lceil50\log_q n\rceil$. Summing the bound over $c\ge c_*$ gives $O_q(n^{33-50})=O_q(n^{-17})$, with equality in the discarded range. If the range is empty the cost is zero. Below it, the real signed sum of $\mathbb E_P U_G\overline{U_{G'}}$ is denoted by $\mathcal C_g$. The mask depends only on the denominators so Parseval commutes with it. It would be incorrect to assert the bound after taking absolute values of individual numerator pairs or restricting those pairs arbitrarily.

**Combining estimates.** In the retained range
\[
 \mathcal C_g=\mathcal N_g+O_q(n^{-17})
             =\|L_{g,\alpha}^{\rm rem}\|_{2,P}^2+O_q(n^{-17}). \tag{13}
\]
This compares complete sums by two errors. It does not assert that the centered truncation is valid term by term with a gcd mask. For example, in (9) the factorization $HJL$ is summed with signs before (2) is used. The $G$-index has disappeared. At $g=r$ the prime estimate (6) transfers to $\mathcal C_r$ and in that case the distinct pairs really are coprime. Its $O_q(n^{-2})$ is far from the sufficient rates in §5. No lower bound for the signed sum follows at $c=0$.


## 7. Audit instructions and scope

The claims (2)–(7), (9)–(12) are proposed unconditional deductions with the elementary proofs here. Their connection to the normalized prime count uses the prior reduction including its published theorem inputs. The renormalized discrepancy is $n^2q^{-n}N_n-\prod_\pi(1-(|\pi|-1)^{-2})$ for all monic degree-$n$ translates at gap 1. No proof of its convergence to zero is given. All implicit constants in the new norm estimates can depend on $q$ and the fixed numerical cutoffs displayed here, uniformly in degrees, residues, signs and eligible bounded coefficients. The comparison to the smooth-weight scalar also depends on the fixed filter $f$. No practical starting value of $n$ or numerical absolute constant for the sieve is claimed.

For the actual grouped weights write $\alpha_Q=\mu(Q)\theta(Q_<)$ on squarefrees, with $Q_<$ the product of primes of degree below $z$. The selector is the prescribed small-part degree and allowed band choices. Use the analogous selector on $\beta_P$. The weight in (9) is then a sum with signs $\mu(H)\mu(L)\mu(E)\theta(Q_<)$ because $\mu(J)^2=1$ on support. The conditions coupling $H,J,L$ are still present. Equations (9)–(13) apply to these coefficients for **every** retained group. Only the zero-small-part group on the shorter side permits the rough support argument of (7) directly. The prime restriction in (6) is one subfamily. Equation (2) controls weights on the shorter divisibility modulus, even with powers, independently of the inverse residues. It gives no smallness at $t>(s+v)/2$. The new cancellation in (12) leaves precisely the centered weighted terms (11), including $H=Q$ when $g=r$, $E=1$. In the equivalent comparison (13) distinct coprime denominators remain. The sufficient rates in §5 are open, as is cancellation of the weaker weighted scalar. The next test is to expand the remaining weight on $H$ in short divisor sums and check whether switching to $(EFP-\varepsilon)/H$ cancels their complete centers. A tail with genuinely long divisor weights would still have to be bounded.

**Test interpretation.** Exact arithmetic over $\mathbb F_3$ uses pairs of rationals in the basis $1,\zeta_3$ for Fourier calculations. Across three length triples, both signs and three coefficient families, every one of 3,078 phased evaluations on $P$ by reduced degree agreed with direct Ramanujan inversion and (9). Omitting the phase produced 1,160 mismatches. For $Q=T^2+1$, $s=3$, $u=1$ the separate full transform comparison gives zero versus 21 mismatches out of 27. There are 45 checks of general kernels with repeated modulus and 18 conditional CRT cases including the lcm boundary. Some terms with $e>u$ are nonzero. The coprime contribution can be negative, for example $-8/2187$ at $r=2,s=3,u=1,\varepsilon=-1,g=2,\alpha=\mu$. The switch test counts 45 overlapping $A,J$ hits for each sign and checks 7,827 prefix overflows. These small tests include artificial cutoffs outside the asymptotic hypotheses. They test identities and falsify simplifications. They establish no estimates as $n\to\infty$.
