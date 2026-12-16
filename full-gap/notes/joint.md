> **Research draft · UNVERIFIED.** [Scope and assumptions](../README.md) · [Original hashes and edits](../SOURCES.tsv) · [Reproduction](../CHECKS.md). Line numbers and digest references refer to the original records.

# A second moment for the prescribed divisor in the intervening range

16 December 2026, local continuation for skeptical audit. The [conditional-divisor snapshot](conditional.md) is CD. I use its notation and resume the equation numbering after CD (31). This is a proposed proof using the ordinary Weil bound for finite-field Kloosterman sums. The argument is independent of the earlier proposed geometry of additive twists. The estimate controls a model with a prescribed divisor. It does not give the full two-sign correlation.

## 1. Estimate and degree region

Fix $q=729$ and use monics in $\mathbb F_q[T]$. Let $\mathcal M_j=T^j+V_j$ with $V_j$ all polynomials of degree $<j$, $|I|=q^{\deg I}$ and $\phi(I)$ the number of units modulo $I$. All means are normalized over the indicated sets. Write $\mathbf e$ for the trace character of the $T^{-1}$ digit. Fix $\varepsilon=\pm1$, $n=s+u$ and take $P\in\mathcal M_s$, $B,B'\in\mathcal M_u$ uniform and independent. Let $a\ge0$ be the length of a complementary factor $A$, $D$ a prescribed monic of degree $k\le u$, and set
\[
 m_0=a+k,\qquad v=u-k,\qquad
 \Delta_{\rm inv}=n+u-3a-\tfrac52 k.
\]
Assume $s>u>0,\ u\le m_0\le s$. The coefficients $|w_A|\le1$ are allowed to depend on $D$ but are fixed independently of $P,B,B'$. No squarefreeness assumptions. Put
\[
 T_D(P)=q^k\sum_{A\in\mathcal M_a}w_A\mathbb E_B\mathbf1_{DA\mid BP-\varepsilon},\quad
 C_D(P)=q^{-a}\sum_{A\in\mathcal M_a}w_A\,\mathbf1_{(DA,P)=1}.
\]
For lengths growing with $n$, uniformly in these data, the proposed estimate is
\[
 \boxed{\quad
 \|T_D-C_D\|_{2,P}^2\ll_q
 q^{o_q(n)}\left(q^{-v}+q^{-(s-m_0)}+q^{-\Delta_{\rm inv}}\right).
 \quad} \tag{32}
\]
The uniform $q^{o_q(n)}$ may be replaced by $\exp(O_q(n/\log(2+n)))$ by the usual split of polynomial prime factors at $\frac12\log_q n$ and multiplicity counting. Linear slack in all three exponents gives an exponential saving. In particular for any fixed $\delta>0$ the norm is $O_{q,\delta}(q^{-\delta n/3})$ if $\min(v,s-m_0,\Delta_{\rm inv})\ge\delta n$, eventually. No power saving is claimed on the strength of a bounded gap, and (32) is ineffective for a nonpositive exponent.

To use CD put $a=n-r$ and $w_A=1$. Then $T_D=q^k N_D$ and $C_D=\mathbf1_{(D,P)=1}p_a(P)$. The squared estimate is for the **scaled** test. Multiplication by $q^{-k}$ and summation over all $q^k$ divisors via the triangle inequality gives the same norm saving for the worst adaptive discrepancy in CD (28), even after observing $P$ and an independently sampled partner. The weights on $D$ can thus be adaptive, whereas the weights on $A$ inside (32) cannot depend on the sampled $P$. The finite uniform-divisor center has $p_{r-k}$ in place of $p_a$ and their difference must be accounted for as in CD (30). In the box $.599n<r,s<.884n$ with $a+k\le s$ and fixed slack from the other endpoints, $r-k=n-m_0\ge u>.116n$ and $a>.116n$ make the compensation exponentially small after summing over $D$.

The new interval can go beyond $k=r-n/2$ when
\[
 u>\tfrac14 n+\tfrac12 a .
\]
Indeed $\Delta_{\rm inv}$ on that boundary equals $u-n/4-a/2$. This is an **asymmetric** gain. It needs the order $r>s$ in the original box if the interval is nonempty. At $r\le s$ we have $u\le a<.401n$ and the inequality is impossible. The unsorted pair of the smooth sum in BF §5 permits both orders. For example
\[
 (n,r,s,a,u,k)= (1000,730,610,270,390,231)h,\qquad h=1,2,\ldots .
\]
Here $a+k=501h,\ v=159h,\ s-m_0=109h,\ \Delta_{\rm inv}=2.5h$ and $k>r-n/2=230h$. Sorting the original marked pair gives $(.61,.73)$ in the earlier transfer remainder. This does not change the direction of the present second moment. The order $r\le s$ used for the sorted denominator projection cannot be silently reversed within its own estimates.

## 2. Inverses averaged over an affine subspace

Let $M$ be any nonconstant monic of degree $m$, $\mathcal L\subset\mathbb F_q[T]/M$ any affine $\mathbb F_q$-space of dimension $b$, and $Z$ uniform there. For a fixed $\varepsilon\in\mathbb F_q^\times$ and $P\in\mathcal M_s$ independent,
\[
 |M|\Pr(ZP=\varepsilon\bmod M)=\Pr((Z,M)=1)+
 \begin{cases}0,&s\ge m,\\ O_q(q^{3m/2-s-b+o_q(n)}),&s<m,\end{cases} \tag{33}
\]
where $m=O(n)$ with a fixed bound. The following derivation records the input on prime powers.

For $s<m$ expand the inverse class $P=\varepsilon\bar Z$ by additive orthogonality. The zero frequency gives exactly the displayed probability. The other terms are indexed by $0\ne W\in V_{m-s}$ because the annihilator of $V_s$ is $V_{m-s}$ under the perfect residue pairing. Each term is
\[
 \mathbf e(WT^s/M)\mathbb E_Z\mathbf1_{(Z,M)=1}\mathbf e(-\varepsilon W\bar Z/M).
\]
In particular the monic translate phase is present. Completing $\mathcal L$ with its $q^{m-b}$ annihilating characters gives a bound for this average by $q^{-b}$ times the maximum unnormalized complete Kloosterman sum over the linear frequency. I use
\[
 \left|\sum_{x\bmod M}^* \mathbf e((\alpha x+\beta\bar x)/M)\right|
 \le 2^{\omega(M)} |M|^{1/2}|(\alpha,\beta,M)|^{1/2}. \tag{34}
\]
Here $(\alpha,\beta,M)$ means their monic gcd. CRT reduces to a prime power $\pi^d$ with primitive local additive character, since the residue pairing is perfect. If both coefficients are divisible by $\pi^c$, remove their common power through $d$, paying $|\pi|^c$ for the lifts if $c<d$ and using the trivial bound at $c=d$. Rename the remaining exponent $d$. One coefficient is now a unit.

At $d=1$ use the [finite-field Weil bound, e.g. Winger, Theorem 5.1](https://people-new.math.ethz.ch/~pink/Theses/2020-Bachelor-Moritz-Winger.pdf#page=19) over the residue field, for nontrivial additive character and two nonzero coefficients. The field has odd characteristic. With only one nonzero coefficient the sum is $-1$. For even $d=2l\ge2$, write $x=y+\pi^l z$ with $y$ running over unit representatives modulo $\pi^l$. Summing over $z$ forces $\alpha-\beta/y^2=0\bmod\pi^l$. There are no solutions if only one coefficient is a unit, and at most two otherwise because the roots of $\alpha y^2-\beta$ are simple at the first prime level and lift uniquely. This costs $\le2|\pi|^l$. For odd $d=2l+1\ge3$, first vary $x$ by multiples of $\pi^{l+1}$, forcing the same condition modulo $\pi^l$ at a cost $|\pi|^l$. For each surviving representative $y\bmod\pi^l$ the remaining digit gives $x=y+\pi^l z$ modulo $\pi^{l+1}$. The phase argument before the character is, modulo $\pi^{2l+1}$,
\[
 \alpha y+\beta/y+\pi^l z(\alpha-\beta/y^2)+\pi^{2l} z^2\beta/y^3 .
\]
The nonconstant part induces a quadratic with unit quadratic coefficient on the residue field under a nontrivial character. Its complete sum has modulus $|\pi|^{1/2}$ by squaring and summing the linear difference in odd characteristic. This proves (34).

Finally
\[
 \sum_{0\ne W\in V_{m-s}} |(W,M)|^{1/2}
 \le q^{m-s}\sum_{I\mid M}|I|^{-1/2}
 \le q^{m-s}\tau(M).
\]
Only divisors of degree below $m-s$ can divide the nonzero $W$ in this sum. This gives (33), including moduli with repeated factors.

## 3. Exact simultaneous congruences in the second moment

Expand $|T_D|^2$ using $B,B'$ and $A,A'$. The two hits force $B=B'\bmod D$ since $P$ is then a unit modulo $D$. Write
\[
 B'=B+D W,\qquad W\in V_v.
\]
The probability of this constraint is $q^{-k}$, with $W$ conditionally uniform and independent of $B$ and $P$ before imposing the hits. This changes the scaling $q^{2k}$ to $q^k$. Put $G=(A,A'),\ l=\deg G$. The two moduli are $DA,DA'$ with gcd $DG$ and lcm $M=D[A,A']$ of degree $m=k+2a-l$. This remains true when $D$ shares factors with either $A$.

The hits require $G\mid W$. Indeed both congruences reduce to $BP=\varepsilon=B'P\bmod DG$, forcing $(P,DG)=1$. For $l\le v$ pay probability $q^{-l}$ and let $W$ run over its multiples of $G$ in $V_v$. By CRT define $J(W)\bmod M$ uniquely by
\[
 J(W)=0\bmod DA,\qquad J(W)=DW\bmod DA'.
\]
This is linear on the indicated vector space. The simultaneous hit is now the single condition
\[
 (B+J(W))P=\varepsilon\bmod M .
\]
The image of $(B,W)$ under this map to $Z=B+J(W)$ is affine of dimension **$b=u+v-l$**. For a collision the two $B$ agree modulo $DA$ and have the same leading monic term. Since $m_0\ge u$ they must be equal, including at equality. The two $B'$ then agree modulo $DA'$ as well, hence are equal, giving the same $W$. Equivalently $v\le a$ follows from $a+k\ge u$. At $l=v$ the only $W$ is zero and the dimension is $u$. The image is uniform and independent of $P$. Formula (33) applies.

The main term in (33) can be replaced by $\phi(M)/|M|$ with error $O(\tau(M)q^{-u})$. For each fixed $W$, vary $B$ and apply inclusion-exclusion to $B+J(W)$. Divisibility by any monic divisor of $M$ of degree at most $u$ has exact probability the reciprocal norm. At higher degree it has probability at most $q^{-u}$, since there may be **one** monic in the required class. Thus the error follows by termwise comparison. The nonzero-mode error in (33) has exponent
\[
 3m/2-s-b=3a+\tfrac52 k-n-u-l/2=-\Delta_{\rm inv}-l/2 .
\]
When $m\le s$ this error is absent. The total normalization per pair of moduli becomes $q^{k-l-m}=q^{-2a}$. This cancels their exact count when bounding errors in absolute value.

For $l>v$, $G\mid W$ implies $W=0$ and $B'=B$. Return to the original variables and bound this part absolutely by
\[
 q^{2k-u}\mathbb E_{P,B}\mathbf1_{D\mid BP-\varepsilon}\tau(BP-\varepsilon)^2
 \le q^{-v+o_q(n)}.
\]
For each $B$ the forced class of $P$ has probability 0 or $q^{-k}$ since $s\ge k$. The mean over $A,A'$ of $\mathbf1_{l>v}$ is $O_q(q^{-v})$ by counting common monic divisors, so we may also restore the corresponding omitted main terms. Thus, with $\kappa(M)=\phi(M)/|M|$,
\[
 \mathbb E_P|T_D|^2
 =q^{-2a}\sum_{A,A'} w_A\overline{w_{A'}}\kappa(D[A,A'])
 +O_q(q^{o_q(n)}(q^{-v}+q^{-\Delta_{\rm inv}})). \tag{35}
\]

## 4. Mixed and center terms

The same main term occurs in $\mathbb E_P |C_D|^2$ up to $O_q(q^{-s+o_q(n)})$ by inclusion-exclusion over divisors of $D[A,A']$, since $P$ is monic of degree $s$. For $\mathbb E_P T_D\overline{C_D}$ and a fixed $A,A'$, the hit already imposes $(P,DA)=1$. If $B$ is a unit modulo $DA$ then $P$ is in one class modulo $DA$, with probability $q^{-m_0}$ exactly since $m_0\le s$. Conditional on this class, only the primes of $A'$ outside $DA$ remain to be excluded. Their joint unit proportion equals
\[
 \prod_{\pi\mid A',\ \pi\nmid DA}(1-|\pi|^{-1})
 +O(\tau(A')q^{-(s-m_0)}).
\]
Indeed for a product $I$ of these primes, the monic quotient of $P$ above its reduced class is uniform through degree $s-m_0$, and above that length one possible quotient is allowed in the required class. If $B$ is a nonunit the hit term is zero. The unit proportion of $B$ is $\kappa(DA)+O(\tau(DA)q^{-u})$. The two main proportions multiply to $\kappa(D[A,A'])$. Including $q^{k-a}$ from the two normalizations and $q^{-m_0}$ from the hit again gives $q^{-2a}$. Subtract twice the real part of this expression from the sum of the squared terms. This proves (32), without assuming that any of the finite proportions are equal to their limiting products.


## 5. A consequence for the actual two long signs with a coprime partner

This section concerns a *component* of the unsieved test (22) of [BF](balanced.md), and does not assert that the original paired sum is small. It lets a different factor play the role of the prescribed divisor. In this section use $a=n-r$ for the original complementary length, $r,s\in(.599n,.864n)$ in either order, $u=n-s$, $X=BP-\varepsilon,\ X'=B'P-\varepsilon$. Fix $i,j>U_r=\lfloor(r-.501n)/2\rfloor$, $i+j\le r$. Define
\[
 R_{i,j}(H)=\sum_{\substack{YZ\mid H\\\deg Y=i,\ \deg Z=j}}\mu(Y)\mu(Z),\qquad
 m=a+i+j .
\]
These are ordered, with no requirement that $Y,Z,H/(YZ)$ be relatively prime. Let $\mathcal S$ be a subset of the three positions $(A,Y,Z)$ with sum of degrees $k$ in the list $(a,i,j)$. Choose $\mathcal S$ using only the lengths. Suppose for a fixed $\delta>0$,
\[
 u\le m,\qquad k\le u-\delta n,\qquad m\le s-\delta n,\qquad
 n+u-3m+\tfrac12 k\ \ge\delta n . \tag{36}
\]
The remaining sum of degrees in (32) is $m-k$, not necessarily $a$. For any $|\gamma|\le1$ on gcds and any coefficients $|b_{H'}(P,B')|\le q^{o_q(n)}$ with a uniform envelope, the following estimate is proposed:
\[
 \left|
 \mathbb E_{P,B,B'}\sum_{\substack{H\mid X\\\deg H=r}}
 \sum_{H'\mid X'} R_{i,j}(H)b_{H'}(P,B')\gamma((H,H'))
 \right|\ll_{q,\delta} q^{-\eta n},\qquad
 \eta=\min(\delta/100,.0001).
 \tag{37}
\]
As usual the large-$n$ threshold can depend on the envelope. The second coefficient may be a signed weight and may select one or more partner lengths. It cannot depend on the first sampled $B$. The particular mask of exact coprimality is permitted.

**Proof.** Expand $\gamma((H,H'))$ as $\sum_{W\mid H,\ W\mid H'}(\mu*\gamma)(W)$ with coefficients bounded by $\tau(W)$. Put $\xi=\min(\delta/10,.001)$. For $\deg W>\xi n$ fix $P,B',H'$ first. For $W\mid H'$ to divide some $H$ it must divide $BP-\varepsilon$, at cost $\le q^{-\min(\deg W,u)}$ in $B$, because it forces a unique residue class if possible. All divisor counts and coefficients are uniformly subexponential. Thus these terms cost $q^{-\xi n+o_q(n)}$. This is an absolute bound with the whole hit present.

Now for a fixed $W$ of degree $\le\xi n$, the partner sum over $H'$ divisible by $W$ has absolute value $\le q^{o_q(n)}$. It suffices to bound in $L^2(P)$ the first side with $W\mid H$. Put $H=YZH_0$, $A=X/H$. We must impose $W\mid YZH_0$ also at higher prime powers. The following disjoint partition does so exactly. Put
\[
 I=(W,Y),\qquad J=(W/I,Z),\qquad K=W/(IJ).
\]
Then $I\mid Y,\ (Y/I,JK)=1,\ J\mid Z,\ (Z/J,K)=1$ and $K\mid H_0$. Conversely these conditions specify the indicated gcds and the divisibility. This uses the *quotients* $Y/I,Z/J$ in the unit tests, crucial when $W$ is not squarefree. Every triple $IJK=W$ is considered, with no coprimality assumed among the three. The conditions on $Y,Z$ separate. After fixing this triple the hit is precisely
\[
 A Y Z K\mid X,\quad \deg A=a,\ \deg Y=i,\ \deg Z=j.
\]
Skip $\deg K>r-i-j$. There is a unique $H_0=X/(AYZ)$ for a hit. Group the variables of $\mathcal S$ into the prescribed divisor $D$ of degree $k$, and the other variables times $K$ into a modulus $A_1$ of degree $m-k+\deg K$. Each weight is bounded by an ordered divisor count $q^{o_q(n)}$ and is independent of $P,B$ at this stage. In (32) replace its $a$ by $m-k+\deg K$. The margins for $v,s-m_0,\Delta_{\rm inv}$ are at least $\delta n,(\delta-\xi)n,(\delta-3\xi)n$ respectively. The lower condition $u\le m_0$ holds. The resulting norm after undoing the scaling and summing over $D$ is
\[
 q^{-k}q^k q^{-(\delta-3\xi)n/2+o_q(n)}.
\]
The case $\mathcal S$ empty is allowed by this reasoning, though it offers no advantage over other masks when (36) fails.

The full main term for a fixed triple is
\[
 q^{-(m+\deg K)}\mathbf1_{(K,P)=1}
 \sum_{(A,P)=1}1\!
 \sum_{\substack{I\mid Y,\ (Y/I,JK)=1\\(Y,P)=1}}\!\!\mu(Y)
 \sum_{\substack{J\mid Z,\ (Z/J,K)=1\\(Z,P)=1}}\!\!\mu(Z),
\]
where the respective lengths are $a,i,j$. The first signed sum vanishes if $I$ is nonsquarefree or $(I,P)>1$. Otherwise it is $\mu(I)$ times the Möbius sum at length $i-\deg I$ with primes dividing $WP$ excluded. The other uses primes of $JKP$ and is treated in the same way. Each costs $q^{o_q(n)}$ in the **unnormalized** sum by inverse zeta and stars and bars as in BF (20). Hence the main term is $O_q(q^{-i-j+o_q(n)})$. This is the exact center supplied by (32), not an identification with the uniform degree-$r$ center.

Sum the subexponential number of factorizations of $W$, at most $O_q(q^{\xi n})$ choices of small $W$ and the partner cost. Since $(\delta-3\xi)/2-\xi\ge\delta/4$ and $i+j>.098n$ for large $n$, this and the large-$W$ estimate imply (37). In fact the small-$W$ argument bounded the mean absolute value after averaging the first side in $B$ at fixed partner. It did not take absolute values on the two marked factors. The large-$W$ estimate needed the partner independent of $B$ conditionally on $P$.

**Examples and limitations.** For $(n,r,s)=(1000,730,610)h$ take $i=115h,\ j=116h,\ k=i+j=231h$ or take $k=a=270h$. These are both above the BF lower cutoff on $i,j$. At $k=a$ the last margin in (36) becomes $22h$ instead of $2.5h$. In fact $i=j=118h,\ k=a=270h$ gives $m=506h$, $v=120h$, $s-m=104h$ and last margin $7h$. These lengths exceed the direct CD cutoff and the range of the prescribed-$YZ$ argument with $k=i+j$ at this pair. The new deletion on this unsieved component can be used against either the original sign or the remaining balanced terms. When applying both sides, first subtract the removed lengths on one side against the complete other side, then remove on the other side against the already restricted sum. Polynomial length counts preserve a fixed linear margin.

At the central example $(r,s)=(.68,.72)n$ and $i=j=.10n$, $m=.52n$ and $u=.28n$. Even allowing any $k\le u$, the last margin in (36) is at most $(1+.28-3\cdot.52+.14)n=-.14n$. In the reverse order $m=.48n$ for these same two mark lengths, so the original half-degree dispersion already applies there. For $i+j$ near $r$ one has $m$ near $n$, violating $m\le s-\delta n$ in both orders. This calculation gives no information about a separately restricted family of prime factors whose signs would cease to have the unrestricted inverse-zeta mean. The full paired asymptotic remains unproved.


## 6. Checks, hypotheses and next test

The [program](../checks/research/check_joint.py) uses the two included arithmetic modules and no external library. The small-field checks are over $\mathbb F_3$ with exact rational and third-root arithmetic.

The output covers complete Kloosterman sums through degree three including all powers, with either coefficient allowed to be zero. It checks the two-modulus calculation for $(s,u,k,a)=(3,2,0,2),(3,2,1,1),(3,2,1,2),(4,2,2,2),(4,3,2,2)$ at both signs. Every second-moment pair is compared to direct enumeration, including overlaps, $v=0$ and $l>v$. The incomplete cases reconstruct the nonzero packet with the monic translate and separately test its omission. At $(4,3,2,2)$ each sign has 510 failures in the latter test among 648 incomplete pairs. At $(3,2,1,2)$ with positive sign and $D=T$, the first finite $T^2,TC,C^2$ means are $32/243,2/81,46/2187$ and the continuum main term is $142/6561$. These finite terms are unequal and the proof charges the differences. For the allocation in §5 the 729 cases include 48 failures on wrongly using $Y,Z$ instead of their quotients. These tests are finite checks, not validation of the asymptotic estimates.

The finite-field theorem in (34) and the explicit local calculation are the only outside analytic input to (32)–(37). BF and CD explain the connection to the original rough and unsieved problems. Even in the reversed order the extension does not approach $i+j=r$. The next approach is to use the actual second sign before Cauchy in the four-rough-factor determinant. For a cross term with both short convolution models, one may complete a pair of **free factors** against the opposite modulus. This asks for a different inequality than (36), and the leading coprimality correction must be computed before counting the signed model as negligible.
