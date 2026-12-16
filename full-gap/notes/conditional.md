> **Research draft · UNVERIFIED.** [Scope and assumptions](../README.md) · [Original hashes and edits](../SOURCES.tsv) · [Reproduction](../CHECKS.md). Line numbers and digest references refer to the original records.

# Conditional short divisors in the coprime correlation

Local research continuation, 16 December 2026. The preceding [balanced-factor snapshot](balanced.md) is BF, and [signed dispersion](dispersion.md) is SD. This note tests the proposed use of weights depending on the other factorization. Its estimates concern short divisors and an obstruction to extending the hypotheses. No prime-pair asymptotic is inferred.

Throughout, $q=729$, $|A|=q^{\deg A}$ and all divisors, gcds and primes are monic in $\mathbb F_q[T]$. Write $\mathcal M_i=T^i+V_i$ for degree-$i$ monics, $V_i$ for polynomials of degree $<i$. Means and $L^2$ norms use uniform probability over the indicated monics unless counting measure is specified. The absolute constants below can depend on $q$. Degrees are integers. Uniform subexponential bounds mean $q^{o_q(n)}$ with a common envelope for all the parameters in use. In the application $n$ grows through all sufficiently large integers.

## 1. Bilinear congruences with constant nonzero determinant

Let $0\le v<S,\ 0\le a\le S$, and $U\in\mathcal M_S,\ L\in\mathcal M_v$. Use
\[
 \Phi(U,L)=dUL+bU+cL+h,\qquad bc-dh\in\mathbb F_q^\times,
\]
where $d,b,c,h$ are polynomials of arbitrary degrees (even allowed to depend on the modulus $A$ below, independently of $U,L$). For $A\in\mathcal M_a$, possibly with powers, set
\[
 Y_A(U)=|A|\mathbb E_L\mathbf1_{A\mid\Phi(U,L)}
              -\mathbf1_{(dU+c,A)=1}.
\]
For $A=1$ set $Y_1=0$. If $a\le v$ this is identically zero. For all weights $|w_A|\le W$ independent of $U,L$,
\[
 \left\|\sum_{A\in\mathcal M_a}\frac{w_A}{|A|}Y_A(U)\right\|_2
 \le 2W(S+1)^6
 \left(q^{-\min(v,S-v)/2}+q^{a-(S+v)/2}\right). \tag{26}
\]
This includes $d=0$. It also covers forms whose leading coefficient is a nonunit at some or all primes of $A$.

**Proof.** For fixed $U$, the coefficient of $L$ is $dU+c$. A prime divisor of that coefficient cannot divide $bU+h$ because $b(dU+c)-d(bU+h)=bc-dh$. Thus the hit has exactly one residue $L\bmod A$ on units of the coefficient and none otherwise, even over powers. This explains both the center and the case $a\le v$. Likewise for fixed $L$, a hit is possible only if $(dL+b,A)=1$ and then fixes $U=-(cL+h)/(dL+b)\bmod A$. The map from such $L$ to the corresponding $U$ is injective modulo every $G\mid A$ on its domain modulo $G$, by cross multiplication and the unit determinant.

With the standard character of the trace of $[T^{-1}]$, the reduced coefficient at $N/G$ before the monic translate, $(N,G)=1$, is
\[
 \big(\mathbb E_{L\in\mathcal M_v}-\mathbb E_{L\bmod A}\big)
 \mathbf1_{(dL+b,A)=1}\mathbf e\left(\frac{N(cL+h)\overline{dL+b}}{G}\right).
\]
Here the bar means inversion in the ring modulo $G$. For $G=1$ use character 1. At $U=T^S+p$ the phase multiplying the coefficient is $\mathbf e(NT^S/G)$, followed by $\mathbf e(Np/G)$. The complete $L$ average already accounts for the center. It need not be the unit average of an inverse with numerator zero. All Fourier tests use the full coefficient field.

Put $j=\deg G$. For $j>v$, injectivity and Parseval over **all** numerators give squared norm at most $q^{j-v}$ for the monic vector. For the complete one each image has mass at most $q^{-j}$ since there is at most one preimage mod $G$ and at most $q^{a-j}$ lifts mod $A$. The total mass is at most 1, so its norm is at most 1. The difference on primitive numerators thus has squared norm at most $4q^{j-v}$.

For $j\le v$ enforce the unit condition at $G$ first. For a prime of $A$ outside $G$, either it divides $d$, in which case it cannot divide $b$ and imposes no restriction, or it forbids a single residue of $L$. Expand those latter exclusions. For a selected squarefree product $J$ of degree $l$, $L$ is in one class mod $J$, coprime as a **modulus** to $G$. The class need not consist of units. When $l\le v-j$ the monic and complete portions cancel by uniformity. At $v-j<l\le v$ the monic vector has norm at most $q^{-l}q^{(j-v+l)/2}\le q^{j-v}$, since $L=L_0+J L'$ with $L'$ monic of degree $v-l<j$ and the map is injective mod $G$. **Correction for $l>v$.** The prescribed residue might be a monic of degree $v$. There is at most one such monic, hence a mass at most $q^{-v}$ for each numerator and a vector norm at most $q^{-v+j/2}\le q^{j-v}$ before restricting to primitive numerators. This was incorrectly set to zero in the unfrozen draft. The complete term in either tail has norm at most $q^{-l}$ by the same image-mass argument, with the independent class cost. The energy bound is $4\tau(A)^2q^{2(j-v)}$. This handles $j=0$ and equality $j=v$.

For completeness, a bin of fixed $j$ on $V_S$ is specified by the first $S$ negative digits of $N/G$. At another denominator $G'$ the tests $[T^{-1}]{}(N/G)G'w=0$ for all $w\in V_{S-j}$ impose $\min(j,S-j)$ independent conditions on its free part by the perfect pairing modulo $G$. This gives at most $q^{a-\min(j,S-j)}$ choices including the multiples $A$, with at most one numerator for each denominator. For the constant bin count the moduli. Cauchy with these multiplicities and normalized Parseval gives squared norm at each $j$ at most $W^2q^{-\min(j,S-j)}$ times the energy averaged over $A$ and summed over its degree-$j$ divisors. In the first range the mean number of such divisors is 1. In the second range $\mathbb E_A\tau(A)^3\le\binom{a+7}7\le(a+1)^7$. The exponents after square roots are exactly those in SD (2) at $S,v$. The small-range maximum is at $j=v$. The other exponent is $-v/2$ through $S/2$ and $j-(S+v)/2$ above it. Summing at most $S+1$ degrees gives (26). No estimates for algebraic sheaves or independent digit assumptions are needed.

## 2. Test a prescribed divisor before averaging the other side

Let $.599n<r,s<.884n$, with **either** ordering, $u=n-s,\ a=n-r$, $P\in\mathcal M_s$, $B\in\mathcal M_u$ and $\varepsilon=\pm1$. Let $D\in\mathcal M_k$ be arbitrary, $0\le k\le u,\ a\le s-k$. Define
\[
 N_D(P)=\mathbb E_B\sum_{\substack{H\mid BP-\varepsilon\\\deg H=r}}
                  \mathbf1_{D\mid H},\qquad
 p_m(P)=q^{-m}\#\{A\in\mathcal M_m:(A,P)=1\}.
\]
Then
\[
 \begin{split}
 \|N_D-q^{-k}\mathbf1_{(P,D)=1}p_a(P)\|_{2,P}
 \le 2 q^{-k}(s+1)^6\left(q^{-\min(u-k,s-u)/2}+q^{a+k-n/2}\right).
 \end{split} \tag{27}
\]
In particular there is a full $q^{-k}$ factor **per selected divisor**. This is stronger for variable coefficients than using (2) of SD on products $AD$ at once.

**Proof.** If $(P,D)>1$ both terms vanish. On a unit class write $P=p_0+D U$, $B=b_0+D L$, where $\deg p_0,\deg b_0<k$ and $p_0 b_0\equiv\varepsilon\bmod D$. For $D=1$ use both representatives 0. The condition on $B$ is necessary for $D\mid BP-\varepsilon$ and pays $q^{-k}$ including equality $k=u$. Conditional on the corresponding classes $U,L$ are uniform independent monics of degrees $S=s-k,v=u-k$. Then
\[
 (BP-\varepsilon)/D=DUL+b_0 U+p_0 L+(p_0b_0-\varepsilon)/D .
\]
The determinant in (26) is precisely $\varepsilon$. The hit $H\mid BP-\varepsilon$, $D\mid H$ is counted once by $A=(BP-\varepsilon)/H\in\mathcal M_a$ dividing this last polynomial. There is no $(A,D)=1$ restriction. Its complete center is $\mathbf1_{(DU+p_0,A)=1}/|A|$, since $DU+p_0=P$. Summing over $A$ gives $p_a(P)$. Apply (26) and average the squared estimate over $P\bmod D$ with its true class masses. This proves (27). The coefficients of $\Phi$ do vary with the fixed class here. They do not vary with the free part $U$ within that class.

**Other-factor dependence.** Put $X'=B'P-\varepsilon$ with $B'$ an independent uniform monic of degree $u$. More generally allow any extra randomness $\mathcal W$ conditionally independent of $B$ given $P$. Let $b_D(P,\mathcal W)$ be arbitrary measurable coefficients, possibly specified after observing $P$ and the entire other factorization, with $|b_D|\le W$. Fix $\eta>0$ and
\[
 0\le k\le \min(u,r-n/2)-\eta n .
\]
Here $a+k\le n/2-\eta n<s$. If the range is nonempty, then
\[
 \left\|\mathbb E_{B\mid P,\mathcal W}
 \sum_{H\mid BP-\varepsilon,\ \deg H=r}
 \sum_{\substack{D\mid H\\\deg D=k}} b_D(P,\mathcal W)
 -p_a(P)q^{-k}\sum_{\substack{D\in\mathcal M_k\\(D,P)=1}} b_D(P,\mathcal W)
 \right\|_{2,P,\mathcal W}
 \le 2W(s+1)^6(q^{-\min(\eta,.198)n/2}+q^{-\eta n}). \tag{28}
\]
In fact the norm of the **sum of absolute discrepancies per $D$** satisfies this bound with $W=1$, by Minkowski applied to (27). Conditional independence is needed to use exactly $N_D(P)$, and the $q^k$ divisors cancel the built-in $q^{-k}$. No union bound on exceptional $P$ or a maximum over conditional residues has been used. If $W=q^{o_q(n)}$, the result is exponentially small for fixed $\eta$. One may replace $p_a$ by $p_{r-k}$ at additional cost $Wq^{-\min(a,r-k)+o_q(n)}$ using inclusion-exclusion on $P$. That version gives the exact center of the degree-$r$ divisor sum. A polynomial number of degrees may be summed paying the corresponding factor.

At $(r,s)=(.68,.72)n$ this gives every length $k\le(.18-\eta)n$, with coefficients depending on the entire partner and the common $P$. The old (14) required independence of $P$. At $k=.18n$ the second exponent in (27) reaches zero. This is a failure of the bound, not evidence of a large discrepancy there.


## 3. A genuine obstruction at and above the length of the free monic

The extra freedom in the coefficients is essential for this negative test. The fixed $\mu(H)$ and a single test chosen after viewing $P$ are different functions.

**Strictly above $u$.** Keep the same $r,s,n$ and choose $u<k\le\min(r,s)$. Use the allowed-looking adaptive test
\[
 b_D(P)=\mathbf1_{(P,D)=1}
 \mathbf1_{\nexists B\in\mathcal M_u:\ BP=\varepsilon\bmod D},\qquad D\in\mathcal M_k.
\]
This test uses $P,D$ only. Every selected hit is impossible, so the first term of (28) vanishes identically. On the other hand the proposed main term is nonnegative and has mean at least
\[
 1-\frac{2}{q-1}-q^{u-k}. \tag{29}
\]
In fact without the second flag it is $p_a(P)p_k(P)$. The probability that two independent monics share a prime is at most $\sum_{\pi}|\pi|^{-2}\le1/(q-1)$ by the prime count. The omitted fraction of $D$ in mean is at most $\sum_B q^{-k}=q^{u-k}$, since $P$ is uniform modulo each $D$ of degree $k\le s$ and the class for $P$ is unique if possible. The factor $p_a(P)\le1$ only decreases the loss. Thus (29) holds also for the norm of the discrepancy. The same mean lower bound holds if the center uses $p_{r-k}$ in place of $p_a$. At $q=729$ the uniform lower bound for $k\ge u+1$ is $264263/265356$. No nonvanishing of the prime-pair error follows.

This obstruction can have linear slack on the **other** inequality. For instance use $(n,r,s,u,k)=(23,18,18,5,6)m$, any positive integer $m$. Then $r-n/2-k=m/2$. To stay off the diagonal one can also take $(100,77,79,21,24)m$, with $r-n/2-k=3m$. The gap from the free-monic boundary in both examples grows linearly.

**Exact field example.** The independent enumeration [counterexample.py](../checks/research/counterexample.py) uses $\mathbb F_{729}=\mathbb F_3[Z]/(Z^6+Z^5+Z^4+1)$ with an irreducibility check. All field elements use radix 3, constant coefficient first in the sense that the $Z^i$ coefficient is the digit of weight $3^i$. Set $\varepsilon=1,\ P=T^s,\ u=a=1,\ n=s+1,\ r=s,\ k=2$. For every $D=T^2+iT+j$ with $j\ne0$, compute $P^{-1}=x+yT\bmod D$ by repeated multiplication by $T^{-1}$. Independently reduce $T^s=p+vT\bmod D$. For a hit by $T+b$ one needs $p-iv+bv=0$ and $bp-jv=1$. The two tests agree on all 530,712 unit quadratics for each row. The predicted main term is $(1-1/q)$ times the number of selected $D$ divided by $q^2$. For this $P$, $p_a=p_{r-k}$.

| $s$ | with a monic inverse | selected by $b_D$ | extrapolated center | observed weighted hits |
|---:|---:|---:|---:|---:|
| 4 | 727 | 529985 | $385829080/387420489$ | 0 |
| 6 | 889 | 529823 | $385711144/387420489$ | 0 |

In the second row $k=2<r-n/2=2.5$. At $D=T^2+1$ the inverse is 2, an explicit miss. The first hit in the enumeration is $D=T^2+T+101$ with $B=T+425$ in the indicated field encoding. The full test is generated exactly by the two nested loops, including the residue convention. SHA-256 of the script is a97118257217fdedfc46c063f53c57a4bcefc80835af584635d518c06b45336a and of the output it is f9211b6dd984c1b894d45ea9cb51cec7a0379e86e03fbfea8266bb245e32e544. The two field rows are fixed-$P$ diagnostics. The asymptotic obstruction is furnished by (29), which averages over $P$.

**At or a bounded distance below $u$.** Even $k=u-m$, $m\ge0$ any fixed integer, cannot give a vanishing discrepancy uniformly for all adaptive tests. Assume $k\ge m+1$ and $a\ge m+1$, automatic for large $n$ in this box. Take a fixed prime $\pi_0$ of degree $m+1$. For a fixed integer $L>m+1$ prescribe $P=0$ modulo $\pi_0$ and $P=1$ modulo all other primes through degree $L$. This has fixed positive probability $q^{-d_0}$ once $s\ge d_0$, where $d_0$ is the total degree of that primorial. On this class the conditional expected sum of $|\pi|^{-1}$ over primes of $P$ of degree above $L$ is at most
\[
 \sum_{j>L} q^{-j}/j + s q^{-(s-d_0)}
\]
by uniformity through degree $s-d_0$ and a deterministic bound above. Choose $L$ sufficiently large depending only on $q,m$ and then take $n$ sufficiently large. Markov guarantees conditional probability at least $1/2$ that this sum is at most $q^{-m}/4$. There
\[
 1-\tfrac12q^{-m}<p_a(P)\le1-q^{-m-1},
 \qquad p_k(P)>1/2,
\]
using the forced prime and the union bound on the others. The first pair of bounds holds also for $p_{r-k}$ eventually. For every unit $D$, $q^u N_D(P)$ is integral whereas the putative center after this scaling is $q^m p_a(P)$, at distance at least $1/q$ from the integers. Thus
\[
 \sum_{\deg D=k}\left|N_D(P)-q^{-k}\mathbf1_{(D,P)=1}p_a(P)\right|
 \ge q^{-m-1}/2
\]
on a positive proportion depending only on $q,m$. The coefficients may select the sign of each discrepancy as a function of $P,D$. They do not depend on the sampled $B$. This is an obstruction from discreteness. It requires $u-k\to\infty$ for a general vanishing adaptive estimate when staying below $u$. It does not establish a necessity for *linear* slack or a failure in the interior with growing gap.


## 4. The short class error, fixed partners and the exact compensation

**Correction history.** The file before-short-class-correction.md preserves my earlier **incorrect** tail sentence as it stood immediately before the fix. The auditor also captured an earlier partial draft. The present §1 supersedes both. At $j=0,\ v=0$, $d=1,b=-1,c=0,h=-1,\ A=J=T-1$, the denominator $L-1$ excludes the monic $L=1$. The erroneous prediction for the selected monic mass is zero. It is 1 and the complete mass is $1/q$. This happens also in the exact shape of §2, for example $D=T,\ p_0=b_0=1,\ \varepsilon=1,\ J=T+1$ at $v=0$. At $v=1$ take $J=T^2+1$ squarefree over $\mathbb F_{729}$, $L=T$ and $D=T,\ p_0=b_0=1$. The denominator $TL+1$ is divisible by $J$ and the monic mass is $q^{-1}$. The $q^{-v+j/2}$ bound accounts for this. In SD (2) the analogous exclusion was a **zero** class on monic multiples. That original vanishing did not require a correction. BF (14) used precisely that older estimate. Neither frozen package was changed.

**Partner formulas.** Fix $P,B',H'$ with $H'\mid B'P-\varepsilon$, $B'\in\mathcal M_u$. Let $b_D=b_D(P,B',H')$, $|b_D|\le\tau(D)$ on $\mathcal M_k$. This includes the sum of weights over two ordered marks of prescribed lengths totaling $k$ if each ordered weight has modulus at most 1. Write $W(H)=\sum_{D\mid H,\ \deg D=k}b_D$. Define
\[
 T=\mathbb E_B\sum_{\substack{H\mid BP-\varepsilon,\ \deg H=r\\(H,H')=1}}W(H),\qquad
 C=q^{-r}\sum_{\substack{H\in\mathcal M_r\\(H,PH')=1}}W(H).
\]
Drop $D$ sharing a prime with $H'$ before expanding the remaining coprimality. Define $\sum^\dagger$ to sum $D\in\mathcal M_k,(D,H')=1$ and $I\mid H'$ with $J=DI$, $j=k+\deg I\le r$. In particular $I,D$ are coprime. Put $m_J=q^{-j}\mathbf1_{(P,J)=1}$. Then
\[
 \begin{split}
 T&=\sum^\dagger b_D\mu(I)N_J(P),\\
 C&=\sum^\dagger b_D\mu(I)m_J p_{r-j}(P)
   =q^{-k}p_{r-k}(PH')\!\!\sum_{\substack{D\in\mathcal M_k\\(D,PH')=1}}b_D,\\
 T-C
 &=\sum^\dagger b_D\mu(I)(N_J(P)-m_Jp_a(P))
   +\sum^\dagger b_D\mu(I)m_J\big[p_a(P)-p_{r-j}(P)\big]. \tag{30}
 \end{split}
\]
Here $k\le r$ and the $I$ sum is over all monics dividing the partner, with nonsquarefree choices zero. The second sum in the last line is the explicit **switched center minus uniform center** compensation. This finite difference is required also if one truncates the $I$ sum, with matched truncations of both main terms. For the long tail one must bound the original hit and center directly. Formula (30) has the sign in BF (15). No equality of those two centers was assumed there.

**Independent partner check.** I used the parameters of the interim auditor's conditional_test.py with my own polynomial implementation. The [program](../checks/research/partner.py) and [28 exact blocks](../checks/research/partners.tsv) hash to ad85f2bce949b01d6c429da4683ff7a1c9101a6f7f7ece7e6cb7c9a8e964f2bb and f4f0aa34f9ddfc9825db2479be98fd2e46e82aa204ee14957b3de2e0d3c09e87. The two grids have $(n,s,r)=(11,7,9),(10,7,8)$ over $\mathbb F_3$, $\varepsilon=1$. For each of the first 14 monics $P$ by radix-3 integer order, take the first composite partner found in increasing $B',A'$ order from $H'=(B'P-1)/A'$. Use $D=YZ$ with $\deg Y=1,\deg Z=2$ and sum $(-1)^{\operatorname{num}(Y)+\operatorname{num}(P)+\operatorname{num}(B')+\operatorname{num}(H')}\mu(Z)$ over ordered factorizations. The digit of weight $3^i$ is the coefficient of $T^i$. The table prints polynomial strings constant first.

Raw and switched hits agreed in all 28 cases. The centers differed in six and four cases respectively. For $(11,7,9)$ with $P=01000001,\ B'=01001,\ H'=1112011221$, the raw average is $-1/81$, the uniform center $-64/2187$ and the switched center $-20/729$. The compensation is $+4/2187$, giving $T-C=37/2187$. For $(10,7,8)$ with $P=22000001,\ B'=0001,\ H'=220022011$ the three values are $1/27,286/6561,32/729$, with compensation $2/6561$ and $T-C=-43/6561$. These are finite identities outside the growing-parameter bounds.

**Averaged comparison.** I independently checked the auditor's additional logarithmic slack calculation. Put $\lambda=\log_q n$. For $0\le k\le\min(u,r-n/2)-1000\lambda$, all sufficiently large $n$,
\[
 \mathbb E_{P,B'}\sum_{H'\mid B'P-\varepsilon}\tau(H')^2\, |T-C|\ll_q n^{-41}. \tag{31}
\]
This is an absolute value *after* the $B,H$ average with a common partner. The claimed uniformity is over the stated family of coefficient rules, not over individual $P$. Here are the losses. For $i=\deg I<\lceil720\lambda\rceil$, $j<\min(u,r-n/2)-280\lambda$, the norm bound (27) costs at most $4q^{-j}(s+1)^6n^{-140}$. The extra difference by (30) costs $q^{-j-.116n+o_q(n)}$ by inclusion-exclusion since $r-j\ge n/2$ and $a>.116n$. Fix $D,I$ before Cauchy. The total partner cost is at most $\tau(X')^3$, $X'=B'P-\varepsilon$. For either output $X$, the factorization density is $\tau_u(X+\varepsilon)\le\tau(X+\varepsilon)$, so $\mathbb E\tau(X)^b\le(n+1)^{2^{b+1}-1}$ by translation and Hölder with the ordinary divisor moments of BF. Thus the partner costs $(n+1)^{127/2}$ in norm. The $D,I$ sums cost $q^i q^k(k+1)$ per length since $\sum_D\tau(D)=q^k(k+1)$. This pays exactly for $q^{-j}$ and gives $O_q(n^{-68})$ in this part.

For $i\ge\lceil720\lambda\rceil$ use the original center and hit. The sum over $D$ in a hit costs at most $\tau(H)^2$. Conditional on $P,B'$, each $I\mid X'$ costs probability at most $q^{-\min(i,u)}\le n^{-720}$ to divide $X$. The conditional hit bound is $n^{-360}(\mathbb E_B\tau(X)^6)^{1/2}$ by Cauchy, since summing over $H$ costs at most $\tau(X)^3$. After paying $\tau(X')^4$ for the other counts, Cauchy gives $n^{-360}(n+1)^{(511+127)/2}=O(n^{-41})$. In the center write $H=IH_0$ for $i\le r$ to get cost $q^{-i}\tau(I)^2(r+1)^3$. The partner and divisor sums cost at most $\tau(X')^6$, giving $O(n^{-720+3+127})$. This proves (31). In particular fixed linear slack gives room for the comparison. Terms with $D$ of the complementary balanced model in BF can exceed the permitted lengths, and (31) gives no comparison on them.

## 5. What can and cannot be recognized by short divisor data

I checked the auditor's F9 tower, with the exact [base search](../checks/late/tower.py) and five base rows preserved here. I also used an independent [verification](../checks/research/tower_check.py) of those rows in the field of §3, where the image of $i^2=-1$ was chosen by taking $i$ encoded by 45. The rows give five identities $B P-AH=1$ with a common $P$, over $\mathbb F_9=\mathbb F_3[i]$ encoded by $a+3b\leftrightarrow a+bi$. Each has degrees $(\deg P,\deg B,\deg A,\deg H)=(4,2,2,4)$. The marked factorizations are a square, two primes and two products of distinct quadratic primes. All five marked supports are pairwise disjoint. Coefficients are listed starting with the constant. For example
\[
 P=(4,6,7,6,1),\quad
 (B,A,H)_{\rm prime}=((0,1,1),(8,8,1),(5,6,4,2,1)),\quad
 (B,A,H)_{\rm pair}=((1,6,1),(2,7,1),(6,4,7,8,1)).
\]
Take the independent fixed partner $((0,7,1),(4,5,1),(7,3,4,2,1))$ in both cases. All marked irreducibles and $P$ have even degree and nonsquare constant in $\mathbb F_9$.

**Why this persists.** Degrees 2 and 4 are coprime to the extension degree 3, so these primes remain irreducible over $\mathbb F_{729}$ by the Frobenius orbit length. A nonsquare stays nonsquare in an odd extension. For any such even-degree monic irreducible $f$ over $\mathbb F_q$ with root $\xi$ in its degree-$d$ field, $\mathrm N(\xi)=f(0)$ is nonsquare, so $\xi$ cannot be a square. Hence adjoining a square root doubles the degree and $f(T^2)$ is irreducible with the same constant term. Iterate with $m=2^h$ for every integer $h\ge0$, substituting $T^m$ throughout. Distinct polynomials remain distinct and all identities persist. This gives $n=6m,r=s=4m,a=u=2m$ and identical monic divisor profiles through every degree strictly below $2m$ on the marked side. The signs are $0,-1,+1$ depending on type. Exact coprimality with the same partner holds. The direct Frobenius checks for $m=1,2,4$ only corroborate the algebra.

Thus no pointwise function of $P,B',H'$ and these short-divisor data can always be the sign of the first mark, even on the actual relation. The same is true for the BF high convolution since the low model here is $-1$. This is compatible with (28) and (31), which compare averages of **prescribed short-divisor tests** to their own centers. They do not substitute a short-divisor test for the true sign. These particular witnesses need not be rough on the complementary side. Their sparsity gives no refutation of a signed mean estimate.

## 6. Numerical test of the intervening degrees

The [C++17 probe](../checks/research/probe.cpp) enumerates every $P,B$ over $\mathbb F_3$ for nine triples through $n=15$, positive shift convention $BP-1$, and reconstructs all hits $H$ by a table of products $HA$. It records the mean and root mean square of
\[
 Z_k(P)=\sum_{D\in\mathcal M_k}
 |N_D(P)-q^{-k}\mathbf1_{(P,D)=1}p_a(P)|
\]
for all $0\le k\le u+1$. This is the worst absolute discrepancy for coefficients of modulus at most one chosen after seeing $P$. The lines labeled intervening are $r-n/2\le k<u$ and exclude $k=u$. See full output. For $(n,r,s)=(14,9,10)$ the respective RMS values at $k=1,2,3,4,5$ are about $.12664,.24056,.44233,.82296,1.01596$. Here $k=2$ is the dispersion boundary and $k=3$ is strictly intervening. For $(15,10,11)$ the values at the same lengths are $.12673,.23892,.43305,.73353,1.07731$. Here $k=3$ is strictly intervening. In these examples the strict intervening length is just one below $u$. §3 explains why this is a poor extrapolation to growing slack. There is no evidence here for uniform decay at bounded $u-k$. These data give no counterexample to decay with linear slack.

The program separately computes the uncentered fixed-length squared sums and coprime pair sums in BF by the divisor identity $\mathbf1_{(H,H')=1}=\sum_{I\mid H,\ I\mid H'}\mu(I)$. Raw products in those lines have denominator $q^{s+2u}$. The tests use enlarged artificial truncations $U$ shown for each triple. For the first $(6,4,4)$ case, the raw coprime entries $\mu,\mu$ and $R,R$ are $-78,-84$, and the low model versus prime entry is $-81$, matching the independent block arithmetic. The probe also counts prime hits $x$ and distinct semiprime hits $y$ with both prime degrees above $U$ at each $P$. They have identical divisor data through $U$. A common real value fitting these signs on that subset has minimum squared error $4xy/(x+y)$ when $x+y>0$. The ambiguity line is this sum over $P$ divided by $q^n$, with the second number dividing by the size of the subset instead. It is a finite lower bound for absolute square-loss approximation on those hits, with no extra partner condition. It gives no lower bound on the signed average.

**Scope and next step.** Equations (26)–(28) and (31) are proposed estimates with the arguments given here. They apply to short components after averaging, even with the indicated partner dependence. They do not establish BF (22) for the surviving high factors. The asymptotic for all prime pairs remains unresolved. The next test is to expand the square of $N_D$ before Cauchy and keep the congruence $B'=B+D W$. The second moment then has a short affine space of simultaneous inverse classes. Completion must be priced at its actual dimension, including common factors of the two complementary divisors. A separate argument is needed beyond the rank threshold.

## 7. Reproduction


The exact bilinear suite tested 564 kernels, 180 involving repeated moduli, with 38,124 successful phased reconstructions and 12,450 failures on dropping the phase. These checks, including both signs in the prescribed-divisor switch, are finite algebra. The archived uncorrected draft is a record of a false step and is not an input to the corrected proof.
