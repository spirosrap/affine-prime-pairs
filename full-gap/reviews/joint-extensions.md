> **Informal audit or independent derivation · no formal certification.** [Scope and assumptions](../README.md) · [Original hashes and edits](../SOURCES.tsv) · [Reproduction](../CHECKS.md). Line numbers and digest references refer to the original records.

# Further estimates from the joint calculation

Independent derivations, 16 December 2026. Use the notation of the [joint audit](joint.md). The arguments take the field Kloosterman bound as input through [JI (33)–(34)](../notes/joint.md). The deductions below concern a mixed-term improvement, an averaged bound with polynomial losses, and a further removal in the actual unsieved ordered correlation. They leave long-factor cancellation open.

## 1. Completing the mixed term removes one margin

For $s>u>0$, $0\le k\le u$, $u\le m_0=a+k\le n=s+u$, retain the scaled $T_D,C_D$ and coefficients of JI (32). Then
\[
 \boxed{\ \|T_D-C_D\|_2^2\ll_q q^{o_q(n)}
    (q^{-v}+q^{-\Delta_{\rm inv}}),\quad
 v=u-k,\quad\Delta_{\rm inv}=n+u-3m_0+k/2.\ } \tag{E1}
\]
In particular we no longer need $m_0\le s$. The joint calculation for $|T_D|^2$ used only $m_0\ge u$ for the injection and $s\ge k$ for the long-gcd tail. The center square needs neither upper constraint. The extra $m_0\le n$ is harmless in any range with positive $\Delta_{\rm inv}$.

**Alternative mixed calculation.** Fix $A,A'$. The hit imposes $(P,DA)=1$. Expand the remaining unit condition using $I$ squarefree supported on the primes of $A'$ outside $DA$, coefficient $\mu(I)$. Put $d=\deg I$. At $d\le s$ write $P=IP_0$, paying $q^{-d}$, and complete
\[
 BP_0=\varepsilon\overline I\bmod DA,\qquad P_0\in\mathcal M_{s-d}.
\]
The right side is a unit. JI (33) also holds for a unit polynomial target depending on the fixed modulus. In the character sum replace $\varepsilon$ by that unit and use $(\varepsilon\overline I W,DA)=(W,DA)$. The average of $B$ modulo $DA$ is uniform on an affine subspace of dimension $u$ including at $u=m_0$. Put $L=n-3m_0/2$ and $p_u(DA)=\Pr_B((B,DA)=1)$. By the explicit bound for (33), after multiplying by $q^{k-a}$ the mixed term for $I$ before its sign and weights is
\[
 q^{-2a}\left(q^{-d}p_u(DA)+O\big(\tau(DA)^2 q^{-L}\big)\right).
\]
Indeed the completion error carries $q^{-d}q^{3m_0/2-(s-d)-u}$, independent of $d$. If $s-d\ge m_0$ that error is zero. For $d>s$ the incidence is empty and the omitted comparison costs at most $q^{-s}$ inside the parentheses. Sum over $I$, replace $p_u(DA)$ by $\kappa(DA)$ with error at most $\tau(DA)q^{-u}$ and multiply the outside prime factors. The main term is $q^{-2a}\kappa(D[A,A'])$ as required. The new exponent satisfies
\[
 2L=\Delta_{\rm inv}+s-k/2\ \ge\ \Delta_{\rm inv}+v,
 \qquad q^{-L}\le(q^{-v}+q^{-\Delta_{\rm inv}})/2 .
\]
This proves (E1). If $v,\Delta_{\rm inv}\ge\delta n$ the norm is $q^{-\delta n/2+o_q(n)}$. At $s=51h,u=49h,a=11h,k=40h$, $m_0=s$ and $v=9h,\Delta_{\rm inv}=16h$. At $a=12h$ instead, $m_0>s$ and $\Delta_{\rm inv}=13h$. Both give a saving. These two examples are **outside** the BF smooth box. Inside it, positive $\Delta_{\rm inv}$ already gives $m_0<n/3+u/2<.534n$, so this correction does not extend the continuous BF frontier.

## 2. Polynomial losses after averaging over the prescribed divisor

Allow each family $w_{D,A}$ to be chosen separately for its fixed $D$, independently of the sampled variables. Write $F=n+1$. For a degree-$n$ output $X=BP-\varepsilon$, the factorization law has density $\tau_u(X+\varepsilon)$ relative to uniform degree-$n$ monics. For fixed positive integer $d$, the elementary moment estimates used here are
\[
 \mathbb E_{\mathcal M_b}\tau^d\le(b+1)^{2^d-1},\qquad
 \mathbb E_{P,B}\tau(X)^d\le F^{2^{d+1}-1}.
\]
For the first, compare prime exponents to the $2^d$-fold divisor count with mean $\binom{b+2^d-1}{2^d-1}$. The ratio bound follows from $(1+x)^d\le1+(2^d-1)x$ for $0\le x\le1$. The second follows by translation and Hölder with powers $(d+1)/d,d+1$.

For weights of modulus at most one, one has
\[
 \boxed{\quad q^{-k}\sum_{D\in\mathcal M_k}\|T_D-C_D\|_2^2
 \ll_q F^{15}q^{-v}+F^9q^{-\Delta_{\rm inv}}.\quad} \tag{E2}
\]
For weights $|w_{D,A}|\le\tau(DA)^2$ one has the convenient looser bound
\[
 q^{-k}\sum_D\|T_D-C_D\|_2^2
 \ll_q F^{255}(q^{-v}+q^{-\Delta_{\rm inv}}). \tag{E3}
\]
The same ranges as in (E1) apply. These bounds are averaged over $D$, without a uniform single-$D$ polynomial assertion.

To prove them, repeat the three moment calculations with their explicit divisor factors. In the short-gcd part of the square all absolute errors after the $q^{-2a}$ normalization cost at most a constant times
\[
 \tau(D)^2\tau(A)^2\tau(A')^2(q^{-u}+q^{-\Delta_{\rm inv}}).
\]
This uses $\tau(D[A,A'])\le\tau(D)\tau(A)\tau(A')$ and the bound $\tau(M)^2$ from (33). The center square and the new mixed calculation have the same divisor majorant, with exponents $s,u,L$. In particular the mixed completion sum costs $\tau(A')\tau(DA)^2$, since the modulus in that completion is $DA$, not the lcm. These factors are averaged over independent uniform $D,A,A'$ after bounding errors, so their mean is at most $F^9$. With the larger weights include the product $\tau(D)^4\tau(A)^2\tau(A')^2$, increasing the exponent to $63+15+15=93$.

The missing comparison for $\ell>v$ has mean $\ll_q q^{-v}$ for bounded weights. For the larger weights, sum over possible common monic divisors $G$ of degree $d>v$ and write $A=GE,A'=GE'$. This costs at most
\[
 F^{15}\sum_{d>v} q^{-d} F^{15+3+3}\ll_q F^{36}q^{-v}
\]
using the fourth moments for $D,G$ and second moments for $E,E'$. No independence of the actual gcd and the cofactors is needed for the upper bound. For the raw long-gcd tail the original partner equality $B'=B$ costs $q^{-u}$. With bounded weights each hit-side sum at fixed $D$ costs at most $\tau(X)\mathbf1_{D\mid X}$, or $\tau(X)^3\mathbf1_{D\mid X}$ for the larger cap because $DA\mid X$. Averaging over $D$ including the scale $q^{2k}$ leaves
\[
 q^{k-u}\mathbb E_{P,B}\tau(X)^3\quad\text{or}\quad
 q^{k-u}\mathbb E_{P,B}\tau(X)^7
\]
respectively, giving exponents 15 and 255. This proves both bounds, including $q^{-L}$ by (E1).

In particular $\|q^{-k}\sum_D|T_D-C_D|\|_2^2$ is bounded by the same average by pointwise Cauchy. For $w=1$ the unscaled worst adaptive discrepancy of CD (28) therefore tends to zero if $v-15\log_q n\to+\infty$ and $\Delta_{\rm inv}-9\log_q n\to+\infty$. The uniform degree center correction must still be added when desired. The [earlier rank estimate](logarithmic-window.md) can be better on its own side of the half-degree boundary. Neither estimate proves decay for every growing margin.

## 3. A divisor can be chosen inside a position

Use the unsieved variables and high lengths of [review §4](joint.md), $m=a+i+j$, $a=n-r$. The following covers some terms missed by testing only the eight sums of complete positions. Fix $\delta>0$, $m\ge u$, and call a degree $k$ admissible when
\[
 0\le k\le u-\delta n,\qquad
 n+u-3m+k/2\ge\delta n. \tag{E4}
\]
If none exists, there is no assertion of saving. An admissible degree implies $m<.534n$, giving a long free cofactor $H_0$ of length $n-m$. All selections below are made from $A,Y,Z$ and fixed parameters alone, never using $P,B,B'$ or the free cofactor $H_0=X/(AYZ)$.

### 3.1. A signed deletion that keeps one unrestricted Möbius variable

Take any bounded weight $c(A,Y)$, $|c|\le1$, supported on tuples where $AY$ has a divisor of an admissible degree. In JI (37) weight each ordered decomposition $X=AYZH_0$ by $c(A,Y)\mu(Y)\mu(Z)$ instead of just $\mu(Y)\mu(Z)$. Keep the partner weights and gcd mask exactly as in that theorem. Then the exponential bound in (37) still holds. One may instead exchange $Y$ and $Z$ for a separate such assertion.

**Proof.** For each supported pair select one admissible divisor of $AY$ deterministically, for instance the first in degree and a fixed coefficient order. This is done once per pair, without multiplicity. Expand the gcd mask and allocate $W=IJK$ to the two marks and cofactor as in the review. For each small $W$ and each fixed allocation, split the triples by the degree $k$ of the selected $D$. Put $A_1=AYZK/D$. At fixed $D,A_1$ the grouped weight sums coefficients of ordered decompositions of $DA_1/K$, so it is bounded by $\tau(DA_1)^2$ and is independent of the sampled variables. This uses the freedom in (32) for the $A_1$ weights to depend on $D$. The divisor may split a prime-power product and need not coincide with the product of whole positions. Apply (E1) as in (37), losing $3\deg K$ from the completion margin. Sum at most $n+1$ degrees and undo the scaling. The full main term can be ungrouped exactly. The $A,Y$ choices together cost $\le q^{a+i}$, while the entire $Z$ sum after $J\mid Z$ still has only fixed prime exclusions and costs $q^{o_q(n)}$ by inverse zeta. Thus the center costs $q^{-j+o_q(n)}$ per allocation. Since $j>.049n$, this survives the $q^{\xi n}$ choices of $W$ at $\xi=\min(\delta/10,.001)$. Large $W$ are treated on the original hits. This proves the claimed signed bound with $\eta=\min(\delta/100,.0001)$.

In particular this removes all triples with such a divisor of $AY$ as a single restricted sum, including exact coprimality with the partner. It does not authorize adding the exchanged selection without treating the intersection. That step would generally impose new restrictions on the second sign.

### 3.2. Arbitrary selections require their own center

A more general centered comparison is useful. Let $d(A,Y,Z)$ be bounded in modulus by one and supported where $AYZ$ has an admissible divisor. This may include the signs. For each partner $H'\mid X'$ put
\[
 \begin{split}
 T(d)&=\mathbb E_B\sum_{AYZH_0=X}d(A,Y,Z)\gamma((YZH_0,H')),\\
 C(d)&=q^{-m}\sum_{A,Y,Z}d(A,Y,Z)\mathbf1_{(AYZ,P)=1}
       \mathbb E_{U\in\mathcal M_{n-m}}\gamma((YZU,H')) ,
 \end{split} \tag{E5}
\]
with the same prescribed degrees. Then $T(d)-C(d)$ paired with the allowed partner has the bound of (37), even with absolute values after the conditional $B$ average and before summing the partner. In fact its absolute discrepancy, uniformly over partners, admits a common bound of exponentially small $L^2(P)$ norm for fixed $d$. For exact coprimality the inner mean in $C(d)$ is $\mathbf1_{(YZ,H')=1}p_{n-m}(H')$.

To see the exact match, allocate the common divisor $W$ as before. In the center the cofactor condition $K\mid U$ has probability $q^{-\deg K}$ if $\deg K\le n-m$, and zero otherwise. Also $(P,K)=1$ since $K\mid H'\mid B'P-\varepsilon$. This produces exactly $q^{-m-\deg K}\mathbf1_{(AYZK,P)=1}$ from (E1) after the deterministic choice of $D\mid AYZ$ and ungrouping. There is no claim about a uniform center on degree-$r$ divisors. At large $W$, to bound $C(d)$ sum absolute weights under the uniform monics. Each $I\mid Y,J\mid Z,K\mid U$ has joint probability at most $q^{-\deg W}$ because these three variables are independent in the center. There are at most $\tau(W)^2$ allocations, so the same large-$W$ saving holds. The first hit and small-$W$ bounds follow as in §3.1. For a common majorant, at small $W$ sum all fixed indices' absolute discrepancies after averaging $B$. At large $W$ keep only divisors of each partner and apply the uniform bound on their count. This construction never moves a partner-dependent maximum inside a fixed-modulus dispersion estimate.

For the full unrestricted weight $d_0=\mu(Y)\mu(Z)$ the entire center is exponentially small by the signed center calculation in the review and the same large-$W$ argument. Partition it into the part $d_1$ with an admissible divisor of $AYZ$ and its complement $d_2$. Thus the original paired hit with $d_0$ reduces up to this error to the paired **difference $T(d_2)-C(d_2)$**. The center of the restricted complement cannot be silently set to zero. This is a reduction of the remaining correlation to the missing divisor patterns, with their compensating center. It is not a bound for that remainder.

### 3.3. A nonzero example outside the whole-position test

Use $(n,r,s,a,u,i,j)=(1000,731,610,269,390,125,126)h$ for every positive integer $h$. Here $m=520h$, $U_r=115h$, $f_r=.001$. The unbuffered interval is $340h<k<390h$. The whole-position sums are $0,125,126,251,269,394,395,520$ in units of $h$, so none works. For $Y$ having a divisor of degree $100h$ one may instead prescribe $D=A$ times a selected such divisor. Now $k=369h$, $v=21h$, $s-m=90h$, $\Delta_0=14.5h$. In particular $\delta=.01$ works. The selection includes nonzero signs, for instance $Y$ a product of primes of degrees $100h$ and $25h$. It imposes no extra restriction on $Z$. This proves a deletion for that subfamily. No asserted lower density of simultaneous hits is needed. When $A,Y,Z$ themselves are primes with the indicated lengths, every divisor degree of $AYZ$ is a whole-position sum, so these patterns escape even (E5). The central sample $m=.52n,u=.28n$ already has an empty continuous interval.

## 4. A logarithmic-slack estimate for the actual components

This variant uses an explicit cap on the partner in exchange for smaller gaps. Keep the smooth ranges and $\lambda=\log_q n$. In place of (E4) take
\[
 m\ge u,\qquad
 0\le k\le u-7000\lambda,\qquad
 n+u-3m+k/2\ge7000\lambda . \tag{E6}
\]
Suppose $|b_{H'}(P,B')|\le\tau(H')^2$, with the same conditional independence as in (37), and $|\gamma|\le1$. These caps include the actual single partner Möbius function, the unrestricted and restricted ordered high convolutions and bounded smooth weights. Then the following quantities cost $O_q(n^{-89})$ at fixed $r,s,i,j$ for all sufficiently large $n$.

* The absolute conditional discrepancy in (E5) averaged in $P,B'$ and summed against $\tau(H')^2$ over $H'\mid X'$, for one fixed coefficient rule $d$ supported on admissible products as in §3.2, now using (E6).
* The same estimate for the conditional hit alone if $d=c(A,Y)\mu(Y)\mu(Z)$ as in §3.1, with the new gaps. It applies in particular to the full ordered block when any fixed subset of $(A,Y,Z)$ has length satisfying (E6). In that case the choice of divisor uses the whole subset and may include $Z$, but the ungrouped center is unrestricted in both marks and is handled as in JI (37).

Here absolute value on a hit or discrepancy is taken **after** summing the first-side marks with signs and averaging over $B$. The bound is uniform over the indicated fixed rules. A generic $q^{o(n)}$ multiplier is not allowed on the partner in this argument.

**Proof.** Take the common-mask divisor cutoff $L_0=\lceil1200\lambda\rceil$. For each $W$ with $w=\deg W<L_0$, $w<1200\lambda$. Fix the allocation and degree $k$ before Cauchy. The grouped complementary length is $a_1=m-k+\deg K$ with $u\le a_1+k\le n$, and
\[
 v\ge7000\lambda,\qquad
 \Delta_{\rm inv}=\Delta_0-3\deg K\ge3400\lambda.
\]
The bound $|w_{D,A_1}|\le\tau(DA_1)^2$ holds for every fixed choice of $D,A_1$, even if those polynomials share primes. By (E3) and the pointwise Cauchy inequality after undoing the scaling, the norm of the first-side error summed over $D$ is $\ll_q (n+1)^{255/2}n^{-1700}$. The sum of partner weights is bounded by $\tau(X')^3$, of norm at most $(n+1)^{127/2}$. The number of possible $W$ is $O_q(n^{1200})$, the allocations and $\tau(W)$ cost $n^{o(1)}$ at these logarithmic degrees, and $k$ has at most $n+1$ choices. Thus this part costs $O_q(n^{-308+o(1)})$, since $1200+1+255/2+127/2-1700=-308$. For a signed deletion with an unrestricted variable the relevant ungrouped small-$W$ center is exponentially small as in §3. No power of $n$ is inferred by multiplying a marginal polynomial gain with an uncontrolled subexponential factor.

For $w\ge L_0$, fix $P,B',H'$ and $W\mid H'$. The first hit has $W\mid X$, hence $\Pr_B(W\mid X)\le n^{-1200}$ eventually. Summing all possible triples $(A,Y,Z)$ on a hit costs at most $\tau(X)^3$. The coefficient $|(\mu*\gamma)(W)|\le\tau(W)$ costs at most another $\tau(X)$ on this event. Conditional Cauchy gives $n^{-600}(\mathbb E_B\tau(X)^8)^{1/2}$. The other side, including the $W$ count, costs at most $\tau(X')^4$. Cauchy and the two eighth moments give in total
\[
 n^{-600}(n+1)^{(511+511)/2}=O_q(n^{-89}).
\]
In the center the large-$W$ probability is bounded by $\tau(W)^2 q^{-w}$ by allocating across $Y,Z,U$ in (E5). The additional mask coefficient contributes at most $\tau(W)$. Together with the partner sum and $W$ count this is at most $n^{-1200}\mathbb E\tau(X')^7\le n^{-1200}(n+1)^{255}$. This proves both assertions. In particular $O(n^4)$ exterior choices of $s,r,i,j$ leave $O_q(n^{-85})$ for the specified terms, with the partner length already summed. The constants 1200 and 7000 are sufficient choices and are not optimized.

**Limits.** Replacing linear slack by (E6) does not cross the continuous obstruction $n+u-3m+u/2\le0$. It does not address a missing-divisor family with no suitable degree $k$ or the remaining signed scalar against $\mu(P)$. The inverse-completion input and all arithmetic tests leave the full asymptotic open.
