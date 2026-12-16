> **Informal audit or independent derivation · no formal certification.** [Scope and assumptions](../README.md) · [Original hashes and edits](../SOURCES.tsv) · [Reproduction](../CHECKS.md). Line numbers and digest references refer to the original records.

# How much room is needed for arbitrary conditional coefficients?

Independent addendum to the [review](conditional.md) of the [corrected proof](../notes/conditional.md). Both results here are for an adaptive short-divisor comparison. They concern that method, without a conclusion for the signed prime-pair sum.

Use $q=729$, $\mathcal M_t$ the monic polynomials of degree $t$, $\varepsilon=\pm1$, $n=s+u$, $.599n<r,s<.884n$, $a=n-r$, $0\le k\le u$, $S=s-k$, $v=u-k$. Put $h_*=r-n/2-k=(S+v)/2-a$. Define
\[
 N_D(P)=\mathbb E_{B\in\mathcal M_u}\#\{H\mid BP-\varepsilon:\deg H=r,\ D\mid H\},
 \quad p_m(P)=q^{-m}\#\{A\in\mathcal M_m:(A,P)=1\},
\]
\[
 Z_k(P)=\sum_{D\in\mathcal M_k}
 \left|N_D(P)-q^{-k}\mathbf1_{(D,P)=1}p_a(P)\right|.
\]
This is exactly the pointwise supremum of the absolute discrepancy when each coefficient can be chosen with modulus at most one after seeing $P$. It is attained by taking the signs. The $L^2$ norm is with respect to uniform $P\in\mathcal M_s$. These choices are independent of the sampled $B$ given $P$. There is no other hit weight or coprimality mask in $Z_k$.

## 1. A sufficient asymmetric range

Assume $a\le S$. The proof of (26) gives the sharper bound
\[
 \|Z_k\|_2\ll_q (s+1)^{3/2}q^{-\min(u-k,s-u)/2}+q^{-h_*}. \tag{1}
\]
For a fixed reduced denominator $G\mid A$ of degree $j\le v$ the number of terms in the outside exclusion is at most $\tau(A/G)$, including the empty set. Every selected product uses distinct primes outside $G$. The one-representative correction for degrees above $v$ remains necessary. Thus the old estimate using $\tau(A)^2$ inside the fixed-$G$ energy can use $\tau(A/G)^2$ there. At each $j$,
\[
 q^{-a}\sum_{A\in\mathcal M_a}\sum_{G\mid A,\ \deg G=j}\tau(A/G)^2
 =\mathbb E_{\mathcal M_{a-j}}\tau^2\le\binom{a-j+3}{3}.
\]
There is no coprimality requirement in $A=G(A/G)$. The square-root small-$j$ bound is now
$2(a+1)^{3/2}q^{j-v-\min(j,S-j)/2}$
for unit weight cap in (26). The exponent increases by at least $1/2$ per degree, so this part sums geometrically to at most $2(a+1)^{3/2}q^{-\min(v,S-v)/2}/(1-q^{-1/2})$. This remains an upper bound if $a<v$. For $j>v$, sum $2q^{-v/2}$ at most $S+1$ times through $S/2$. The rest sum to at most $2q^{a-(S+v)/2}/(1-q^{-1})$. After (27) the factor $q^{-k}$ per $D$ cancels by Minkowski. This proves (1) with $S-v=s-u$. Replacing $p_a$ by $p_{r-k}$ adds $\le 2q^{-\min(a,r-k)}\sup_P\tau(P)$ by inclusion-exclusion, exponentially small in this box.

Thus for bounded coefficients the unmasked adaptive discrepancy tends to zero if
\[
 v-3\log_q n\longrightarrow+\infty,\qquad h_*\longrightarrow+\infty.
\]
Only the first condition needs logarithmic room in this proof. A $q^{o(n)}$ cap instead of 1 multiplies the bound and cannot automatically be absorbed here. This improvement does not sum over the partners in (31).

## 2. A necessary logarithmic scale near the free-monic boundary

Let $b=1/\log 2$ and $\delta_*=1-b+b\log b=0.08607133\ldots$ (natural logarithms). Fix any $\epsilon_0\in(0,\delta_*)$. Suppose
\[
 S-a\ge c n,\quad c>0\ \text{fixed},\qquad
 0\le v=u-k\le(\delta_*-\epsilon_0)\log_q n .
\]
The first hypothesis is automatic with $c=.099$ when $h_*\ge0$, since $S-a=s-n/2+h_*$. Then as $n$ grows in this range,
\[
 \boxed{\quad \mathbb E_P Z_k(P)\ \ge\
 1-\frac{2}{q-1}-n^{-\epsilon_0+o(1)} .\quad} \tag{2}
\]
The same lower bound applies to the norm and with the other center $p_{r-k}$. In particular, the extension of a general adaptive comparison to all *growing* free lengths fails even with a positive linear gap at the other boundary. For example take $n$ a multiple of 5, $r=s=4n/5$, $v=\lfloor .04\log_q n\rfloor$, $k=n/5-v$. Then $h_*=n/10+v$. This is stronger than the fixed-$m$ discreteness example in the snapshot. The range between the two logarithmic constants in (1) and (2) is unresolved here.

### Proof of a uniform divisor-incidence estimate

Use a fixed monic $B$ of degree at most $n$, a polynomial $R$ coprime to $B$ with $\deg R<S+\deg B$, and $U$ uniform on $\mathcal M_S$. Set $Y=BU+R$. We assume $S\le n$, $a\ge .116n$, $S-a\ge cn$. Then
\[
 \Pr_U(\exists\,A\mid Y,\ \deg A=a)\le n^{-\delta_*+o(1)}. \tag{3}
\]
The error is uniform in the stated data for fixed $q,c$. Here is a direct small-prime argument.

Put $L=\log n$, $M=2\lceil 50L\rceil$ and $z=\lfloor \min(a,S-a)/M\rfloor$. For large $n$, $\log z=L+O_c(\log L)$, $M$ is even and every product of at most $M$ distinct primes of degree at most $z$ fits all necessary residue lengths. Write $\omega_z$ for the number of distinct monic prime divisors of degree **at most** $z$ (this cutoff is local to this proof). For these primes,
\[
 \sum_{\deg\pi\le z}|\pi|^{-1}=\log z+O_q(1)=L+O_{q,c}(\log L).
\]
Indeed $d\pi_d=q^d+O_q(q^{d/2})$ by counting the roots of $T^{q^d}-T$. Removing the divisors of any polynomial of degree $\le 2n$ changes the sum by $O_q(\log L)$, using the same estimate through $\lceil\log_q n\rceil$ and the trivial count above. All estimates here are uniform even for very smooth $A,B$.

**High count.** For $m=\lfloor(b-1)L\rfloor$, a product of $m$ of the primes divides $Y$ with probability its inverse norm when prime to $B$, and otherwise with probability zero. This follows from uniform monics in one residue class. Thus $\mathbb E\binom{\omega_z(Y)}m\le (L+O(\log L))^m/m!$. On $\omega_z(Y)\ge bL$ divide by $\binom{\lceil bL\rceil}m$. Taking logs using $\log k!=k\log k-k+O(\log(k+2))$ yields
\[
 \Pr(\omega_z(Y)\ge bL)\le \exp((b-1-b\log b)L+O_{q,c}(\log L)).
\]

**A negative moment.** For any fixed $0<t<1$, let $W$ count the distinct small primes on a list omitting the divisors of a polynomial of degree at most $2n$. Suppose that for any at most $M$ of those primes, the simultaneous probability of occurrence is their product of inverse norms. Then
\[
 \mathbb E t^W\le n^{-(1-t)+o(1)}.
\]
Indeed truncate the expansion of $(1-(1-t))^W$ at the even order $M$. This is an upper bound by the alternating Taylor remainder, also exact if $W\le M$. After averaging, the finite polynomial equals the same truncation of $\prod_\pi(1-(1-t)/|\pi|)$ on the list. The absolute tail is at most $\sum_{\ell>M}(L+O(\log L))^\ell/\ell!<n^{-100}$ eventually, by the factorial lower bound $(\ell/e)^\ell$ and $M\ge100L$. The product is $\le\exp(-(1-t)(L+O_{q,c}(\log L)))$. This proof requires joint uniformity only through the available degrees.

**Low count with an actual divisor.** Put $\tau_a(Y)=\#\{A\in\mathcal M_a:A\mid Y\}$. For each such potential $A$ with $(A,B)=1$, divisibility fixes one class $U=U_0+AV$, $V$ uniform monic of degree $S-a$, at cost $q^{-a}$. Otherwise the hit is impossible. Given this class,
\[
 Y/A=BV+(BU_0+R)/A .
\]
For primes outside $AB$ the joint divisibility probabilities through order $M$ are exactly the required ones. On the hit, $\omega_z(Y)$ equals $\omega_z(A)$ plus the count of small prime factors of $Y/A$ outside $AB$ (no prime of $B$ divides $Y$). This is a distinct-prime identity even if $A,Y/A$ overlap. Apply the moment bound to the second count, then drop $(A,B)=1$ from the resulting nonnegative sum and apply it again to uniform $A$. Thus
\[
 \mathbb E_U \tau_a(Y)t^{\omega_z(Y)}
 \le n^{-(1-t)+o(1)}q^{-a}\!\!\sum_{A\in\mathcal M_a} t^{\omega_z(A)}
 \le n^{-2(1-t)+o(1)}.
\]
The probability of a hit with $\omega_z(Y)<bL$ is at most this last quantity times $t^{-bL}$. Taking $t=b/2\in(0,1)$ gives exponent $b-2-b\log(b/2)=b-1-b\log b=-\delta_*$ since $b\log 2=1$. Combining the high and low counts proves (3). This proof uses no statistical independence assumption between two unrestricted factorizations.

### Application to (2)

Fix $D\in\mathcal M_k$ and condition on any unit class $P=p_0+DU$. A necessary first condition for a hit is $B=b_0+DL'$ with $p_0b_0\equiv\varepsilon\bmod D$, $L'\in\mathcal M_v$. For each of these $q^v$ choices,
\[
 (BP-\varepsilon)/D=BU+(Bp_0-\varepsilon)/D .
\]
Here the constant is a polynomial of degree below $\deg B$ for $k>0$, and is coprime to $B$ by the unit shift. The class $k=0$ is absent eventually in this range. The marked hit requires a divisor of degree $a$ on this quotient. Formula (3) and a union bound give, uniformly in $D$ and the unit class,
\[
 \Pr_P(N_D(P)>0\mid P\equiv p_0\bmod D)
 \le q^v n^{-\delta_*+o(1)}\le n^{-\epsilon_0+o(1)}.
\]
Nonunit classes have no hits. Take the adaptive coefficient $\mathbf1_{(D,P)=1}\mathbf1_{N_D(P)=0}$, which uses only $P,D$ and the parameters, not the sampled $B$. It kills the raw sum. Its switched center in mean is at least $\mathbb E p_a(P)p_k(P)-n^{-\epsilon_0+o(1)}$, by the uniform support bound after summing $q^{-k}$ over $D$. Each of the two independent coprimality losses is at most $\sum_\pi|\pi|^{-2}\le1/(q-1)$ by a union bound, without requiring independence between the losses. This proves (2).

The obstruction is deliberately adversarial. It tests whether a hit is ever possible, a stronger test than merely whether $D\mid BP-\varepsilon$ is solvable. It does not approximate $\mu$, give a bound on its correlations, or contradict any fixed positive linear slack estimate. The marks in (31) weigh actual partners and are compared at least $1000\log_q n$ below the boundary, far outside (2).
