# Shift-one prime pairs over $\mathbb F_{6561}$: integrated review draft

**Ready for specialist review · 21 December 2026.** An AI-assisted audit found no gap in the deduction from the cited estimates. This is not independent verification, a Lean certificate, or a novelty claim.

 Fix $p=3$, $q=3^8=6561$, and let $d\to\infty$ through positive integers. Write $\mathcal M_j$ for the $q^j$ monic polynomials of degree $j$ in $\mathbb F_q[T]$, with $\mathcal M_0=\{1\}$. Count pairs by their first member,

$$
\pi_2(d;1)=\#\{f\in\mathcal M_d:\ f,\ f+1\text{ are irreducible}\}.
$$

Using the cited estimates as inputs, the deduction below gives

$$
\boxed{\displaystyle
\pi_2(d;1)=\mathfrak S_q(1)\frac{q^d}{d^2}
+O_q\!\left(q^{(299993/300000)d}\right),\qquad
\mathfrak S_q(1)=\prod_P\left(1-\frac{1}{(q^{\deg P}-1)^2}\right).
}
$$

Here $P$ runs over monic irreducibles. The exponent is an admissible bound for these parameters. No optimality is asserted.

## Sources and scope

- **S** denotes Will Sawin, [*Square-root cancellation for sums of factorization functions over squarefree progressions in $\mathbb F_q[t]$*, arXiv:2102.09730v2](https://arxiv.org/abs/2102.09730v2). We use Proposition 8.16 for the progression sum.
- **SS** denotes Will Sawin and Mark Shusterman, [*On the Chowla and twin primes conjectures over $\mathbb F_q[T]$*, arXiv:1808.04001v2](https://arxiv.org/abs/1808.04001v2). We use the coprime case of Proposition 4.3 for the Möbius sums and Proposition 6.2 for the main term. Theorem 4.5 is not used.

This audit checks the stated inputs against their applications and the full deduction. It does not independently verify the deep geometric estimates, certify the result in Lean, or establish novelty. The explicit bounds and equation numbers below are pinned to the linked arXiv revisions. In [SS §6.3, (6.19)–(6.25), p. 30](https://arxiv.org/pdf/1808.04001v2#page=30), we replace the use of Corollary 5.3 at (6.20) and the use of Corollary 6.1 at (6.22). We do not invoke the field-size conclusion of SS Theorem 6.3 or extend the degree range of SS Theorem 5.1.

## 1. Convolution and the outer split

Use the polynomial Möbius function $\mu$ and $\Lambda(P^a)=\deg P$ for $a\ge1$, with $\Lambda$ zero otherwise. See [S, p. 1](https://arxiv.org/pdf/2102.09730v2#page=1) and [SS (1.17)–(1.18), p. 6](https://arxiv.org/pdf/1808.04001v2#page=6). All divisors are monic. By [SS (5.7), p. 25](https://arxiv.org/pdf/1808.04001v2#page=25), $\Lambda(f)=-\sum_{M\mid f}(\deg M)\mu(M)$. Thus

$$
\mathcal T_d:=\sum_{f\in\mathcal M_d}\Lambda(f)\Lambda(f+1)
=-\sum_{k=1}^d k\sum_{M\in\mathcal M_k}\mu(M)
 \sum_{N\in\mathcal M_{d-k}}\Lambda(1+NM).
$$

The degree-zero weight vanishes. Put

$$
\theta=\frac7{10},\qquad K=\left\lfloor\frac{7d}{10}\right\rfloor,\qquad
r=d-k,\qquad \beta=\frac1{1000},\qquad \gamma=\frac{\beta}{2p}=\frac1{6000}.
$$

For $1\le k\le K$, we have $r\ge3d/10$, including equality when $10\mid d$ and $k=K$. For $K+1\le k\le d$, we have $k>7d/10$ and $0\le r<3k/7$ strictly. The small range is empty if $K=0$.

## 2. Small moduli

### Input and field condition

[S Theorem 1.2, p. 2](https://arxiv.org/pdf/2102.09730v2#page=2), with the explicit exponent from [S Proposition 8.16, pp. 69–70](https://arxiv.org/pdf/2102.09730v2#page=69), uses $0<\theta<1$ and a prime power satisfying

$$
q>4^{1/(1-\theta)}
   \left(\frac1{1-\theta}-\frac12\right)^2 e^2
   =B_\theta^2,\qquad
B_\theta=2^{\theta/(1-\theta)}\frac{e(1+\theta)}{1-\theta}.
$$

For natural numbers $n,m$ with $m\le\theta n$, monic squarefree $g\in\mathcal M_m$ and $a\in(\mathbb F_q[T]/(g))^\times$, the statement gives

$$
\left|\sum_{\substack{f\in\mathcal M_n\\f\equiv a\pmod g}}\Lambda(f)
-\frac{q^n}{\varphi(g)}\right|
\ll_{q,\theta} q^{(1-\Delta)(n-m)},\qquad
\Delta=\frac12-\log_q B_\theta>0.
$$

Here $\varphi(g)$ is the size of the unit group. The constant is uniform in $n,m,g,a$. With the chosen $\theta$,

$$
B_\theta=2^{7/3}\frac{17e}{3}=77.629264\ldots,\qquad
B_\theta^2=6026.302715\ldots<6561,\qquad
\Delta=\log_q(81/B_\theta)=0.004836178\ldots .
$$

The strict comparison also follows from $\sqrt[3]2<1.26$ and $e<2.72$, giving $B_\theta<78$. Hence $\log(81/B_\theta)>\log(27/26)>1/27$ and $\log q<9$, so $3\Delta/10>1/810$.

### Application, degree one and aggregation

Take $(n,m,g,a)=(d,k,M,1)$. For $1\le k\le K$ we have $k\le\theta d<d$. Only squarefree $M$ contribute because of $\mu(M)$, and $1$ is always a unit. The monic elements of the class of degree $d$ correspond bijectively to $N\in\mathcal M_r$ via $f=1+NM$ and $N=(f-1)/M$. Thus uniformly over these moduli,

$$
\sum_{N\in\mathcal M_r}\Lambda(1+NM)
=\frac{q^d}{\varphi(M)}+O_{q,\theta}\!\left(q^{(1-\Delta)r}\right).
$$

**Degree-one check.** The statement includes $m=1$, while [S Lemma 8.15, p. 67](https://arxiv.org/pdf/2102.09730v2#page=67) in its proof starts at $m=2$. For $M=T-a$ each value of $f(a)$ occurs $q^{h-1}$ times at every positive monic degree $h$, by varying the constant coefficient. Extend multiplicative characters of $\mathbb F_q^\times$ by zero at zero. The series $L(u,\chi)=\sum_{f\ \mathrm{monic}}\chi(f(a))u^{\deg f}$ is $1$ for nonprincipal $\chi$ and $(1-u)/(1-qu)$ for the principal character. By the Euler product, $[u^d]uL'/L$ is the $\Lambda$-weighted character sum. It is respectively $0$ and $q^d-1$. Orthogonality at $1$ gives $(q^d-1)/(q-1)$, with signed error $-1/(q-1)$. Bounded degrees $k\ge2$ are covered uniformly by the stated estimate.

Summing absolute errors with the outer weight and at most $q^k$ moduli at each degree gives

$$
|E_{\rm small}|\ll_{q,\theta}\sum_{k=1}^K kq^k q^{(1-\Delta)(d-k)}
\le d^2 q^{(1-3\Delta/10)d},\qquad
\frac{3\Delta}{10}=0.001450853\ldots .
$$

For fixed prime power $q$, integer truncation $K\ge1$ and nonzero shift $1$, [SS Proposition 6.2, (6.10)–(6.11), pp. 28–29](https://arxiv.org/pdf/1808.04001v2#page=29) gives

$$
-q^d\sum_{k=1}^K k\sum_{M\in\mathcal M_k}\frac{\mu(M)}{\varphi(M)}
=q^d\mathfrak S_q(1)+O\!\left(q^d(q-1)^{-K+o(K)}\right).
$$

The coprimality condition with the shift is automatic. The sign in the convolution cancels the minus sign in (6.11). The tail saves $(7/10)\log_q(q-1)+o(1)$ in units of $d$, with limiting value greater than $7/20$ since $q-1>\sqrt q$.

## 3. Large moduli and the two divisor ranges

### Uniform Möbius input

In SS Proposition 4.3 (PDF pp. 18–21), let $D$ be the degree of the monic variable, $m_i$ and $\ell_i$ the degrees of the monic modulus and numerator, and $v$ the number of forms. We only need coprime numerator/modulus pairs. In addition to $D\ge\epsilon m_i$, $D\ge\delta\ell_i$ and $\ell_i\ne D+m_i$, the derivatives of the rational shifts must be pairwise distinct. For $\beta=1/1000$ the geometric input gives a bound $O(q^{(1-\beta/p)D})$ with fixed-parameter constants whenever
$$
q^{1/2-\beta}>pe\,v\max\{1+2/\epsilon,\;1/\epsilon+1/\delta\}.
$$
We retain the weaker common budget $\gamma=1/6000$ in the unpartitioned variable. The strict comparison is uniform for the parameters below: $q^{1/2-\beta}/(3e)=27/(e\,3^{1/125})>9$, using $e<2.72$ and $(1.01)^{125}>3$.

### Identity and monic parametrization

Fix $K<k\le d$, $N\in\mathcal M_r$ and set $F=1+NM$ for $M\in\mathcal M_k$. Then $F$ is monic of degree $d$. Define

$$
S(k,N)=\sum_{M\in\mathcal M_k}\mu(M)\Lambda(F),\qquad
z=\lfloor4k/5\rfloor=k-\lceil k/5\rceil.
$$

We use the divisor identity in the [proof of SS Corollary 6.1, before (6.3), pp. 27–28](https://arxiv.org/pdf/1808.04001v2#page=27) with this choice of $z$. Splitting the divisor $A$ in (5.7) at $z$ gives

$$
\Lambda(F)=
-\sum_{b=1}^z b\sum_{\substack{B\in\mathcal M_b\\B\mid F}}\mu(B)
-\sum_{c=0}^{d-z-1}(d-c)
  \sum_{\substack{C\in\mathcal M_c\\C\mid F}}\mu(F/C).
$$

The first branch has $B=A$. The second has $C=F/A$, so degrees $z+1,\ldots,d$ correspond in reverse order to $c=d-z-1,\ldots,0$. There is no overlap. No squarefreeness of $C$ or coprimality between $C$ and $F/C$ is assumed.

For either $U=B$ or $C$, put $u=\deg U$ and $D=k-u$. The exact upper endpoints give

$$
\begin{aligned}
b&\le k-\lceil k/5\rceil, & k-b&\ge\lceil k/5\rceil,\\
c&\le r+\lceil k/5\rceil-1<r+k/5<22k/35, &
k-c&>13k/35 .
\end{aligned}
$$

Here $\lceil k/5\rceil-1<k/5$ also holds when $5\mid k$. For $k\ge6$ both free degrees are at least two. If $k\le5$ in this range, then $d<10k/7\le50/7$, so $d\le7$ and the trivial bound $|S(k,N)|\le dq^k$ covers all such terms. We work with $k\ge6$ below.

Divisibility by $U$ forces $(U,N)=1$ since $F-NM=1$. Conversely, for each such monic $U$, let $R_U$ be the reduced remainder of $-N^{-1}\bmod U$ when $u>0$ and put $R_1=0$. Define

$$
L_U=TU+R_U,\qquad M=L_U+hU,\qquad h\in\mathcal M_{k-u}.
$$

Then $L_U$ is monic of degree $u+1<k$, $(L_U,U)=1$, and $1+NL_U$ is divisible by $U$. The formula gives precisely the desired monic $M$ of degree $k$, with inverse $h=(M-L_U)/U$. For $U=1$ this is the translation $M=T+h$. With $H_C=(1+NL_C)/C$ we obtain $F/C=H_C+hN$. Consequently $S(k,N)=S_B+S_C$ with

$$
\begin{aligned}
S_B&=-\sum_{b=1}^{z} b
\sum_{\substack{B\in\mathcal M_b\\(B,N)=1}}\mu(B)
\sum_{h\in\mathcal M_{k-b}}\mu(L_B+hB),\\
S_C&=-\sum_{c=0}^{d-z-1}(d-c)
\sum_{\substack{C\in\mathcal M_c\\(C,N)=1}}
\sum_{h\in\mathcal M_{k-c}}\mu(L_C+hC)\mu(H_C+hN).
\end{aligned}
$$

### Direct and complementary branches

$k>\lfloor 7d/10\rfloor$, $r=d-k$, and $z=\lfloor 4k/5\rfloor$. In the direct branch set $D=k-b$ for $1\le b\le z$. The numerator $L_B=TB+R_B$ is monic, has degree $b+1$, and is coprime to $B$ since $NR_B\equiv-1\bmod B$. For $k\ge6$, $D\ge2$, $D\ge b/4$, and $D\ge(b+1)/5$. Use the one-form case of Proposition 4.3 with $(\epsilon,\delta,\beta)=(1/4,1/5,1/1000)$. Its field-size constant $1/\min(\epsilon/(\epsilon+2),\epsilon\delta/(\epsilon+\delta))$ is $9$, and $(3e\cdot9)^{2/(1-2\beta)}<6561$, where $e$ here is Euler's number.

In the complementary branch write $D=k-c$ for $0\le c\le d-z-1$. Here $D>13k/35$ and $\max(c,r)<22D/13$. The two forms are $L_C+hC$ and $H_C+hN$, with $CH_C-NL_C=1$. Bounded $D<500$ forces bounded $d$ and can be absorbed into the fixed-field error. Otherwise take $m=\lfloor D/500\rfloor\ge1$, $D'=D-m$, and choose a monic irreducible $\pi$ of degree $m$ not dividing $CN$. Indeed $\deg(CN)<3000m$, and the number of degree-$m$ primes is greater than $3000$: for $m=1$ it is $q$, and for $m\ge2$ the finite-field factorization of $T^{q^m}-T$ gives a lower bound $q^m/(2m)$.

Write $h=u+\pi(T+g)$ with $\deg u<m$ and $g$ monic of degree $D'$, a bijection by division by $\pi$. The new moduli are $C\pi,N\pi$; the new numerators are $L_C+(u+\pi T)C$ and $H_C+(u+\pi T)N$. Both numerators are monic of degree one more than their modulus. They are coprime to their moduli except for at most two values of $u$, one from each condition modulo $\pi$. The difference of the two numerator/modulus ratios is $1/(CN\pi)$; its derivative is nonzero because $\pi\nmid CN\pi'$. For the remaining $u$, apply the two-form coprime case of Proposition 4.3 with $\epsilon'=6487/11013$, $\delta'=6487/11026$, and $\beta=1/1000$. These follow from $D\le500D'/499$, $m\le D'/499$, and $D'\ge499$. The field-size constant $2/\min(\epsilon'/(\epsilon'+2),\epsilon'\delta'/(\epsilon'+\delta'))=57026/6487<9$, so the same field check works. Summing over $u$ gives
$$
O_q\big(q^{m+(1-1/3000)D'}+2q^{D'}\big)
=O_q\big(q^{(1-499/1500000)D}\big).
$$
This is stronger than $O_q(q^{(1-1/6000)D})$, the saving budget used in the original draft. The bounded direct-branch cases $k<6$ likewise have bounded $d$.


In the complementary branch, the leading numerator degrees are one above the new modulus degrees, so the prohibited equality cannot occur since $D'\ge499$. The two modulus/numerator degree ratios are bounded by $11013/6487$ and $11026/6487$ respectively, using $D\le500D'/499$, $m\le D'/499$, and $1\le D'/499$. Coprimality at the old moduli follows from $CH_C-NL_C=1$; at the new prime there is exactly one excluded residue per equation, possibly the same residue. The derivative condition follows since $CN\pi$ has valuation one at $\pi$ (so it is not a cube in $\mathbb F_q(T)$). The cases $C=1$ or $N=1$ are covered without change. For each excluded residue, the trivial bound is $q^{D'}$, not a cancellation estimate. For $D<500$ the inequality $D>13k/35$ bounds $k$ and thus $d$; one fixed-field constant absorbs these cases.

## 4. Summation and exact error exponents

Every free degree satisfies $D\ge k/5>7d/50$, so the bounds just proved apply uniformly as $d\to\infty$. The constants in what follows may absorb the fixed parameters. For each degree there are at most $q^b$ or $q^c$ divisors to sum over. Using $|\mu(B)|\le1$ and retaining both degree weights gives

$$
\begin{aligned}
|S_B|&\ll\sum_{b=1}^{z} b q^b q^{(1-\gamma)(k-b)}
\ll_q d\,q^{k-\gamma k/5},\\
|S_C|&\ll\sum_{c=0}^{d-z-1}(d-c)q^c q^{(1-\gamma)(k-c)}
\ll_q d\,q^{k-13\gamma k/35}.
\end{aligned}
$$

Indeed, bound the weight by $d$ and sum $q^k q^{-\gamma D}$ over consecutive $D$ starting at its minimum. This costs at most the fixed factor $(1-q^{-\gamma})^{-1}$ over the first term. In the outer sum there are $q^{d-k}$ choices for $N$ and a further weight $k\le d$. A second geometric summation, now over $k\ge K+1>7d/10$, gives

$$
\begin{aligned}
|E_B|&\ll_q d^2q^d\sum_{k=K+1}^{d}q^{-\gamma k/5}
\ll_q d^2 q^{(1-7/300000)d},\\
|E_C|&\ll_q d^2q^d\sum_{k=K+1}^{d}q^{-13\gamma k/35}
\ll_q d^2 q^{(1-13/300000)d}.
\end{aligned}
$$

The ratios $q^{-\gamma/5}$ and $q^{-13\gamma/35}$ are fixed and below one. The exponents saved are $\gamma(7/10)/5=7/300000$ and $\gamma(7/10)(13/35)=13/300000$. Combining with §2 gives

$$
\begin{aligned}
|\mathcal T_d-q^d\mathfrak S_q(1)|
&\ll_q d^2q^{(1-3\Delta/10)d}
 +q^d(q-1)^{-K+o(K)}
 +d^2q^{(1-7/300000)d}
 +d^2q^{(1-13/300000)d}\\
&\ll_q d^2q^{(299993/300000)d}.
\end{aligned}
$$

The direct branch controls this bound. For the weighted sum a pure exponential error $O_{q,\eta}(q^{(1-\eta)d})$ follows for each $0<\eta<7/300000$. At the displayed endpoint the weighted estimate retains $d^2$.

## 5. Removing prime powers

Since $d\ge1$, translation by $1$ permutes $\mathcal M_d$. Each irreducible pair contributes exactly $d^2$ to $\mathcal T_d$. Every remaining nonzero term has at least one member in

$$
\mathcal H_d=\{P^a:\ P\text{ monic irreducible},\ a\ge2,\ a\deg P=d\}.
$$

For each possible degree $j\le\lfloor d/2\rfloor$ there is at most one possible exponent $a=d/j$, and at most $q^j$ bases. Thus $|\mathcal H_d|\le\sum_{j=1}^{\lfloor d/2\rfloor}q^j\ll_q q^{d/2}$. The union of the two exceptional sets has size at most $2|\mathcal H_d|$, even when both entries are proper prime powers. Each product of weights is at most $d^2$, so

$$
0\le\mathcal T_d-d^2\pi_2(d;1)\le2d^2|\mathcal H_d|\ll_q d^2q^{d/2}.
$$

Dividing by $d^2$ now cancels the full polynomial factor in the preceding estimate,

$$
\pi_2(d;1)=\mathfrak S_q(1)\frac{q^d}{d^2}
+O_q\!\left(q^{(299993/300000)d}+q^{d/2}\right)
=\mathfrak S_q(1)\frac{q^d}{d^2}+O_q\!\left(q^{(299993/300000)d}\right).
$$

This also gives an error $O_{q,\eta}(q^{(1-\eta)d}/d^2)$ for every $0<\eta<7/300000$. The product in the opening display agrees with [SS (1.4), pp. 1–2](https://arxiv.org/pdf/1808.04001v2#page=1) because for $Q=q^{\deg P}$ each factor is $(1-2/Q)/(1-1/Q)^2=1-(Q-1)^{-2}$. It is positive, and the sum of the deviations from $1$ is at most $\sum_{j\ge1}q^j/(q^j-1)^2<\infty$. Thus the constant is strictly positive and the relative error tends to zero.

## Appendix: local audit of the coprime analytic input

Let $q$ be odd, $d\ge1$, $M$ monic of degree $m_0$, $J$ monic squarefree, $a$ arbitrary, and $\lambda\in\mathbb F_q^\times$. The number of polynomials $f$ of degree $<d$ such that
$$
M^2 f+a=\lambda JY^2
$$
for a monic $Y$ is at most $2^{\omega(M)}q^{\lceil d/2\rceil}$, where $\omega(M)$ counts distinct prime divisors. In particular, $J$ need not be coprime to $M$.

**Proof.** If there is a solution, fix one $(f_0,Y_0)$. Subtraction gives $M^2(f-f_0)=\lambda J(Y-Y_0)(Y+Y_0)$. For each $P^b\Vert M$, squarefreeness gives
$$
v_P(Y-Y_0)+v_P(Y+Y_0)\ \ge\ 2b-1
$$
when $Y\ne Y_0$. Thus one of $Y\pm Y_0$ is divisible by $P^b$, even when $P\mid J$ or $P\mid Y_0$. The same residue-class conclusion holds for $Y=Y_0$. The Chinese remainder theorem gives at most $2^{\omega(M)}$ classes for $Y\bmod M$. Because $Y,Y_0$ are monic and the characteristic is odd, $\deg(Y+Y_0)\ge\deg(Y-Y_0)$. Taking degrees after subtraction shows $\deg(Y-Y_0)\le m_0+\lfloor(d-1)/2\rfloor$. In each occupied residue class the difference from a fixed valid representative is $M$ times a polynomial of degree at most $\lfloor(d-1)/2\rfloor$. This allows at most $q^{\lceil d/2\rceil}$ choices per class. Each $Y$ determines at most one $f$. ∎

For the use at (4.29), $M=M_1$, $f=r'$, and $a=a_1'M_1-a_1M_1'$ in the paper's notation. Zero discriminant contributes zero before the characters are formed. In a nonzero principal fiber, the paper's conductor argument restricts $J$ to squarefree divisors of $M_1Q$, with $Q$ as in (4.28), and $r\mapsto r'$ is injective on the chosen representatives. Thus over all $\lambda,J$ the count is at most $(q-1)4^{\omega(M_1Q)}q^{\lceil d/2\rceil}$. Uniformly for $\deg(M_1Q)=O(d)$ at fixed $q$, $\omega(M_1Q)=o(d)$: split the primes at a fixed degree cutoff and then let the cutoff grow. Including the $q^{\lceil d/p\rceil}$ elements per derivative fiber yields $q^{(1/2+1/p)d+o(d)}$, within the $q^{(1-\beta/p)d}$ budget for the parameters above.


For the nonprincipal branch, SS (4.14), (4.20)–(4.27) group derivative representatives by the degree $\ell$ of the squarefree shared part. Large $\ell$ is already bounded by (4.14). For small $\ell$, fixing its residue leaves an interval of dimension at most $t=\lceil D/3\rceil$. The remaining moduli are pairwise coprime, squarefree and coprime to the shared part, so the combined character in (4.23) is a character on their squarefree product $E$. This is the nonprincipal branch only. With $A=v\max\{1+2/\epsilon,1/\epsilon+1/\delta\}$, the degree cap in (4.24) is $\deg E\le AD$, so $t\ge (3A)^{-1}\deg E$. SS Corollary 2.7 applies also when the actual interval is shorter than this cutoff: the bound uses the longer comparison length $t$, not $t-\ell$. The same strict field inequality allows a fixed $\beta'>\beta$ before summing. The residue sum costs at most $q^\ell$, offset by the $q^{-\ell}$ in the derivative-representative count for small $\ell$. The subexponential counting loss and the number of degrees are absorbed by the slack from $\beta'>\beta$. If the derivative numerator $M_i^2r'+a_i'M_i-a_iM_i'$ is zero, then $F_i=a_i+M_i(r+s^3)$ divides $F_i'$ because it is coprime to $M_i$; hence $F_i'=0$. Each such positive-degree form is a cube and has zero Möbius weight. No new short-interval theorem is claimed here.

**Audit status.** The upstream convolution, small-modulus estimate (with a separate degree-one check), both large-modulus ranges, singular-series truncation, and prime-power removal have been checked at the level of this deduction. The source analytic estimates remain cited inputs, not independently reproduced proofs. This draft does not address $q=729$, resolve the independent preprint audit, or claim priority.
