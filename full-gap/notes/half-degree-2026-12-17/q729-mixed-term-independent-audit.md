# Independent audit of the mixed terms at $q=729$

**Status:** Working calculation for the full monic problem at $q=729$. The checks here are separate AI-assisted reviews within the project. The analytic inputs are taken from the cited papers; these notes are not a Lean formalization or a human peer review. The full asymptotic remains open. No novelty claim is made.

**Verdict — §4 passes.** For [the half-degree draft](./q729-half-degree-mixed.md), (7) is exact and (1) holds throughout the mixed range, including $m>33(d-e)/40$. There is no need for §3's estimate or for §5. The external input here is [Will Sawin, arXiv:2102.09730v2, Definition 1.6 and the constants on p. 5](https://arxiv.org/pdf/2102.09730v2#page=5), with [Theorem 1.7 on p. 6](https://arxiv.org/pdf/2102.09730v2#page=6) taken as given.

## What is inside the absolute value

Write $\mathcal M_k$ for the monics of degree $k$, $h=d/2$, $w(j)=(h-j)_+$, $N=d-e$, and $A_N(G)=\sum_{B\mid G,\ \deg B=N}\mu(B)$ with monic divisors. For $\sigma=\pm1$ put

$$
U_{D,\sigma}(e)
=\sum_{\substack{G\in\mathcal M_d\\G\equiv\sigma\bmod D}} A_N(G)
=\sum_{\substack{E\in\mathcal M_e\\(E,D)=1}}
  \ \sum_{\substack{B\in\mathcal M_N\\ B\equiv\sigma E^{-1}\bmod D}}\mu(B).
$$

Indeed $G=EB$ and the residue is a unit. For $D=1$ the congruence is vacuous. Taking $G=F+1$ gives the plus sign for $K(F)H(F+1)$, while $G=F$ gives the minus sign for $H(F)K(F+1)$. Each mixed expectation is the corresponding sum below with $|U|$ replaced by $\mu(D)U$. I obtain, for each sign,

$$
q^{-d}\sum_{0\le m,e<h}w(m)w(e)
\sum_{\substack{D\in\mathcal M_m\\D\ {\rm squarefree}}}
|U_{D,\sigma}(e)|\ll d\,2^{-d/2}. \tag{A}
$$

Thus the **degree** $e$ is summed outside the absolute value. The **polynomials** $E$ of that degree are summed inside it. There is no assertion here with an absolute value for every $E$.

## Frobenius trace and applicability

Put $\rho=\operatorname{Ind}_{S_N\times S_e}^{S_d}(\operatorname{sgn}_N\boxtimes\mathbf1_e)$. By Frobenius reciprocity the space in Definition 1.6 is Frobenius-equivariantly isomorphic to
$(V_G\otimes(\operatorname{sgn}_N\boxtimes\mathbf1_e))^{S_N\times S_e}$, where $V_G$ has the ordered root tuples as basis. A block orbit specifies two root multisets. Only orbits fixed by Frobenius contribute trace, one orbit per rational monic factorization $G=BE$ of degrees $N,e$.

The stabilizer is the product of the permutation groups on equal roots **within each block**. The twisted invariant space of an orbit is zero if $B$ has a repeated root, and one-dimensional otherwise. On a surviving fixed line Frobenius acts by the sign on the $N$ roots of $B$, namely $(-1)^{N-\omega(B)}=(-1)^N\mu(B)$, where $\omega$ counts distinct primes. Repetitions in $E$ are harmless. Swapping copies across blocks is outside the subgroup, and identical copies are unlabeled. For instance $G=P^2$ with $N=e=\deg P$ gives just one split $P\cdot P$. Hence $F_\rho(G)=(-1)^N A_N(G)$ for all $G$.

The field is finite, $D$ is squarefree because of $\mu(D)$, $\sigma$ is a unit, and Sawin's $n=d\ge m\ge1$. The induced complex representation is allowed to be reducible. With $U_D^0(e)=\phi(D)^{-1}\sum_{G\in\mathcal M_d,\ (G,D)=1}A_N(G)$, the common sign drops out and the theorem gives

$$
|U_{D,\sigma}(e)-U_D^0(e)|
\le 2(C_1+27C_2)q^{(d-m)/2}.
$$

The exponent uses $d$ even when $N-m$ is small.

## Recomputing the constants

Use $u,v$ for $N,e$ and $j$ for Sawin's removed degree. In [Lemma 8.14, equations (51)–(56), pp. 66–67](https://arxiv.org/pdf/2102.09730v2#page=66), our representation is the $k=N$ summand of $\rho'$. Sawin halves the full sum because $\rho'$ contains two copies of his aggregate representation. No halving applies to one summand.

Let $\partial_r$ mean one derivative in each of $r$ diagonal entries, then evaluation at all ones. Set
$P_r=\prod_{a=1}^r\frac{1+v\lambda_a}{1-u\lambda_a}$.
The sign twist in $V_\rho$ cancels the sign on the first block and puts it on the second. This gives $\operatorname{Sym}^N\mathbb C^{m-1}\otimes\bigwedge^e\mathbb C^{m-1}$, with trace $[u^Nv^e]P_{m-1}$. The order of powers matters here. In the full sum before (55), exchanging $k$ and $d-k$ leaves the sum unchanged. Each differentiated factor becomes $(u+v)/(1-u)^2$. Thus for $m\ge2$,

$$
C_2=[u^Nv^e]\frac{(u+v)^{m-1}}{(1-u)^{2m-2}}
=\binom{m-1}{e}[u^{d-m+1}](1-u)^{-(2m-2)}
=\binom{m-1}{e}\binom{d+m-2}{2m-3}.
$$

For $V_\rho^j$ the twist acts only on the $d-j$ retained places. In the model $\rho=\bigwedge^N\mathbb C^d$ of oriented $N$-subsets, splitting off $j$ places gives one summand for each number $a$ of selected places removed. The $S_j$-invariants of $\bigwedge^a\mathbb C^j$ have dimension one for $a=0$ or $a=1\le j$, and vanish for $a\ge2$ by a transposition. The retained factors are $\operatorname{Sym}^{N-a}\mathbb C^m\otimes\bigwedge^{e-j+a}\mathbb C^m$, with negative degrees omitted. Consequently the trace is $[u^Nv^ez^j]L$ for

$$
L=\frac{1+zu}{1-zv}P_m.
$$

Coefficientwise in $u,v$ this is polynomial in $z$. The two signed sums defining $C_1$ give
$[u^Nv^e](\partial_m L(-1,\lambda)-[s^m]L(-1+s,\mathbf1))$,
since $[s^m](-1+s)^j=(-1)^{j-m}\binom jm$ for $j\ge m$. The coefficient operation already includes the Taylor factorial. Expanding $(1-u+su)/(1+v-sv)$ gives $(u+v)v^{m-1}/(1+v)^{m+1}$ at $s^m$. Thus the series for $C_1$ is

$$
\begin{aligned}
\frac{(u+v)^m}{(1+v)(1-u)^{2m-1}}
-\frac{(u+v)v^{m-1}}{(1+v)(1-u)^m}
&=\sum_{i=0}^{m-2}\frac{u v^i(u+v)^{m-1-i}}{(1-u)^{2m-1-i}}.
\end{aligned}
$$

This uses $(u+v)-v(1-u)=u(1+v)$. Extracting $v^e$ leaves the same numerator power $u^{m-e}$ in each surviving term. Therefore

$$
C_1=\sum_{i=0}^{\min(e,m-2)}
\binom{m-1-i}{e-i}[u^{d-m}](1-u)^{-(2m-1-i)}
=\sum_{i=0}^{\min(e,m-2)}
\binom{m-1-i}{e-i}\binom{d+m-2-i}{2m-2-i}.
$$

These are (7), with inadmissible binomials zero. For $m=1$ the two series terms cancel and $P_0=1$ has no positive-degree coefficient. Both constants vanish. More generally $e\ge m\ge1$ gives zero discrepancy, also clear by counting monic $E$ in each unit class for fixed coprime $B$. For $m=0$ use $U_{1,\sigma}(e)=q^e[x^N](1-qx)$ directly. This vanishes for $d\ge2$ in the mixed range, and $d=1$ is bounded.

**Source cross-check.** Setting $u=v=x$ sums over all splits at fixed $d>0$. The resulting series agree with the rational expressions for $2C_1,2C_2$ of Sawin's aggregate representation in [the proof of Lemma 8.15, pp. 68–69](https://arxiv.org/pdf/2102.09730v2#page=68). In the final binomial equalities there, the top and bottom indices each exceed the correct index by two. After removing the common power of two, $[x^d]x^{m-1}(1-x)^{-(2m-2)}=\binom{d+m-2}{2m-3}$, whereas p. 68 prints $\binom{d+m}{2m-1}$. Likewise the $i$th term on p. 69 needs $\binom{d+m-2-i}{2m-2-i}$. The printed binomials still give upper bounds since the complementary indices stay fixed. The draft's (7) uses the correct indices.

## Normalization and endpoint

**Unit average.** Coprimality of $EB$ with $D$ separates. There are at most $q^e$ choices for $E$, and the coprime Möbius sum for $B$ is
$[x^N](1-qx)\prod_{P\mid D}(1-x^{\deg P})^{-1}$ by the reciprocal zeta identity. Cauchy's bound at radius $1/2$ gives at most $(1+q/2)2^{N+m}$ in modulus. Using $\phi(D)\ge q^m(1-1/q)^m$ gives

$$
q^{m-d}|U_D^0(e)|\ll_q (2/q)^N\big(2/(1-1/q)\big)^m
\le \left(\frac{2\sqrt2}{27(1-1/q)}\right)^d.
$$

This confirms (5) using $N\ge d/2$ and the loose bound $m\le d$. Its base is below $2^{-1/2}$, so $O(d^4)$ for the weights and degree pairs is harmless.

**Discrepancy.** Write $k=d-m$ and $b=d+m-2$. The second binomial in $C_1$ is $\binom{b-i}{k}\le\binom bk$. For $e<m$ the sum of the first binomials is at most $\sum_{i=0}^e\binom{m-1-i}{m-1-e}=\binom me$. For $e\ge m$ it is zero. Hence

$$
\sum_{e<h} C_1\le 2^m\binom bk,\qquad
\sum_{e<h} C_2\le 2^{m-1}\binom b{k+1}.
$$

For $m\ge2$ and any fixed $t>0$, writing $\Delta_D(e)=U_{D,\sigma}(e)-U_D^0(e)$, the moduli sum in (A) at fixed $m$ costs

$$
\begin{aligned}
q^{-d}\sum_{\substack{D\in\mathcal M_m\\D\ {\rm squarefree}}}
  \sum_{e<h}|\Delta_D(e)|
&\le q^{m-d}\max_{D\ {\rm squarefree},\ \deg D=m}\sum_{e<h}|\Delta_D(e)|\\
&\le 2\cdot27^{-k}\left(2^m\binom bk+27\cdot2^{m-1}\binom b{k+1}\right)\\
&\le \frac{2(1+27/(2t))}{(1+t)^2}\,
  2^m(1+t)^{d+m}(27t)^{-k}.
\end{aligned}
$$

Here $q^{m-d}q^{k/2}=27^{-k}$ and $\binom b\ell\le(1+t)^bt^{-\ell}$. No further count of $D$, $E$ or $e$ is due. At $t=1/2$ the last line equals

$$
\frac{224}{9}\,9^{-d}(81/2)^m
=\frac{224}{9}\,2^{-d/2}(81/2)^{m-h}.
$$

Use $w(e)\le h$ once. Both degrees range from $0$ to $\lfloor(d-1)/2\rfloor$. For even $d$, $h-m$ runs through $1,2,\ldots,h$ and the omitted midpoint has zero weight. For odd $d$ the gaps are $1/2,3/2,\ldots,h$. In either case $\sum_{m<h}(h-m)(2/81)^{h-m}=O(1)$. This proves (A) and hence (1) uniformly, even at the smallest gaps $N-m=2$ for even $d$ and $N-m=1$ for odd $d$.

## What follows for the reduction

For $d>0$, $w(j)-w(d-j)=h-j$ and Möbius inversion give $K-H=\Lambda$, including prime powers. In $K\times K$ the two divisor degrees sum to less than $d$, so CRT gives the coefficients of $\prod_P(1-(x/q)^{\deg P}-(y/q)^{\deg P})$. Removing $(1-x)(1-y)$ leaves the draft's $\mathcal P$, analytic on a neighborhood of $|x|,|y|\le2$ since $\sum_{\ell\ge1}(4/q)^\ell/\ell$ converges. Moving both differences to the weights changes evaluation of $\mathcal P(1,1)$ only in coefficient tails with at least one index $\ge\lfloor h\rfloor$. Cauchy's bound makes this $O(2^{-h})$. Thus (9) follows,

$$
\mathbb E_d\Lambda(F)\Lambda(F+1)
=\prod_P\left(1-\frac1{(q^{\deg P}-1)^2}\right)
+\mathbb E_d H(F)H(F+1)+O(d\,2^{-d/2}).
$$

This leaves the **full** $H\times H$ term. The desired limit is equivalent to that term being $o(1)$. This audit does not bound it, validate any §5 deletion, or certify (2).

**Independent finite checks.** As a check on the algebra, I projected onto invariants by averaging permutation characters over $S_{d-j}\times S_j$, using $[t^N]\det(I+t\pi)$ for the oriented-subset character and $\prod_{c}\sum_a\lambda_a^{|c|}$ over retained cycles $c$ for the tensor trace. Applying the signed sums on p. 5 matched both constants in all 1,632 triples $1\le m\le d\le16$, $0\le e\le d$. Averaging the same oriented-subset character over the Frobenius coset of the tuple stabilizer gave $(-1)^N A_N$ for every $N$ in all 217 multisets of prime degrees and multiplicities of total degree 1 through 8.
