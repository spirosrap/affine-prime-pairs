# Shift one over $\mathbb F_{729}$ by splitting at half the degree

**Status:** Working calculation for the full monic problem at $q=729$. The checks here are separate AI-assisted reviews within the project. The analytic inputs are taken from the cited papers; these notes are not a Lean formalization or a human peer review. The full asymptotic remains open. No novelty claim is made.

Let $q=729$, let $\mathcal M_j$ denote the monic polynomials of degree $j$ in $\mathbb F_q[T]$, and use monic divisors throughout. Write $\mathbb E_d=q^{-d}\sum_{F\in\mathcal M_d}$, $h=d/2$ and
$$
 A_j(F)=\sum_{\substack{D\mid F\\ \deg D=j}}\mu(D),
 \qquad C_d(a,b)=\mathbb E_d A_a(F)A_b(F+1).
$$
The von Mangoldt weight is $\Lambda(P^k)=\deg P$ for a monic irreducible $P$ and $k\ge1$, and zero otherwise. All decay statements are for $d\to\infty$ at this fixed $q$.

## Result and remaining estimate

With $K,H$ defined below, the two mixed terms satisfy
$$
 \left|\mathbb E_d K(F)H(F+1)\right|
 +\left|\mathbb E_d H(F)K(F+1)\right|
 \ll d\,2^{-d/2}. \tag{1}
$$
In fact the bound holds after taking absolute values **for each pair of degrees**, even with absolute values over the individual squarefree moduli on the $K$ side. The average over the small cofactor on the $H$ side must be kept inside. Section 4 proves this using Sawin's general factorization theorem with two degrees tracked separately.

For a further reduction of $H\times H$, put
$$
 \mathcal R_d=\left\{(a,b)\in\{0,\ldots,d\}^2:
 \min(a,b)>\tfrac35d,\quad
 40\min(a,b)>33\max(a,b),\quad
 a+b<\tfrac{63}{40}d\right\}.
$$
Then for some $c>0$,
$$
\begin{aligned}
 \mathbb E_d\Lambda(F)\Lambda(F+1)
 &=\mathfrak S+
 \sum_{(a,b)\in\mathcal R_d}(a-h)(b-h)C_d(a,b)
 +O(\exp(-cd)),\\
 \mathfrak S&=\prod_P\left(1-\frac{1}{(q^{\deg P}-1)^2}\right).
\end{aligned} \tag{2}
$$
The double sum in (2) is **unresolved**. Proving that it is $o(1)$ is the missing estimate for the limit. It includes degrees near $a=b=0.7d$. Sections 1–4 establish (1) and the reduction to $H\times H$ independently of the additional character-sum argument in §5.

## 1. The exact split, including prime powers

For $d>0$ set $w(j)=(h-j)_+$ and
$$
 K(F)=\sum_{D\mid F}\mu(D)w(\deg D),\qquad
 H(F)=\sum_{E\mid F}\mu(F/E)w(\deg E).
$$
Reindexing $H$ by $D=F/E$ gives $w(j)-w(d-j)=h-j$. Thus
$$
 K(F)-H(F)=\sum_{D\mid F}\mu(D)(h-\deg D)
 =\sum_{D\mid F}\mu(D)\deg(F/D)=\Lambda(F).
$$
The middle equality uses $\sum_{D\mid F}\mu(D)=0$. The last follows from $\deg G=\sum_{B\mid G}\Lambda(B)$ by inversion. For $F=P^k$ only $1,P$ contribute in the reindexed sum, giving $h-(h-\deg P)=\deg P$ for every $k$. In particular
$$
 K=\sum_{j<h}(h-j)A_j,\qquad
 H=\sum_{j>h}(j-h)A_j.
$$
A degree exactly at the midpoint carries zero weight.

## 2. The $K\times K$ term

If $m,n<h$, then $m+n<d$. The conditions $D\mid F$, $B\mid F+1$ are incompatible for $(D,B)\ne1$. For coprime monic $D,B$ of degrees $m,n$, CRT gives exactly $q^{d-m-n}$ choices of monic $F$. Thus $C_d(m,n)$ in this range is the coefficient of $x^my^n$ in
$$
 \prod_P\big(1-(x/q)^\ell-(y/q)^\ell\big)
 =(1-x)(1-y)\mathcal P(x,y),\qquad \ell=\deg P,
$$
where
$$
 \mathcal P(x,y)=
 \prod_P\left(1-\frac{(xy)^\ell}
 {q^{2\ell}(1-(x/q)^\ell)(1-(y/q)^\ell)}\right).
$$
This follows by extracting the two reciprocal zeta factors, initially near zero. The latter product converges normally on $|x|,|y|\le R$ for each $1<R<\sqrt q=27$, since there are at most $q^\ell/\ell$ primes of degree $\ell$.

Write $p_{ij}=[x^iy^j]\mathcal P$. Moving both differences onto the weights gives exactly
$$
 \mathbb E_d K(F)K(F+1)=
 \sum_{i,j\ge0}p_{ij}\big(w(i)-w(i+1)\big)\big(w(j)-w(j+1)\big).
$$
Each difference is $1$ up to $i+1\le h$, then $1/2$ if $i<h<i+1$, then zero. Cauchy's bound $|p_{ij}|\ll_R R^{-i-j}$ controls the discarded tails. Consequently the answer is $\mathcal P(1,1)+O_R(R^{-d/2})=\mathfrak S+O_R(R^{-d/2})$.

## 3. Fixing both small divisors and auditing the cutoff

Let $N=d-e$ and $\sigma=\pm1$. Define
$$
 T_\sigma(m,e)=q^{-d}\sum_{D\in\mathcal M_m}\mu(D)
 \sum_{\substack{E\in\mathcal M_e\\(D,E)=1}}
 \sum_{\substack{B\in\mathcal M_N\\ B\equiv \sigma E^{-1}\bmod D}}\mu(B).
 \tag{3}
$$
For the unit modulus the congruence is vacuous. For $K(F)H(F+1)$ put $G=F+1=EB$, so $G\equiv 1\bmod D$ and $C_d(m,N)=T_+(m,e)$. For $H(F)K(F+1)$ put $G=F=EB$, so $G\equiv-1\bmod D$ and $C_d(N,m)=T_-(m,e)$. Both have weights $w(m)w(e)$ for $m,e<h$. These are two applications of the estimate, with no symmetry assumption on monics. Only squarefree $D$ contribute.

**Source check.** In [Sawin, arXiv:2102.09730v2, proof of Proposition 8.3, p. 57](https://arxiv.org/pdf/2102.09730v2#page=57) the two printed binomials are
$$
 \binom{N+m-2}{2m-2},\qquad \binom{N+m-3}{2m-3}.
$$
The cited [Lemma 8.2, p. 56](https://arxiv.org/pdf/2102.09730v2#page=56) gives, for $N\ge m\ge2$, the following bound for the innermost sum in (3), with $L=N-m$,
$$
 q^{L/2}\binom{N+m-2}{2m-2}
 +q^{(L+1)/2}\binom{N+m-2}{2m-3}. \tag{4}
$$
The second upper index in (4) is confirmed by $[u^N]u^{m-1}(1-u)^{-2(m-1)}$. I use (4). Both binomials printed on p. 57 are at most $\binom{N+m}{2m}$. For the second one in (4) that literal comparison can fail, for example $21>9$ at $(N,m)=(5,4)$. A constant loss suffices below.

For $m\le(33/40)N$ we have $N+m\le(73/7)L$. Set $t=7/66$. The complementary indices in (4) are $L,L+1$, so for $j=0,1$,
$$
 \binom{N+m-2}{L+j}
 \le (1+t)^{N+m-2}t^{-L-j}
 \le t^{-j}\mathcal B^L,\qquad
 \mathcal B=\left(\frac{73^{73}}{66^{66}7^7}\right)^{1/7}.
$$
Here $\mathcal B^2=727.771551598\ldots<729$, equivalently $73^{73}<27^7\,66^{66}\,7^7$ by integer comparison. This uses the binomial estimate directly, before the coarser simplification in Proposition 8.3.

For $m=0$ the sum of $\mu$ has generating series $1-qz$. For $m=1$ every unit class has sum $-1$ in each degree $N\ge1$, since all nonprincipal characters have $L$-series $1$ by uniformity of positive-degree monics, and the principal reciprocal series is $(1-qz)/(1-z)$. Thus small moduli cause no loss.

The $q^{m+e}$ possible pairs in (3) cost $q^{-L}$ after normalization. Hence the bound is $O_q((\mathcal B/27)^L)$, even summing absolute values over $D,E$. In the mixed range $L\ge7N/40>7d/80$, so polynomially many weights preserve exponential decay. The part left by this argument must have
$$
 m>\tfrac{33}{40}(d-e),\qquad m>\tfrac{33}{80}d,\qquad e>\tfrac{13}{33}d.
$$
The last inequality follows from $m<d/2$. The next argument covers this entire corner.

## 4. Averaging over $E$ before taking absolute values

For each squarefree $D$ of degree $m\ge1$ and unit class $r$, write
$$
 U_{D,r}(e)=\sum_{\substack{G\in\mathcal M_d\\ G\equiv r\bmod D}}A_{d-e}(G),
 \qquad
 U_D^0(e)=\frac1{\phi(D)}\sum_{\substack{G\in\mathcal M_d\\(G,D)=1}}A_{d-e}(G).
$$
The two inner sums in (3) together are exactly $U_{D,\sigma}(e)$. We can use the **full degree $d$** in the progression theorem.

### 4.1. The main term of the progression theorem

Writing $G=EB$, the sum over units separates into a count of $E$ and a Möbius sum over $B$, both coprime to $D$. The latter is
$$
 [z^{d-e}](1-qz)\prod_{P\mid D}(1-z^{\deg P})^{-1}.
$$
At $|z|=1/2$ the absolute value of the generating function is at most $(1+q/2)2^m$. Since $\phi(D)\ge q^m(1-1/q)^m$, with $N=d-e>d/2$,
$$
 q^{m-d}|U_D^0(e)|\ll_q
 (2/q)^N\big(2/(1-1/q)\big)^m
 \le \left(\frac{2\sqrt{2}}{27(1-1/q)}\right)^d. \tag{5}
$$
The last step takes $N\ge d/2$ and $m\le d$ separately. This bound includes the cost of summing over moduli.

### 4.2. Two degree variables in Sawin's constants

Use the representation
$$
 \rho_{N,e}=\operatorname{Ind}_{S_N\times S_e}^{S_d}
 (\operatorname{sgn}_N\boxtimes{\bf1}_e),\qquad N+e=d.
$$
In the notation of [Sawin, Definition 1.6 and Theorem 1.7, pp. 5–6](https://arxiv.org/pdf/2102.09730v2#page=5),
$F_{\rho_{N,e}}(G)=(-1)^N A_N(G)$. Indeed, partition the ordered root tuples into $S_N\times S_e$ orbits. Frobenius-stable orbits correspond to rational monic factorizations $G=BE$ of the given degrees. By Frobenius reciprocity the sign on the first block contributes one line exactly when $B$ is squarefree, since a repeated root in that block gives a stabilizing transposition. The Frobenius sign on this line is $(-1)^N\mu(B)$. Repetitions in $E$ and roots shared between blocks are allowed. Other orbits give zero trace.

Theorem 1.7 gives
$$
 |U_{D,r}(e)-U_D^0(e)|\le 2(C_1+27C_2)q^{(d-m)/2}. \tag{6}
$$
For $m\ge2$ the constants for this particular representation are
$$
\begin{aligned}
 C_1&=\sum_{i=0}^{\min(e,m-2)}
 \binom{m-1-i}{e-i}\binom{d+m-2-i}{2m-2-i},\\
 C_2&=\binom{m-1}{e}\binom{d+m-2}{2m-3}.
\end{aligned} \tag{7}
$$
Binomials outside their natural range vanish. Here is a derivation, keeping the degrees separate in the calculation underlying [Sawin, Lemma 8.14, pp. 65–67](https://arxiv.org/pdf/2102.09730v2#page=65).

Use $u$ for the sign block, $v$ for the trivial block, and extract $[u^Nv^e]$ throughout. The trace generating function for $V_\rho$ in Sawin's definition is
$$
 \prod_{i=1}^{m-1}\frac{1+v\lambda_i}{1-u\lambda_i}.
$$
The total sign twist gives $\operatorname{Sym}^N\mathbb C^{m-1}\otimes\bigwedge^e\mathbb C^{m-1}$. Differentiating once in each $\lambda_i$ at $1$ gives $(u+v)^{m-1}/(1-u)^{2m-2}$ and hence $C_2$.

For the traces of $V_\rho^j$, mark $j$ by $z$. The generating function is
$$
 L(z,\lambda)=\frac{1+zu}{1-zv}
 \prod_{i=1}^m\frac{1+v\lambda_i}{1-u\lambda_i}.
$$
Indeed the $S_j$-invariants on the removed positions permit at most one position from the sign block and arbitrarily many from the trivial block. The remaining positions have the same symmetric and exterior powers as before, now on $\mathbb C^m$.

The two parts of $C_1$ are the mixed $\lambda$ derivative of $L(-1,\lambda)$ at $\lambda=\mathbf1$ and the correction $[s^m]L(-1+s,\mathbf1)$, with the latter subtracted. Together they give
$$
\begin{aligned}
 &\frac{(u+v)^m}{(1+v)(1-u)^{2m-1}}
 -\frac{(u+v)v^{m-1}}{(1+v)(1-u)^m}\\
 &\hspace{8mm}=\sum_{i=0}^{m-2}
 \frac{u(u+v)^{m-1-i}v^i}{(1-u)^{2m-1-i}}.
\end{aligned}
$$
This is the difference of powers identity with bases $u+v$ and $v(1-u)$. Coefficient extraction gives (7). For $m=1$ the difference vanishes and $V_\rho$ has dimension zero for $d>0$, so the discrepancy vanishes. At $m=0$ the unrestricted Möbius sum suffices.

### 4.3. Cost after normalization

By summing the first binomials in $C_1$ along a diagonal and bounding the second ones by the $i=0$ term,
$$
 C_1\le\binom me\binom{d+m-2}{d-m},\qquad
 C_2=\binom{m-1}e\binom{d+m-2}{d-m+1}.
$$
For any fixed $t>0$, summing (6) over $0\le e<h$ and using $\binom nk\le(1+t)^nt^{-k}$ gives
$$
 q^{m-d}\sum_{e<h}|U_{D,r}(e)-U_D^0(e)|
 \ll_{q,t}2^m(1+t)^{d+m}(27t)^{-(d-m)}. \tag{8}
$$
There are at most $q^m$ choices of $D$, already allowed for by $q^{m-d}$. The estimate is uniform in $D$ and the unit class. The factor $2^m$ accounts for the entire degree sum in $e$.

Taking $t=1/2$ in (8) gives
$$
 2^{-d/2}(81/2)^{m-d/2}.
$$
Multiplication by $w(e)$ costs at most $d/2$, and $\sum_{m<h}(h-m)(81/2)^{m-h}=O(1)$ for even and odd $d$. The terms (5) are exponentially smaller even with all polynomial factors. Applying this once with $r=1$ and once with $r=-1$ proves (1). Together with §2 this proves
$$
 \mathbb E_d\Lambda(F)\Lambda(F+1)
 =\mathfrak S+\mathbb E_d H(F)H(F+1)+O(d\,2^{-d/2}). \tag{9}
$$

## 5. Separate reductions of $H\times H$

This term is $\sum_{a,b>h}(a-h)(b-h)C_d(a,b)$. For the first two reductions take $m=\min(a,b)$ and $N=\max(a,b)$, so $e=d-N<h$. Use $T_+$ when $a=m$ and $T_-$ when $b=m$.

* If $m\le3d/5$, use (8) with $t=1/3$. Its right-hand side apart from the constant is
  $$
  \left(\frac{2^{19}}{3^{12}}\right)^{d/5}24^{m-3d/5}.
  $$
  This saves exponentially since $524288<531441$. Equation (5) still applies.
* If $40m\le33N$, §3 applies without needing $m<h$, since $N>d/2$. This deletes a second region.

Here and below a uniform exponential saving absorbs the $O(d^2)$ choices of degrees and the $O(d^2)$ weights. The third reduction uses a different input.

### 5.1. Large degree sums

**Claim.** Uniformly for $a,b>h$ with $a+b\ge63d/40$, we have $C_d(a,b)\ll\exp(-c_1d)$ for some $c_1>0$.

We adapt the derivative method of [Sawin and Shusterman, §§3–4](https://arxiv.org/pdf/1808.04001v2#page=15) and use their [Theorem 2.1, p. 8](https://arxiv.org/pdf/1808.04001v2#page=8) with the binomial retained. The two derivative degrees will be added before taking the estimate.

Put $\alpha=d-a$, $\gamma=d-b$ and $l=a+b-d\ge23d/40$. With $A\in\mathcal M_\alpha$, $C\in\mathcal M_\gamma$, write
$$
 F=AM,\quad F+1=CB,\quad CB-AM=1.
$$
Only coprime $A,C$ occur. Fix them, choose $M_0$ of degree $<\gamma$ with $AM_0\equiv-1\bmod C$ (take $0$ if $C=1$), and set $B_0=(AM_0+1)/C$. All solutions are given once by
$$
 M=M_0+CW,\qquad B=B_0+AW,\qquad W\in\mathcal M_l.
$$
Thus the cell is $q^{-\alpha-\gamma}$ times the sum over coprime $A,C$ of the normalized $W$-average of $\mu(M)\mu(B)$, since $\alpha+\gamma+l=d$. We bound each such average.

**Separating the two derivatives.** Choose a sufficiently small fixed $\epsilon>0$ as specified below, put $j=\lfloor\epsilon d\rfloor$, and choose a monic prime $P$ of degree $j$ outside $AC$. This is possible for large $d$, since the number of such degree-$j$ primes before exclusions is $\sim q^j/j$ by the polynomial zeta identity. Split $W=z+PG$, where $\deg z<j$ and $G\in\mathcal M_w$ with $w=l-j$. Drop the at most two residues of $z$ for which $P$ divides $M$ or $B$, costing at most $2q^{-j}$. Write
$$
 Y_1=M,\quad Y_2=B,\quad V_1=CP,\quad V_2=AP,
 \qquad D_i=V_iY_i'-V_i'Y_i .
$$
Here primes on polynomials indicate formal differentiation. For each retained $z$, $Y_i=Y_i(0)+V_iG$ with $(Y_i,V_i)=1$, and
$$
 D_i=D_i(0)+V_i^2G',\qquad
 A^2D_1-C^2D_2=(ACP)'=:R,\qquad
 \deg D_1+\deg D_2\le 2d+2j-2. \tag{10}
$$
The middle identity follows by differentiating $Y_2/V_2-Y_1/V_1=1/(ACP)$. Crucially $R\ne0$ since $P$ has multiplicity one in $ACP$. This also handles $(AC)'=0$. The last inequality uses $\deg Y_1=a,\deg Y_2=b$. If $D_i=0$, then $Y_i\mid Y_i'$, so $Y_i'=0$ and the positive-degree $Y_i$ is a cube. Its Möbius value vanishes.

**The character on a derivative class.** Let $U_s$ denote polynomials of degree $<s$, including zero, and set $k=\lceil w/3\rceil$. The fibers of $G\mapsto G'$ on $\mathcal M_w$ are exactly $G_*+Z^3$ for $Z\in U_k$, each of size $q^k$. In each fiber both $D_i$ are fixed. Assume $D_1D_2\ne0$ and put
$$
 Q_i=\prod_{\substack{L\mid D_i\\ L\nmid V_i}}L,\qquad J=(Q_1,Q_2),
$$
where $L$ runs over monic primes. On this fiber $\mu(Y_i)$ is a constant sign times a character of $Z+f_i$ modulo $Q_i$ for some fixed $f_i$. The local character is quadratic for odd $v_L(D_i)$ and principal for positive even $v_L(D_i)$, both extended by zero on nonunits.

For clarity, the quadratic character of the discriminant of a monic polynomial times $(-1)^{\deg Y_i}$ gives its Möbius value, by the Frobenius action on the Vandermonde, including zero at a repeated root. Modulo $Y_i$ we have $D_i\equiv V_iY_i'$, so
$$
 \operatorname{Res}(Y_i,D_i)=\operatorname{Res}(Y_i,V_i)\operatorname{Res}(Y_i,Y_i').
$$
The first factor on the right is fixed and nonzero by reduction modulo $V_i$. Reversing the resultant on the left gives, up to a fixed factor, the product of residue-field norms of $Y_i$ at primes of $D_i$ with multiplicity. Primes dividing $V_i$ contribute fixed nonzero factors. At each remaining prime, $Y_i=Y_i(G_*)+V_i Z^3$ and cubing is an automorphism of the residue field preserving the quadratic character. Taking the local cube roots of $Y_i(G_*)/V_i$ and using CRT gives the stated translates.

**Exceptional fibers.** We use the uniform bound $\tau(U)=q^{o(d)}$ for nonzero polynomials of degree $O(d)$, with $\tau$ the monic divisor count. Indeed, primes through degree $\lfloor(\log_q d)/2\rfloor$ contribute at most $(O(d)+1)^{O(\sqrt d)}$ and the total multiplicity of larger primes is $O(d/\log d)$.

1. By (10), $J\mid R$. For each squarefree $J_0\mid R$ prime to $V_1$, the probability that $J_0\mid D_1$ is at most $q^{-\min(\deg J_0,\lfloor w/3\rfloor)}$. To see this, translate a uniform $G$ by $T U^3$ with independent uniform $U\in U_{\lfloor w/3\rfloor}$. This preserves monicity and degree and changes $D_1$ by $V_1^2U^3$. Cubing is bijective modulo the squarefree $J_0$. Summing over divisors of $R$ shows that $\deg J\ge\epsilon d$ costs $q^{-\epsilon d+o(d)}$ for small $\epsilon$.
2. Delete fibers for which every prime of odd valuation in $D_1$ divides $V_1 R$. Then $D_1=\lambda S X^2$ with $\lambda\in\mathbb F_q^\times$ and $S$ a squarefree monic divisor of $V_1R$. For fixed $\lambda,S$, we have
   $$
   \lambda S X^2\equiv D_1(0)\pmod{V_1^2},\qquad
   \deg X\le\deg V_1+w/2.
   $$
   If $X_0$ is one solution, then for each $L^r\parallel V_1$ the product $(X-X_0)(X+X_0)$ is divisible by $L^{2r-1}$, since $S$ is squarefree. One factor is divisible by $L^r$. Hence $X$ belongs to at most $2^{\omega(V_1)}$ classes modulo $V_1$, with $\omega$ counting distinct prime divisors. Including all $\lambda,S$ gives at most $q^{w/2+o(d)}$ possible $D_1$. Each determines $G'$ by (10), and there are $q^{w-k}$ equally likely derivatives. The loss is at most $q^{-w/6+o(d)}$.

**Remaining fibers.** Fix $Z\bmod J$ and write $Z=Z_0+J U$, $U\in U_t$, $t=k-\deg J$. The shared local factors are constant on this class. The other factors combine by CRT into a translate of one character modulo the squarefree polynomial $Q=Q_1Q_2/J^2$, up to a constant of modulus at most one. Indeed $J$ is invertible at all primes of $Q$. The character is nonprincipal because a prime of odd valuation in $D_1$ outside $V_1R$ survives. Put $s=\deg Q\le2d+2j$. For $t\ge s$ complete summation gives zero. Otherwise Theorem 2.1 cited above bounds the absolute normalized average by
$$
 (1+27)\binom{s-1}{t}27^{-t}. \tag{11}
$$
For $\mathcal H(x)=-x\log x-(1-x)\log(1-x)$ we have
$$
 \frac{1}{t}\log\binom{s-1}t\le
 \frac{\mathcal H(t/s)}{t/s},\qquad
 \frac ts\ge\frac{23/40-4\epsilon}{6(1+\epsilon)}.
$$
The function $\mathcal H(x)/x$ is strictly decreasing on $(0,1)$, and
$$
 \frac{\mathcal H(23/240)}{23/240}<\log 27
 \quad\Longleftrightarrow\quad
 240^{240}<27^{23}23^{23}217^{217},
$$
which holds by integer comparison. Thus by continuity we can fix $\epsilon>0$ sufficiently small to retain a strict margin. Since $t\gg d$, (11) saves exponentially. All residue and fiber splits used normalized averages, and each discarded fraction is exponentially small. This proves the claim.

### 5.2. What remains

The three deletions give exactly the reduction (2) from (9). In particular $\max(a,b)<63d/73$ on $\mathcal R_d$. A sufficient stronger estimate would be $\sup_{(a,b)\in\mathcal R_d}|C_d(a,b)|=o(d^{-4})$, though only the signed weighted sum in (2) needs to tend to zero. At $a=b=0.7d$, the free degree $l$ is $0.4d$. The worst-case degree bound $s\le2d+2j$ then gives only a limiting lower bound $1/15$ for $t/s$ as $\epsilon\downarrow0$, below the range that makes (11) small. The mixed estimate supplies no cancellation for that remaining sum.

## Checks on the calculation

* I checked (7) for $2\le m\le d\le40$ and $0\le e\le d$, along with the zero discrepancy constants for $m=1$. Expanding the removed positions separately at each $j$ and applying the signed sums in the definition of $C_1$ gave the same integers as the positive sum in (7).
* As a check of signs and multiplicities, I enumerated all 9,840 positive-degree monics through degree eight over the smaller field $\mathbb F_3$, using divisor inversion for $\mu$ and $\Lambda$. The split, CRT count and both orientations agreed with direct summation. At $d=6$ the unnormalized sums of $K(F)H(F+1)$ and $H(F)K(F+1)$ were respectively $57$ and $-15$. This illustrates why a field-independent symmetry argument would be unsafe. The estimates at $729$ above use no numerical extrapolation.
