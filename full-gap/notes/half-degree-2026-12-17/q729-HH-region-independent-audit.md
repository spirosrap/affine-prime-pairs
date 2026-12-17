# Independent audit of the three deletions in §5 at $q=729$

**Status:** Working calculation for the full monic problem at $q=729$. The checks here are separate AI-assisted reviews within the project. The analytic inputs are taken from the cited papers; these notes are not a Lean formalization or a human peer review. The full asymptotic remains open. No novelty claim is made.

**Verdict.** All three deletions in [the half-degree note](./q729-half-degree-mixed.md) hold with their stated inclusive endpoints. No threshold needs changing. Taking (9) from [the mixed-term audit](./q729-mixed-term-independent-audit.md), I obtain (2) with, for example, $c=10^{-5}$ in the natural exponential. This is an asymptotic bound. The signed sum on $\mathcal R_d$ remains unresolved.

I use the cited progression and character-sum theorems as inputs. All degrees are integers, $h=d/2$ is unrounded, $\mathcal M_j$ denotes the degree-$j$ monics, and $U_j$ consists of all polynomials of degree $<j$, including zero. Write $A_a(F)$ for the sum of $\mu$ over monic degree-$a$ divisors and $C_d(a,b)=q^{-d}\sum_{F\in\mathcal M_d}A_a(F)A_b(F+1)$.

## 1. The first two deletions

The $H\times H$ sum has $\lfloor h\rfloor+1\le a,b\le d$ and weights $(a-h)(b-h)$. Set $m=\min(a,b)$, $N=\max(a,b)$, $e=d-N<h$. With $\sigma=+1$ if $a=m$ and $\sigma=-1$ if $b=m$, the cell equals

$$
q^{-d}\sum_{D\in\mathcal M_m}\mu(D)
\sum_{\substack{E\in\mathcal M_e\\(D,E)=1}}
\sum_{\substack{B\in\mathcal M_N\\ B\equiv \sigma E^{-1}\bmod D}}\mu(B).
$$

Indeed $EB=F+1$ in the first case and $EB=F$ in the second, with $D$ dividing the opposite polynomial. Either formula works on the diagonal, which is counted once. No symmetry between off-diagonal cells is required.

### Minimum degree at most $3d/5$

Only squarefree $D$ occur. [Sawin's Theorem 1.7](https://arxiv.org/pdf/2102.09730v2#page=6) at degree $d$ requires $d\ge m$ and a unit residue. The proof of (8) through the binomial estimate uses no condition $m<h$. Indeed the complementary indices in (7) are $d-m,d-m+1$, and summing the first factors over $e<h$ costs at most $2^m,2^{m-1}$, respectively. The discrepancy for one fixed $e$ is bounded by this sum of absolute discrepancies. The sum over polynomials $E$ of that degree stays inside each discrepancy.

With $q^{m-d}$ already accounting for the moduli, the unit average in (5) costs
$\ll_q (2/q)^N(2/(1-1/q))^m\le (2\sqrt2/(27(1-1/q)))^d$ up to a constant, using $N>d/2$ and $m\le d$. At $t=1/3$ the discrepancy bound in (8), apart from a fixed constant, is

$$
2^m(4/3)^{d+m}9^{-(d-m)}
=(4/27)^d24^m
=\left(\frac{2^{19}}{3^{12}}\right)^{d/5}24^{m-3d/5}.
$$

The decay rate per $d$ at equality is $\log(531441/524288)/5>0.0027$. Rounding $m$ down can only improve it.

### Degree ratio $40m\le33N$

Here $L=N-m\ge7N/40>7d/80$. For large $d$, $N\ge m\ge2$ and $\sigma E^{-1}$ is a unit. [Sawin, Lemma 8.2, p. 56](https://arxiv.org/pdf/2102.09730v2#page=56) bounds the innermost sum by

$$
q^{L/2}\left(\binom{N+m-2}{L}+27\binom{N+m-2}{L+1}\right).
$$

Both upper indices are $N+m-2$. Here even absolute values for individual $E$ are allowed. The cost $q^{m+e-d}=q^{-L}$ leaves $27^{-L}$. Since $N+m\le73L/7$, applying $\binom nk\le(1+t)^nt^{-k}$ at $t=7/66$ gives the bound

$$
(1+27/t)(\mathcal B/27)^L,\qquad
\mathcal B^7=\frac{73^{73}}{66^{66}7^7}.
$$

The rate per $d$ is at least $\frac1{80}\log(27^7 66^{66}7^7/73^{73})\approx 0.000073786$. In particular the ratio inside the logarithm exceeds $201/200$ by integer comparison. Equality in the cutoff is safe.

## 2. The large-sum deletion $40(a+b)\ge63d$

### The exact average and the auxiliary prime

Keep the original order of $a,b$. Put $\alpha=d-a$, $\gamma=d-b$, $\ell=a+b-d\ge23d/40$. Write $F=AM$, $F+1=CB$, with $A,C$ monic of degrees $\alpha,\gamma$ and $M,B$ of degrees $a,b$. Then $CB-AM=1$, so $(A,C)=1$. For each such pair choose $M_0$ of degree $<\gamma$ solving $AM_0\equiv-1\bmod C$ and set $B_0=(AM_0+1)/C$. For $C=1$ use $(M_0,B_0)=(0,1)$. Then

$$
\begin{aligned}
M&=M_0+CW,\quad B=B_0+AW,\\
C_d(a,b)&=q^{-\alpha-\gamma}
\sum_{\substack{A\in\mathcal M_\alpha,\ C\in\mathcal M_\gamma\\(A,C)=1}}
\mathbb E_{W\in\mathcal M_\ell}\mu(M)\mu(B).
\end{aligned}
$$

Every solution occurs once since $W=(M-M_0)/C$ is monic of degree $\ell$ and $B$ is forced. The lower terms cannot affect monicity, even for $A=1$ or $C=1$, as $\deg B_0\le\alpha$ and $\ell>0$. Also $\alpha+\gamma+\ell=d$, so the outer mass is at most one.

Fix $\epsilon=1/100000$, $j=\lfloor\epsilon d\rfloor$ and $w=\ell-j$. For sufficiently large $d$, $j\ge1$ and $w\ge(23/40-\epsilon)d$. For each $A,C$ choose one monic prime $P$ of degree $j$ not dividing $AC$. There are $\sim q^j/j$ candidates by the polynomial zeta identity, and at most $(\alpha+\gamma)/j$ exclusions. This choice precedes averaging in $W$.

Division gives independent uniform $z\in U_j$ and $G\in\mathcal M_w$ in $W=z+PG$. Modulo $P$, the two roots in $z$ of $M=0$ and $B=0$ are unique since $A,C$ are units, and distinct since $CB-AM=1$. Removing them costs at most $2q^{-j}\le 2q\,q^{-\epsilon d}$.

### Derivatives, degenerate cases and resultants

For a retained $z$, write $(Y_1,Y_2)=(M,B)$, $(V_1,V_2)=(CP,AP)$, $v_i=\deg V_i$. Then $Y_i=Y_i(0)+V_iG$ where $(0)$ means setting $G=0$. We have $(Y_i,V_i)=1$ by the residue exclusions and the determinant identity. With $D_i=V_iY_i'-V_i'Y_i$,

$$
\begin{aligned}
D_i&=D_i(0)+V_i^2G',\\
A^2D_1-C^2D_2&=(ACP)'=:R,\\
\deg D_i&\le 2v_i+w-1,\qquad
\deg D_1+\deg D_2\le 2d+2j-2.
\end{aligned}
$$

The sign follows by differentiating $Y_2/V_2-Y_1/V_1=1/(ACP)$. The degrees use $\deg Y_i=v_i+w$. Modulo $P$, $R\equiv ACP'\ne0$ by separability, even if $(AC)'=0$. In fact $D_i\equiv-V_i'Y_i\ne0\bmod P$ because $P$ occurs once in each slope. The note's fallback also works if $D_i=0$ were to occur with coprimality, since then $Y_i\mid Y_i'$, so $Y_i'=0$ and $Y_i$ is a positive-degree cube.

Equal derivatives on $\mathcal M_w$ mean that the difference is a cube of degree $<w$. The field is perfect of characteristic three. Thus each fiber is $G_*+Z^3$, $Z\in U_k$, $k=\lceil w/3\rceil$, with exactly $q^k$ elements. There are $q^{w-k}$ equally likely derivatives, and both $D_i$ are fixed on each fiber.

For one block suppress subscripts and put $n=\deg Y$. With $\psi$ the quadratic character extended by zero, the Vandermonde sign gives $\mu(Y)=(-1)^n\psi(\operatorname{disc}Y)$, including repeated roots. For monic $Y$,

$$
\operatorname{disc}Y=(-1)^{n(n-1)/2}\operatorname{Res}(Y,Y'),\qquad
\operatorname{Res}(Y,D)=\operatorname{Res}(Y,V)\operatorname{Res}(Y,Y').
$$

The second identity evaluates $D\equiv VY'\bmod Y$ at the roots of $Y$ with multiplicity. Reversing $\operatorname{Res}(Y,V)$ shows it is fixed and nonzero since $Y\bmod V$ is fixed. Reversing $\operatorname{Res}(Y,D)$ contributes a fixed sign and leading-coefficient power times $\prod_{L\mid D}\operatorname{Norm}_L(Y\bmod L)^{v_L(D)}$, where $L$ runs over monic primes. This also covers constant $D$ by an empty product.

Primes dividing $V$ give fixed nonzero factors. At the others, choose $f_L^3=Y(G_*)/V\bmod L$. Then $Y=V(Z+f_L)^3\bmod L$. The quadratic character of the norm is the residue-field quadratic character, unchanged by cubing. Consequently the local factor, up to fixed signs, is quadratic for odd $v_L(D)$ and principal for positive even $v_L(D)$, **both zero on nonunits**. This retains zeros even if $Y'=0$. CRT gives the translates modulo $Q_i=\prod_{L\mid D_i,\ L\nmid V_i}L$ used in the note.

### The two exceptional sets

Uniformly for nonzero $U$ of degree $O(d)$, the monic divisor count satisfies $\tau(U)=q^{o(d)}$. Up to degree $\lfloor(\log_q d)/2\rfloor$ there are $O_q(\sqrt d)$ possible primes, with $O(d+1)$ choices of exponent each. Above it, the sum of exponents is $O_q(d/\log d)$ and each exponent $r$ contributes $r+1\le2^r$. These bounds apply uniformly to the fixed polynomials $R,V_1,V_1R$.

**Large common part.** Let $J=(Q_1,Q_2)$. It is squarefree, coprime to both slopes and divides $R$. For a fixed squarefree $J_0\mid R$ coprime to $V_1$, let $u=\lfloor w/3\rfloor$. Add $T U^3$ to a uniform $G$, with independent uniform $U\in U_u$. The added degree is at most $1+3(u-1)<w$ for nonzero $U$, so the outcome is still uniform. Its $D_1$ changes by $V_1^2 U^3$. Conditional on the old $G$, divisibility by $J_0$ prescribes one class of $U$ because cubing is bijective on the product of residue fields. That class occurs with probability at most $q^{-\min(u,\deg J_0)}$ by reduction of $U_u$ modulo $J_0$. Since $u\ge(23/40-\epsilon)d/3-1\ge\epsilon d$ eventually, a union bound gives

$$
\Pr(\deg J\ge\epsilon d)\le \tau(R)q^{-\epsilon d}=q^{-\epsilon d+o(d)}.
$$

**All primes of odd valuation in $D_1$ divide $V_1R$.** In this case write $D_1=\lambda S X^2$ with $\lambda\in\mathbb F_q^\times$, $S$ squarefree monic dividing $V_1R$ and $X$ monic. This includes $S=1$. For fixed $\lambda,S$,

$$
\lambda S X^2\equiv D_1(0)\pmod{V_1^2},\qquad
\deg X\le v_1+\lfloor(w-1)/2\rfloor .
$$

If there is a solution $X_0$, subtract its congruence. At $L^r\parallel V_1$,

$$
v_L(X-X_0)+v_L(X+X_0)\ge 2r-v_L(S)\ge 2r-1.
$$

If both valuations were below $r$, their sum would be at most $2r-2$. Thus $X\equiv\pm X_0\pmod{L^r}$. This uses neither invertibility of $X_0$ nor coprimality of $S$ with $V_1$. CRT leaves at most $2^{\omega(V_1)}$ classes modulo $V_1$, each containing at most $q^{\lceil w/2\rceil}$ polynomials of the allowed degree by division by $V_1$. Hence the number of possible $D_1$ is bounded by

$$
(q-1)\tau(V_1R)2^{\omega(V_1)}q^{\lceil w/2\rceil}
\le q^{w/2+o(d)}.
$$

Each determines at most one $G'$ by $D_1=D_1(0)+V_1^2G'$. Dividing by $q^{w-k}$ gives a fraction at most $q^{-w/6+o(d)}$. Both exceptional fractions are measured in the original uniform fiber distribution. They need no independence assumption.

### Character sum on every remaining fiber

Put $r=\deg J<\epsilon d$. For each residue take $Z_0\in U_r$ and write $Z=Z_0+JU$ with $U\in U_t$, $t=k-r$. This includes $J=1$ with $Z_0=0$. Shared local factors are constant on the class, possibly zero. Each other prime belongs to exactly one block and

$$
Z+f_L\equiv J\left(U+(Z_0+f_L)J^{-1}\right)\pmod L.
$$

Thus up to a constant of modulus at most one the summand is $\chi(U+f)$ by CRT, with a single polynomial $f$ and monic squarefree modulus $Q=Q_1Q_2/J^2$. A prime of odd valuation in $D_1$ outside $V_1R$ exists, lies in $Q_1$ and cannot lie in $J$. Its quadratic factor makes $\chi$ nontrivial on the product of unit groups. In particular $s=\deg Q>0$.

If $t\ge s$, every residue occurs equally often and the sum vanishes. Otherwise [Sawin–Shusterman, arXiv:1808.04001v2, Theorem 2.1, p. 8](https://arxiv.org/pdf/1808.04001v2#page=8) applies with their $m=s$, $g=Q$, arbitrary shift $f$ and $1\le t<s$. The theorem requires a nontrivial character and allows imprimitive ones. Its coprimality condition is exactly the zero extension above. Dividing the unnormalized bound by $q^t$ gives

$$
28\binom{s-1}{t}27^{-t}. \tag{11}
$$

There are $q^r$ classes of equal weight $q^{-r}$, so averaging the bounds introduces no factor $q^r$.

### Checking the strict entropy margin

The floor in $j$ and ceiling in $k$ give the following bounds when $t<s$.

$$
t=\lceil w/3\rceil-r\ge (23/40-4\epsilon)d/3>0.19d,\qquad
s\le 2d+2j-2\le 2(1+\epsilon)d .
$$

Thus $x=t/s\ge28748/300003>39/407$ for the stated $\epsilon$. For $\mathcal H(x)=-x\log x-(1-x)\log(1-x)$, the binomial theorem gives $\log\binom{s-1}{t}\le s\mathcal H(x)$, and $(\mathcal H(x)/x)'=\log(1-x)/x^2<0$. The note's limiting comparison $240^{240}<27^{23}23^{23}217^{217}$ holds. A stronger check at a positive $\epsilon$ is the exact integer inequality

$$
250\cdot27^{39}39^{39}368^{368}>251\cdot407^{407}.
$$

It yields

$$
\log27-\frac{\mathcal H(x)}x
\ge\frac1{39}\log\frac{27^{39}39^{39}368^{368}}{407^{407}}
>\frac1{39\cdot251}.
$$

Consequently (11) is at most $28\exp(-0.19d/9789)$. This rate exceeds $1.94\cdot10^{-5}$. The discarded residue and large-$J$ rates are $\epsilon\log729\approx6.59\cdot10^{-5}$ before sublinear losses, and the odd-support loss has rate at least $(23/40-\epsilon)\log729/6$ before such losses. All are uniform in $A,C,z$ where applicable. Averaging back through the fibers, residues and cofactors proves the large-sum deletion, including equality.

## 3. Exact surviving region and limitation

The weights are $O(d^2)$ and there are $O(d^2)$ ordered cells. Taking the union of the deletions, the strict margins above absorb $O(d^4)$, the subexponential losses and the error in (9), leaving $O(\exp(-10^{-5}d))$. For each $0\le N\le d$ the remaining integer interval is exactly

$$
1+\max\left(\left\lfloor\frac{3d}{5}\right\rfloor,
             \left\lfloor\frac{33N}{40}\right\rfloor\right)
\quad\le m\le\quad
\min\left(N,\left\lfloor\frac{63d-1}{40}\right\rfloor-N\right).
$$

Use both $(m,N)$ and $(N,m)$ if $m<N$, once on the diagonal. This is precisely $\mathcal R_d$ in (2). In particular $73N/40<m+N<63d/40$ implies $N<63d/73$. No equality boundary of a deleted region survives.

With $\mathfrak S$ as in the note, the resulting identity is

$$
\mathbb E_d\Lambda(F)\Lambda(F+1)
=\mathfrak S+\sum_{(a,b)\in\mathcal R_d}(a-h)(b-h)C_d(a,b)
+O(\exp(-10^{-5}d)).
$$

**A specific obstruction.** For $10\mid d$ and $a=b=7d/10$, $\ell=2d/5$. As $\epsilon$ tends to zero, the available bounds permit $t/d$ near $2/15$ and $s/d$ near $2$. At $x=1/15$ the entropy gap has the wrong sign since $15^{15}>27\cdot14^{14}$. At these limiting proportions Stirling's formula gives exponential growth in (11), with log rate about $0.0504$ per $d$. This diagnoses the limitation of the degree bound without asserting that these worst-case moduli occur. To deduce the desired limit from (2), the surviving signed weighted sum still has to be $o(1)$.

**Checks separate from the proof.** Integer comparisons above were checked exactly. Enumeration of all 1,166,440 ordered $H\times H$ cells for $1\le d\le240$ gave identical survivors by the three tests and by the interval formula. Over $\mathbb F_3$, direct divisor sums matched the $W$ parametrization in all 21 large-sum cells for $4\le d\le7$. For $A=1$, $C=(T+1)^r$ with $0\le r\le4$, $P=T$, $z=2$ and $3\le w\le6$, I also checked the derivative identities, square congruences and translated local characters on 630 fibers, including 84 with nonconstant $J$. These finite tests concern the algebra only.
