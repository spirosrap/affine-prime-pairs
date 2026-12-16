> **Research draft · UNVERIFIED.** [Scope and assumptions](../README.md) · [Original hashes and edits](../SOURCES.tsv) · [Reproduction](../CHECKS.md). Line numbers and digest references refer to the original records.

# Gap one on the full monic space

**Research note · 16 December 2026 · working arguments, not independently refereed**

## Result and scope

Let $q$ be fixed, either $729$ or $3^{14}$, $R=\mathbb F_q[T]$, $\mathcal M_n$ the monics of degree $n$, $V_n$ the polynomials of degree below $n$, and $\mathbb E_n$ the uniform average over $\mathcal M_n$. All primes, divisors and gcds are monic. Write $|P|=q^{\deg P}$, $\mu$ for polynomial Möbius, $\lambda=(-1)^\Omega$ counting multiplicity and $\Lambda(P^a)=\deg P$ for $a\ge1$, zero off prime powers. Put
\[
 N_n=\#\{F\in\mathcal M_n:F,F+1\text{ prime}\},\quad
 S=\prod_P\left(1-\frac1{(|P|-1)^2}\right),\qquad
 \Delta_n=n^2q^{-n}N_n-S.
\]
This Euler product is positive and absolutely convergent by the prime count bound $\#\mathcal P_d\le q^d/d$. The goal is $\Delta_n=o_q(1)$ through **all** integers $n\to\infty$.

* At $3^{14}$ I recover $\Delta_n=O_q(q^{-9n/250})$ by specializing the earlier local argument and checking its inputs below.
* At $729$ I do **not** obtain the asymptotic. I obtain an individual block estimate sharper than the previous deletion in part of the range, then a reduction with an $O_q(\delta)$ error to a bounded-factor problem. Both neighbors in that problem are composite. No prime pair occurs in its sums. For each fixed $\delta$ one can even discard a zero-density set of pairs of marked degrees. A concrete sufficient lemma is in §5.
* A positive comparison model in §6 hides a constant change in the answer inside an arbitrarily small **fixed** square around $(0.7,0.7)$, while respecting coprimality, the limiting local laws and exponentially accurate block information outside the square. This identifies a limitation of inference from those data. The model does not satisfy the polynomial equation $G-F=1$.

These are derivations from published results plus elementary arguments, subject to checking this note. No priority claim. The only non-elementary inputs used are [Sawin, Theorem 1.7, definitions and §8](https://arxiv.org/pdf/2102.09730v2#page=5) (abbreviated S1) and [Sawin–Shusterman, Theorem 2.1](https://arxiv.org/pdf/1808.04001v2#page=8) (SS). The latter bounds a nontrivial character on a squarefree modulus in a translated coefficient space. No new incidence, specialization or twisted vanishing assertion is assumed.

### Starting point

I used the original additive-twists draft, §§9–10, its referee report, revision 6, the earlier §6 and the revised shifted-primes §§2–4, 8. The previous numerical cutoffs and derivative argument are inherited. The separate bivariate progression calculation, smooth reduction, uniform tail estimate and model below are the developments here.

Even an unsigned mean square $\mathbb E_{D\in V_n}|e(D)|^2\ll_q n^3q^{-\lfloor n/2\rfloor}$ permits $e(1)=1$ with all other entries zero. For the signed version a mark at shift $1$ forces $\lambda(F+1)=-1$ on the desired pairs. Neither an exceptional-set argument nor a density within a composition family determines $N_n$.

## 1. Exact reference coefficients

Write
\[
 b_j(F)=\sum_{\substack{C\mid F\\\deg C=j}}\mu(C),\qquad
 B_{jk}=\mathbb E_n b_j(F)b_k(F+1),\qquad 0\le j,k\le n.
\]
Here $B$ is **normalized**, unlike the earlier local notation. We do not assume $B_{jk}=B_{kj}$. Define
\[
 M(X,Y)=\sum_{j,k\ge0}M_{jk}X^jY^k
 =\prod_P(1-rX^d-rY^d)=(1-X)(1-Y)U(X,Y),
 \quad r=q^{-d},\ d=\deg P .
\]
The last factor $U$ is the product of the first factors divided individually by $(1-rX^d)(1-rY^d)$. This converges absolutely in coefficient norm at $|X|,|Y|\le R_0$ for each $1<R_0<\sqrt q$ since the changes from 1 cost $O_{q,R_0}(r^2R_0^{2d})$. Thus $M_{jk}=O_{q,R_0}(R_0^{-j-k})$, and $U(1,1)=S$.

For $j+k\le n$, CRT gives $B_{jk}=M_{jk}$ exactly. Each coprime pair of divisors costs $q^{-j-k}$ and no other pair occurs. For $n>0$ we have $\sum_j b_j=0$ and $\sum_j j b_j=-\Lambda$ by inversion. The corresponding zero row and column identities for $M$ hold on the infinite quadrant. Consequently for any fixed bounded real $c_1,c_2$, taking $R_0=q^{1/4}$,
\[
 \Delta_n=\sum_{0\le j,k\le n}(j-c_1n)(k-c_2n)(B_{jk}-M_{jk})
          +O_{q,c_1,c_2}(n^2q^{-n/4}). \tag{1}
\]
Indeed $\partial_X\partial_Y M(1,1)=S$, and proper powers on either side cost $O_q(n^2q^{-n/2})$ by summing over base degrees at most $n/2$. Equation (1) is an exact reference for what is missing, with no exception in $D$.

## 2. Keeping the marked degree in the progression bound

For $2\le m\le n$, squarefree $Q\in\mathcal M_m$, $a$ a unit modulo $Q$, put $E_j$ equal to the sum of $b_j$ in that class minus $1/\phi(Q)$ times its sum over all units in $\mathcal M_n$. Then
\[
 |E_j|\le 2q^{(n-m)/2}\binom{m-1}{n-j}
 \left[(m-1)\binom{n+m-2}{n-m}
       +\sqrt q\binom{n+m-2}{n+1-m}\right]. \tag{2}
\]
Binomials outside their range are zero. In particular the cost $2^m$ need not be paid for a single marked degree.

**Derivation.** In S1 use $\rho_j=\mathrm{Ind}_{S_j\times S_{n-j}}^{S_n}(\mathrm{sgn}\boxtimes1)$. The associated function is $(-1)^j b_j$. On each factorization $F=CB$ the sign on the ordered roots of $C$ has no invariants if a root repeats inside $C$, and otherwise has Frobenius trace $(-1)^j\mu(C)$. The trivial factor contributes 1, even with shared roots. This uses the ordered-root permutation space from S1. Equivalently apply Frobenius reciprocity on each split, as in [Sawin, (51)–(56)](https://arxiv.org/pdf/2102.09730v2#page=66).

Use $x$ for the sign part, $y$ for the trivial part and take $[x^jy^{n-j}]$ throughout. For the $V_\rho$ in S1 the character series is $\prod_{i=1}^{m-1}(1+y\lambda_i)/(1-x\lambda_i)$. For $V_\rho^h$ summed with weight $v^h$ it is
\[
 \frac{1+vx}{1-vy}\prod_{i=1}^{m}\frac{1+y\lambda_i}{1-x\lambda_i}.
\]
Indeed on the removed $h$ letters the sign part can occupy zero or one letter, the trivial part any number. The remaining sign twist exchanges symmetric and exterior powers. These are formal generating series, taking the indicated bidegree fixes $n$.

The S1 mixed $\lambda$ derivatives give the $C_2$ series $(x+y)^{m-1}/(1-x)^{2m-2}$. For $C_1$, evaluate the first mixed derivative at $v=-1$ and subtract the $m$th divided $v$ derivative at $-1$ with all $\lambda_i=1$. The result is
\[
 \frac{(x+y)^m}{(1+y)(1-x)^{2m-1}}
 -\frac{(x+y)y^{m-1}}{(1+y)(1-x)^m}
 =x\sum_{i=0}^{m-2}\frac{(x+y)^{m-1-i} y^i}{(1-x)^{2m-1-i}} .
\]
Use $(x+y)-y(1-x)=x(1+y)$. Each numerator costs $\binom{m-1-i}{n-j-i}\le\binom{m-1}{n-j}$ and the remaining $x$ degree is $n-m$. For $C_2$ the remaining degree is $n+1-m$. This proves (2) by S1. At $j=n$ the exact $C_1$ uses only $i=0$, recovering the Möbius progression estimate. At $j+k\le n$ the zero on the right for $m=k$ agrees with the direct uniformity on units.

In this paragraph and (3), call the larger degree $j$ and the smaller $k$, with either orientation of the shift. Suppose $j+k>n$. Fixing the squarefree divisor of degree $k$ on the other side leaves a unit class $\pm1$. For every $Q$ the normalized principal part before division by $\phi(Q)$ is bounded by $q^{-j+o_q(n)}$. Indeed
\[
 \sum_{(C,Q)=1}\mu(C)t^{\deg C}=(1-qt)\prod_{P\mid Q}(1-t^{\deg P})^{-1}.
\]
The degree-$j$ coefficient is $q^{o_q(n)}$, and the other factor of degree $n-j$ has at most $q^{n-j}$ choices. Uniformly, a degree $O(n)$ polynomial has $o_q(n)$ distinct factors (split at any fixed degree, then let it grow). Products of degree $O(n)$ supported there number $q^{o_q(n)}$ by stars and bars. Also $q^k/\phi(Q)=q^{o_q(n)}$. For $k=1$, $j=n$ and the nonprincipal inverse $L$-series modulo a linear prime is 1 by uniformity of positive-degree monics.

Thus for $k\ge2$, writing $s=k/n,\ t=j/n$ and $H(a,b)=a\log a-b\log b-(a-b)\log(a-b)$ with $0\log0=0$,
\[
 |B_{jk}|\le q^{-j+o_q(n)}+O_q\big((n+1)^2\exp(n\,g_q(s,t))\big),\quad
 g_q(s,t)=H(s,1-t)+H(1+s,1-s)-(1-s)\log\sqrt q. \tag{3}
\]
This uses $q^k$ choices and (2). Replacing $H(s,1-t)$ by $s\log2$ loses the refinement.

For example at 729 the whole triangle $0.6\le s\le t\le0.608$ saves exponentially even where the old residual test stopped. Both partial derivatives of $g$ are positive there. For $s$ use $\log(s/(s-1+t))+\log(27(1-s^2)/(4s^2))$, and for $t$ use $\log((1-t)/(s-1+t))$. The corner has $g< -0.0032$. More generally any closed subset with $\sup g_q<0$ is removed. At $s=t=0.7$, however, $g_{729}>0.28$.


## 3. The other deletions, including the large-field check

Here are details so the dependence on the earlier notes is checkable. Assume $j+k>n$, write $a=\max(j,k)$, $m=\min(j,k)$ and take constants $\theta,\rho,d_0$ in the table below.

1. For $m\le\theta n$, (2) gives up to polynomial losses the normalized error $2^m\binom{n+m}{n-m}q^{-(n-m)/2}$ plus the principal estimate of §2. This is $\le X^n$ for the exponential part by bounding the binomial at $x=(1-\theta)/(2\theta)$, since $2(1+x)x\sqrt q>1$.
2. For $a>\theta n,\ m\le\rho a$, fix the complementary factor of degree $n-a$ on the larger side and the squarefree marked factor of degree $m$ on the smaller. They are coprime. The remaining degree-$a$ Möbius factor is in a unit class modulo the latter, and determines everything else. Equation (2) at full sign degree with output length $a$ gives, after $q^{n-a+m}$ choices, the bound $q^{o_q(n)}\binom{a+m}{a-m}q^{-(a-m)/2}$, including the principal term. This is at most $q^{o_q(n)}Y^n$ with $y=(1-\rho)/(2\rho)$, since $(1+y)y\sqrt q>1$ and the endpoint base is below one.
3. For $L=j+k-n>d_0 n$, fix complementary factors $A,B$ of degrees $n-j,n-k$ with $(A,B)=1$. The equation $BZ-AC=1$ gives monic
\[
 C=C_0+Bw,\quad Z=Z_0+Aw,\qquad w\in V_L .
\]
Indeed $AC\equiv-1\bmod B$, and adding the monic term to the reduced representative fixes a monic starting solution. Both forms are primitive and the two rational offsets differ by $\pm1/(AB)$. Their normalized two-sign average is bounded, uniformly, by
\[
 q^{o_q(n)}\left((1+z)^{2n}(z\sqrt q)^{-L/3}+q^{-L/6}\right),\qquad
 z=d_0/(6-d_0). \tag{4}
\]
There are at most $q^{n-L}$ choices of $A,B$, so (4) applies to $B_{jk}$ itself.

**Justification of (4).** This is the derivative method of the earlier shifted-primes note, §3 specialized to the unit determinant. If the derivative of $1/(AB)$ vanishes then $AB$ is a cube in characteristic three. In this case split $w=u+Tv$, $u\in\mathbb F_q$, and divide each new form by its monic common factor of slope and offset, either $1$ or $T$ by primitivity. An extracted $T$ contributes $\mu(T)$ and requires the quotient nonzero modulo $T$. The difference of the new ratios is $\pm1/(TAB)$, with nonzero derivative, including when $T\mid AB$. Otherwise skip the split. Rename the forms $f_i=b_i+a_i v$ with $v\in V_l$, $l=L+O(1)$, $\deg b_i=l+\deg a_i$, $\sum_i(\deg b_i+\deg a_i)=2n+O(1)$. A residue exclusion is either constant or forbids at most one residue per form.

Separate derivative fibers $v=r_0+u^3$, $u\in V_h$, $h=\lceil l/3\rceil$, with one $r_0$ per derivative. Put
\[
 D_i=a_i f_i'-a_i'f_i=a_i^2r_0'+a_i b_i'-a_i'b_i .
\]
If $D_i=0$, primitivity gives $f_i\mid f_i'$ and $f_i$ is a nonconstant cube, contributing zero. Otherwise the sign, up to a constant of modulus one on the fiber, is
\[
 \prod_{P\mid D_i,\ P\nmid a_i}\chi_P(u+c_{iP})^{v_P(D_i)},\qquad
 c_{iP}^3=r_0+b_i/a_i\bmod P ,
\]
where $\chi_P$ is the quadratic character, zero at zero. Indeed the Frobenius action on the Vandermonde gives the discriminant formula for Möbius, including zero discriminant. Use $\operatorname{Res}(f_i,D_i)/\operatorname{Res}(f_i,a_i)$ for the derivative resultant, reverse and take residue norms. Slope-prime factors are fixed units and cubing preserves the quadratic sign.

Let $J$ be the product of common primes in these two lists. It divides the fixed nonzero $a_2^2D_1-a_1^2D_2$ by distinct ratio derivatives. There are $q^{o_q(n)}$ possibilities. For fixed $J$, $r_0'$ is prescribed modulo $J$ and the derivative image contains $y^3$ for $\deg y<\lfloor l/3\rfloor$ by differentiating $Ty^3$. Thus the fraction of fibers is $\le q^{-\min(\deg J,\lfloor l/3\rfloor)}$. This pays, up to $q^{o_q(n)}$, for conditioning $u$ modulo $J$ in at most $q^{\min(\deg J,h)}$ nonempty classes.

Call a fiber bad if every private odd prime (in only one list with odd valuation) belongs to the original exclusion list. The odd part $K$ of $D_1$ is then supported on $a_1$, the fixed difference above and possibly $T$. There are $q^{o_q(n)}$ choices. Write $D_1=\gamma K Y_1^2$ with $\gamma$ a unit scalar. Fix one solution $Y_0$ per $(K,\gamma)$. For $P^e\Vert a_1$, $P^{2e-1}\mid (Y_1-Y_0)(Y_1+Y_0)$, hence $Y_1\equiv\pm Y_0\bmod P^e$. There are $q^{o_q(n)}$ classes modulo $a_1$, with $\deg Y_1\le\deg a_1+l/2$. Each $Y_1$ determines the derivative. The bad fraction is $\le q^{l/2-(l-h)+o_q(n)}$.

On good fibers fix the shared residues and expand private even exclusions and original exclusions by inclusion-exclusion. This costs $q^{o_q(n)}$ terms. A surviving term restricts $u$ to one class modulo squarefree $W$ divisible by $J$. If $\deg W\ge h$ use 1. Otherwise substitute $u=u_0+Wv_0$ and combine the remaining private odd factors by CRT into one nontrivial translated character on squarefree modulus of degree $g\le2n+O(1)$. At least one private odd prime survives by construction. For $h'=h-\deg W\le g$, SS gives $(1+\sqrt q)\binom{g-1}{h'}q^{h'/2}$. Above $g$ use completeness. This is $\ll_q (1+z)^{2n}(\sqrt q/z)^h$. Average over derivatives as above and divide by $q^h$. This proves (4). In particular no independence of signs on the same derivative fiber was assumed.

**Numbers.** Set
\[
 X=2^\theta(1+x)^{1+\theta}(x\sqrt q)^{-(1-\theta)},\quad
 Y=\big((1+y)^{1+\rho}(y\sqrt q)^{-(1-\rho)}\big)^\theta,\quad
 Z=(1+z)^2(z\sqrt q)^{-d_0/3}.
\]

| $q$ | $\theta$ | $\rho$ | $d_0$ | $\eta$ |
|---|---|---|---|---|
| $729$ | $3/5$ | $16501/20000$ | $23/40$ | $1/200000$ |
| $3^{14}$ | $1539/2000$ | $1283/1539$ | $411/1000$ | $9/250$ |

In each case $\max(X,Y,Z)<q^{-\eta}$, $1<z\sqrt q$, and $d_0/6>\eta$. Strict slack absorbs the uniform subexponentials and polynomial weights. See [checks.py](../checks/research/checks.py). For $3^{14}$ surviving degrees would have $a>\theta n$, $m>\rho a$ and $a+m\le (1+d_0)n=(1+\rho)\theta n$, impossible. This proves the stated large-field conclusion via (1).

At 729 the remaining set is contained in
\[
 \boxed{0.6<s\le t<10500/12167,\quad s>\rho t,\quad s+t\le1.575,}
 \qquad (s,t)=(m/n,a/n). \tag{5}
\]
One can additionally delete $g_{729}(s,t)\le-\kappa$ for each fixed $\kappa>0$ at cost $O_{q,\kappa}(q^{-\eta n}+n^6e^{-\kappa n})$ in (1). Together these estimates remove blocks with **either** marked degree at or below $0.6n$, the lower triangle of §2 for $\kappa=0.0032$, and further patches determined by (3).

At $(0.7,0.7)$ the progressions fail, the unbalanced switch has zero free length and (4) with $L=0.4n$ has optimized base $(15/14)^2(27/14)^{-2/15}>1$. Even the draft's unverified $(1+2z)^{1.4}(27z)^{-0.2}$ minimizes at $1/12$ above 1. The dimension $0.4n$ is genuine, with $\asymp q^{0.6n}$ coprime complementary choices for $10\mid n$ by CRT counting or Möbius inversion. Failure of a bound gives no lower bound for the true block.


## 4. Smoothing and a uniform small-factor estimate at 729

Fix a smooth function $w$ equal to 1 on $[.6,.863]$, zero outside $I=(.599,.864)$, valued in $[0,1]$. For definiteness use the product of the two rising steps $p((t-.599)/.001)p((.864-t)/.001)$, where $p(u)=h(u)/(h(u)+h(1-u))$ and $h(u)=e^{-1/u}$ for $u>0$, zero otherwise. Put $f(t)=(t-.73)w(t)$ and
\[
 H_f(F)=\sum_{D\mid F}\mu(D)f(\deg D/n).
\]
The centering is optional. By (1) and (5), with (3) used to remove the small degree in either orientation,
\[
 \Delta_n=n^2\mathbb E_n H_f(F)H_f(F+1)+O_{q,f}(q^{-\eta n}). \tag{6}
\]
Indeed the multipliers are unchanged on (5), the deleted blocks have summable errors, and $M$ on the support of $w\otimes w$ is exponentially small. **Do not insert a sharp indicator of (5)** before the next step. The smooth product is essential. In particular (6) uses no prime or prime-power input on its right inside the expectation.

Write $R_z(F)$ for absence of any prime divisor of degree $<z$. For $0<\delta<1/400$, $z=\lceil\delta n\rceil$, the following estimate holds uniformly for large $n$:
\[
 n^2\mathbb E_n |H_f(F)H_f(F+1)|(1-R_z(F)R_z(F+1))\ll_{q,f}\delta. \tag{7}
\]
The same left side without the last parenthesis is $O_{q,f}(1)$. This controls the **absolute** tail, including repeated small factors. I give details because throwing away all smooth factors directly from a Möbius inversion would be unjustified.

### Elementary sieve used in (7)

Force coprime divisors $U\mid F,\ V\mid F+1$ of total degree at most $.7n$. Outside them forbid the residue 0 up to degrees $<u$ and $-1$ up to degrees $<v$, where $1\le u,v\le n/200$. The conditional probability is
\[
 \ll_q (uv)^{-1}
 \prod_{P\mid UV,\ \deg P<\max(u,v)}(1-2/|P|)^{-1}. \tag{8}
\]
A one-sided constraint uses $v=1$. In fact write $g_P$ for the number of forbidden residues divided by $|P|$, omitting primes with no prohibition. Joint bad probabilities are multiplicative $g(D)$ for squarefree products of degree $\le n-\deg(UV)$ by CRT. Put $b_P=g_P/(1-g_P)$ and extend multiplicatively on squarefree products. The upper-bound sieve with cutoff $h_0=\lfloor n/8\rfloor$ costs $\big(\sum_{\deg D\le h_0} b(D)\big)^{-1}$. To see it, majorize survival by the square of $\sum_{D\ \mathrm{bad}}\alpha_D$ with $\alpha_1=1$, supported on those products up to $h_0$ (bad means every prime of $D$ is bad). Its mean is $\sum_K y_K^2/b(K)$ with $y_K=\sum_{K\mid D}\alpha_D g(D)$ since $g([D,E])=g(D)g(E)\sum_{K\mid(D,E)}1/b(K)$. Invert on this divisor-closed set and take $y_K=\mu(K)b(K)/\sum b(D)$, giving the bound.

In the unrestricted product measure with weights $b(D)$ the expected degree is $\sum_P g_P\deg P\le u+v$ by $d\#\mathcal P_d\le q^d$. Thus at least half the mass is retained for large $n$. The reciprocal complete product is $\prod(1-g_P)$, bounded as in (8) using $1-2r\le(1-r)^2$ and $\prod_{\deg P<u}(1-|P|^{-1})\ll_q1/u$. The latter follows by taking logs from $d\#\mathcal P_d=q^d+O_q(q^{d/2})$, which follows by counting roots of $T^{q^d}-T$.

### Finite differences and summation

Set $m_0=\lfloor n/200\rfloor$, $r_0=19$. On each side list in nondecreasing degree the first up to $r_0$ **distinct** primes of degree $<m_0$ dividing that side (break ties deterministically). Denote their product by $U_0$, lengths by $d_1,\ldots,d_h$, and let $u=d_h$ if $h=r_0$, otherwise $u=m_0$. Use $V_0,v$ on the other side. On this event all other primes on that side have degree $\ge u$. For $X=F$ or $F+1$, expanding over the listed primes gives a mixed finite difference. The iterated fundamental theorem of calculus yields
\[
 |H_f(X)|\le C_f\prod_{i=1}^h(d_i/n)\,2^{\omega(\operatorname{rad}(X)/U_0)}
\]
with the corresponding list on each side. Only derivatives through order 19 are needed. For $M$ the remaining radical, use
\[
 2^{\omega(M)}\le 8\sum_{D\mid M,\ \deg D\le n/4}16^{\omega(D)} .
\]
Indeed the smallest $\lfloor\omega(M)/4\rfloor$ primes have total degree at most $n/4$. This avoids having to run a sieve after fixing two half-degree divisors.

Force $U=U_0D$ and the corresponding $V=V_0E$ on the other side. Their total degree is at most $(1/2+38/200)n=.69n$. Drop impossible gcds, pay $|UV|^{-1}$ and apply (8). Its correction on the at most 38 listed primes is bounded. For the rest, the sum over $D$ including its correction is at most
\[
 \prod_{u\le\deg P\le n}\left(1+\frac{16}{|P|-2}\right)\ll_q(n/u)^{16}
\]
by the same prime counts. Likewise for $E$. The two lists may now be bounded separately. Each listed prime of specified degree $d_i$ costs at most $1/n$ after including $d_i/n$ and summing $1/|P|$. Thus after the exterior factor $n$ per side each list costs at most a constant times
\[
 n^{-h}(n/u)^{17}.
\]
For $h<19$ the sum over degrees is $O(1)$, or $O(\delta)$ when $h\ge1$ and $d_1<\delta n$. For $h=19$, fixing $u$ gives at most $u^{18}$ choices, or $\delta n\,u^{17}$ with that extra requirement. Summing up to $m_0$ gives the same two bounds. If the discarded event occurs, at least one list has $d_1<\delta n$. This proves (7). In particular the loss does not depend on how $\delta$ tends to zero once $n$ is large.

## 5. A concrete missing lemma and how far elementary bounds get

For fixed $\delta$ as above let $J_n=\{j:j/n\in I\}$, and put
\[
 B^{(z)}_{jk}=\mathbb E_n R_z(F)R_z(F+1)b_j(F)b_k(F+1).
\]
Every occurrence has at most $\lfloor1/\delta\rfloor$ prime factors per side counted with multiplicity. Either polynomial having a repeated prime in this rough set costs $O_{q,\delta}(n^2q^{-z})$ in the normalized smooth sum by a union bound on $P^2$ and $|H_f|\le2^{1/\delta}\|f\|_\infty$. Each marked divisor is proper and nonconstant. The exact remaining scalar condition is
\[
 \lim_{\delta\downarrow0}\limsup_{n\to\infty}
 \left| n^2\sum_{j,k\in J_n} f(j/n)f(k/n)B^{(z)}_{jk}\right|=0 . \tag{9}
\]
By (6)–(7) this is equivalent to the goal, even with a liminf in $\delta$. No limit exchange is used.

**Unconditional size bound.** Uniformly on $J_n^2$ for fixed $\delta$,
\[
 |B^{(z)}_{jk}|\ll_q z^{-4}\qquad(n\text{ sufficiently large depending on }\delta). \tag{10}
\]
In fact write $a=n-j,b=n-k$, so $.136n<a,b<.401n$. There are $\ll_q q^a/z$ choices of rough $A\in\mathcal M_a$ by the one-residue sieve (cutoff $\lfloor a/3\rfloor$, expected degree $\le z$), and similarly for $B$. For coprime such choices $F=AC,\ F+1=BZ$ as in §3, with $L=n-a-b>.198n$. No prime of degree below $z$ divides $AB$. For the remaining variables the two forbidden residues are distinct by determinant 1. The argument of (8) with cutoff $\lfloor L/3\rfloor$, expected degree $\le2z$, costs $\ll_q z^{-2}$. Together with $q^{-a-b}$ this proves (10). Consequently $o_\delta(n^2)$ exceptional **degree pairs** contribute $o_{q,\delta}(1)$ to (9), including the exact diagonal. This statement is for the rough sums only. One cannot first discard individual unsieved diagonal blocks on this basis.

**One sufficient lemma, still unproved.** For integers $m\ge0$ put $r_m=q^{-m}\sum_{\mathcal M_m}R_z$ and $u_m=q^{-m}\sum_{\mathcal M_m}R_z\mu$, with the common $z=\lceil\delta n\rceil$. It suffices, for a sequence of fixed $\delta\downarrow0$ and for every fixed pair of intervals $U,V\subset I$ with rational endpoints, to show
\[
 n^2\sum_{j/n\in U,\ k/n\in V}
 \big[B^{(z)}_{jk}-S r_{n-j}r_{n-k}u_j u_k\big]=o_{q,\delta,U,V}(1).
 \tag{10a}
\]
Take half-open intervals. This asks only for macroscopic averages. A more local sufficient form, by (10), is $n^4$ times the bracket tending to zero in counting probability on $J_n^2$ for each such fixed $\delta$. In terms of the actual determinant equation the first term in brackets is exactly
\[
 q^{-a-b}\!\!\sum_{\substack{A\in\mathcal M_a,B\in\mathcal M_b\\(A,B)=1}}
 R_z(A)R_z(B)\ \mathbb E_{w\in V_L}
 (\mu R_z)(C_0+Bw)(\mu R_z)(Z_0+Aw). \tag{11}
\]
No estimate uniform in individual $A,B$ or in moving shifts is required. The main term in (10a) is a comparison prediction. I have not established that prediction for translates.

**Why the comparison is harmless.** For $m\ge .599n$,
\[
 |u_m|\le \frac{1}{m\lfloor(m-z)/(z-1)\rfloor!}+O_q(q^{-z/2})
 \quad (z\ge2).
\]
Indeed the generating series for $u_m$ is $(1-X)\prod_{\deg P<z}(1-(X/q)^{\deg P})^{-1}$. The logarithm of the product equals $\sum_{i<z,\ i\ge1}X^i/i$ plus a tail of coefficient $\ell^1$ norm $O_q(q^{-z/2})$, since for $i\ge z$ only proper divisors of $i$ occur. The exponential of the first sum has coefficients $v_0=1$, $m v_m=\sum_{i=1}^{z-1}v_{m-i}$ with $v_i=0$ for $i<0$. Thus $0\le v_m\le1$, $m(v_m-v_{m-1})=-v_{m-z}$ for $m\ge1$, and $v_b\le1/\lfloor b/(z-1)\rfloor!$ by iterating the recurrence in blocks, using monotonicity. Convolution with the exponential of the tail changes each first difference by $O_q(q^{-z/2})$.

Since $r_a,r_b\ll_q1/z$, the normalized total absolute comparison on $J_n^2$ has limsup $\ll_q\delta^{-2}/(\lfloor .5/\delta\rfloor!)^2$ for each sufficiently small fixed $\delta$. For fixed $\delta$, (10) and the comparison bound allow uniform approximation of $f\otimes f$ by rational rectangle steps, with normalized error $O_{q,\delta}(\text{sup error})$. This proves (10a) implies (9). In particular the one-variable cancellation, uniform integrability, degree-pair exceptional budget and lack of a significant comparison term are proved here. What is missing is cancellation in **two** rough Möbius signs after averaging the complementary factors. The sieve (10) alone leaves an $O_q(\delta^{-4})$ bound where a vanishing limit is needed.


## 6. Stress test of the obstruction

Here is a precise sense in which the unresolved interior matters. Fix $q=729$ and any open interval $J$ about $.7$ contained in $(.69,.71)$. There are probability laws on **two** monics $F,G$ of degree $n$, supported on coprime pairs, with the following properties for $n$ large. The parameters and constants may depend on $q,J$.

* For each fixed finite set of primes the divisibility flags on the two sides tend to the independent-across-primes law with local probabilities $(1-2r,r,r,0)$ for neither, left only, right only, both. These are the limiting flags of translates.
* Uniformly outside $(j/n,k/n)\in J^2$, the moments of $b_j(F)b_k(G)$ are $M_{jk}+O_{q,J}(e^{-c n})$ for some $c=c(q,J)>0$.
* The normalized probability $n^2\Pr(F,G\text{ prime})$ can tend to $S$ or to $(1+\epsilon)S$ for a fixed $\epsilon>0$.

This does not reproduce the full CRT identities exactly at finite $n$, all congruence data, prescribed rates in the deleted regions, or the deterministic relation between the two polynomials. In particular it is **not** a counterexample to the desired asymptotic. It tests the proposed inference from local flags and qualitative exponential block estimates alone.

### Construction

Start with independent uniform monics. Put
\[
 g_P(F)=\frac{\mathbf1_{P\mid F}-r}{1-r},\qquad
 W=\prod_P(1-g_P(F)g_P(G))
   =S\mathbf1_{(F,G)=1}\prod_{P\mid FG}\frac{1-r}{1-2r}.
\]
Choose a closed interval $[a,b]\subset 1-J$ of positive width containing $.3$ in its interior. Let $\mathcal A$ be the primes of degree in $[an,bn]$, $c_n=(\sum_{\mathcal A}r)^{-1}$, and
\[
 h_n(F)=\lambda(F)\left(1-c_n\sum_{P\in\mathcal A}\mathbf1_{P\mid F}\right).
\]
Then $c_n\to1/\log(b/a)$ by the prime count and $|h_n|\le1+c_n/a$. Tilt by $W(1+\epsilon h_n(F)h_n(G))$ and normalize the total mass. Both $\epsilon=0$ and $0<\epsilon<1/[2(1+2/(a\log(b/a)))^2]$ work for all sufficiently large $n$.

### Coefficient proof

Use four variables $x,y,X,Y$, the first in each pair tracking the Möbius divisor degree, the second the complementary degree. Include $q^{-1}$ per unit of degree. Extract $[x^j y^{n-j}X^kY^{n-k}]$. For a single prime the unweighted one-side series and the series with the extra Liouville factor are respectively
\[
 L_+(x,y)=\frac{1-rx^d}{1-ry^d},\qquad L_-(x,y)=\frac{1+rx^d}{1+ry^d}.
\]
Their products are $(1-x)/(1-y)$ and $(1-x^2/q)(1-y)/((1-x)(1-y^2/q))$. For either choice, the local series including $W$ is
\[
 L(x,y)L(X,Y)(1-HH'),\quad H=1-\frac1{(1-r)L(x,y)}
\]
with $H'$ the capital-letter version, since the coefficient with $P\nmid F$ is 1. For clarity, $H$ here is the local weighted mean of $g_P$, unrelated to $H_f$.

Use the absolute coefficient norm $\|A\|_R=\sum_\nu|A_\nu|R^{|\nu|}$ at a fixed $R>1$ sufficiently close to 1, say $1.05$. We have $\|H\|_R\ll_q r R^d$ directly by geometric expansion, and the product $\prod_P(1-HH')$ has bounded norm since $R^2<q$. Local reciprocals $(1-HH')^{-1}$ are bounded for these $q,R$ (indeed $\|H\|_R\le 4 rR^d$). In the plus case, apart from $(1-y)^{-1}(1-Y)^{-1}$ all factors have bounded norm. When $j+k\le n/2$, evaluate the numerator at $y=Y=1$ at error $O_q(R^{-n/2})$ in the extracted coefficient, by the omitted tails. This gives $M(x,X)$ because $H=-rx^d/(1-rx^d)$ there. When $j+k>n/2$, both the coefficient and $M_{jk}$ are $O_q(R^{-n/2})$ by the large marked degree sum. Thus the baseline has the claimed estimate everywhere.

For the minus case extract the two poles $(1-x)^{-1}(1-X)^{-1}$, leaving a series $A$ of bounded norm. Requiring $P\mid F$ multiplies the local series by
\[
 D_P=(1-L_-(x,y)^{-1})(1-H')/(1-HH')
     =r(x^d-y^d)+O_{\|\cdot\|_R}(r^2 R^{2d}).
\]
The other side uses $D'_P$ with variables exchanged. A common mark is impossible. Hence the additional multiplier from the two parentheses in $h_n$ is
\[
 (1-c_n\sum_{\mathcal A}D_P)(1-c_n\sum_{\mathcal A}D'_P)
    -c_n^2\sum_{\mathcal A}D_P D'_P .
\]
In **unweighted coefficient norm** at 1 this equals $K(x,y)K(X,Y)+O_{q,J}(q^{-an})$, where
\[
 K(x,y)=1-\sum_{d\in[an,bn]}p_d(x^d-y^d),\qquad
 p_d=c_n q^{-d}\#\mathcal P_d,\qquad \sum p_d=1 .
\]
Indeed $\sum_{\mathcal A}r^2\ll_q q^{-an}$ and the first-order sums have bounded norm at 1. Multiplication by $A$ and coefficient extraction after the two poles preserve the stated uniform error by absolute summation.

Now
\[
 \frac{K(x,y)}{1-x}=\sum_d p_d\left(1+x+\cdots+x^{d-1}+\frac{y^d}{1-x}\right).
\]
For the first part to reach $(j,n-j)$ requires $A$ to supply complementary degree $\ge(1-b)n$ whenever $j<bn$, and if $j\ge bn$ one must also account for additional $x$ degree from $A$. In all cases the first part has total degree $\le bn$, so at least $(1-b)n$ must come from $A$. For the second part, if $j/n\notin J$, either $n-j<d$ or the required additional $y$ degree is at least $n\,\mathrm{dist}([a,b],\mathbb R\setminus(1-J))$. Each coefficient of $K/(1-x)$ has absolute value at most 1. Thus outside the square the perturbation is exponentially small, by the norm bound on $A$. This proves the claimed block estimate after normalization since $j=k=0$ gives mass $1+O_{q,J}(e^{-cn})$.

For any fixed finite set of primes, prescribing divisibility flags merely replaces finitely many local factors by their corresponding restricted series. Their ratios have bounded norm at $R$ by the same inversions. They do not affect the moving marks for large $n$. At $j=k=0$ the plus series then gives the asserted flag probabilities by evaluating at $x=X=0,y=Y=1$, and the minus estimate still applies. Finally for distinct primes of degree $n$, both $h_n=-1$ and $W=S(1+O_q(q^{-n}))$. The prime count gives the two different limits. This shows why even strong information away from a small open patch cannot simply be extended to that patch.

### Finite falsification checks

[checks.py](../checks/research/checks.py) uses only Python's standard library. checks.txt records the run. It checks the strict power inequalities by clearing denominators, compares 10,385 bidegree coefficients for the two expressions for $C_1$ through degree 31, and enumerates the comparison model in exact rationals at $n=10$, $q=3,729$, with just degree 3 marked. The last is a finite stress test, not a sequence of fixed-width intervals. The calculation groups polynomials by the number of distinct primes of each degree, counts disjoint supports by binomials, sums exponent assignments with and without $(-1)^\Omega$, and divides out the common $S$. It verifies the count $q^n$, zero row sums, symmetry and the weighted moment against an independent prime-power sum.

An initial assertion that the neighboring peak would be at **8** failed. The cofactor variable contains $y^3(1-y)$, so the adjacent marked degrees are **7 and 6**. For 729 the raw perturbation divided by $S$ before multiplying by $\epsilon$ gives about $0.998632$ at $(7,7)$, $0.997266$ at $(6,6)$ and $1.06\cdot10^{-11}$ at $(8,8)$. The largest absolute entry outside $\{6,7\}^2$ is about $0.001372$. The raw mass change is about $6.66\cdot10^{-18}$ in those units while the normalized prime probability rises by about $0.5000\%$ with the script's finite positive tilt. At $q=3$ leakage is much larger, about $0.4105$, so exact compact support would be false. The analytic claim concerns fixed positive separation in normalized degree as $n$ grows.

## 7. Checkpoint and next step

**Checked computationally** are the finite arithmetic, coefficient comparisons and model tests described above. **Derived here**, with published inputs and no reliance on the proposed twisted geometry, are (2)–(8), (10), the implication from (10a), the comparison construction and the $3^{14}$ deduction. These are working proofs and have not had independent review. **Unproved at 729** are (9), (10a) and the full prime-pair asymptotic. The model is an obstruction to a line of inference and says nothing about the actual sign of $\Delta_n$.

The next targeted calculation is to fix two narrow **positive-width** complementary-degree intervals around $.3$, take coprime rough $A,B$ in them and retain the relation $AC\equiv-1\bmod B$ in (11). For each fixed $B$ and $C$ coprime to $B$, $A$ must lie in the inverse residue class $-C^{-1}\bmod B$. Split $A$ into that representative and a multiple of $B$ on the side $a\ge b$ (exchange orientations for $a<b$). Seek cancellation after summing over representatives and $B$, with $Z=(AC+1)/B$ still present. A direct estimate only in the multiple of $B$ degenerates at $a=b$. By (10) one can first omit $|a-b|\le\tau n$ at cost $O_q(\tau\delta^{-4})$ for fixed $\delta$ and large $n$ (plus $O_q(\delta^{-4}/n)$). The objective is a signed rectangle estimate at each fixed separation, followed by $\tau\downarrow0$ before $\delta\downarrow0$. The same argument would be needed across the support of $f$, not just at the sample square. Neither the model nor the one-variable factorial estimate supplies that cancellation.
