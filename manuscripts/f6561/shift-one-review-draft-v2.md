# A self-contained Section 6 calculation at $q=3^8$ with shift $1$ (v2)

**Conditional review draft (v2).** Fix $p=3$, $q=3^8=6561$, and let $d\to\infty$ through positive integers. Write $\mathcal M_j$ for the $q^j$ monic polynomials of degree $j$ in $\mathbb F_q[T]$ (with $\mathcal M_0=\{1\}$), $\mathcal M=\bigsqcup_{j\ge0}\mathcal M_j$ for the set of all monic polynomials, and $V_t=\{h\in\mathbb F_q[T]:\deg h<t\}$ for integers $t\ge0$ (with $\deg 0=-\infty$, so $V_0=\{0\}$ and $|V_t|=q^t$). Count monic irreducible pairs of shift $1$ by their first member,

$$
\pi_2(d;1)=\#\{f\in\mathcal M_d:\ f,\ f+1\text{ are irreducible}\}.
$$

Subject only to the two cited estimates **S** and **SS** below, the deduction gives

$$
\boxed{\displaystyle
\pi_2(d;1)=\mathfrak S_q(1)\frac{q^d}{d^2}
+O_q\!\left(q^{(149993/150000)d}\right),\qquad
\mathfrak S_q(1)=\prod_P\left(1-\frac{1}{(q^{\deg P}-1)^2}\right),
}
$$

where $P$ runs over monic irreducibles in $\mathbb F_q[T]$. Since $\frac{149993}{150000}=\frac{299986}{300000}<\frac{299993}{300000}$, this also implies the weaker error bound $O_q(q^{(299993/300000)d})$ displayed in [shift-one-review-draft.md](shift-one-review-draft.md). No optimality is asserted.

## Sources, scope, and changes from v1

This v2 draft replaces three external citations from [shift-one-review-draft.md](shift-one-review-draft.md) — Sawin–Shusterman's Theorem 4.5, Proposition 4.2, and Proposition 6.2 — with self-contained elementary arguments, leaving **only two** external upstream estimates:

- **S** (Will Sawin, [*Square-root cancellation for sums of factorization functions over squarefree progressions in $\mathbb F_q[t]$*, arXiv:2102.09730v2](https://arxiv.org/abs/2102.09730v2), Proposition 8.16, pp. 69–70; cf. Theorem 1.2, p. 2, and Lemma 8.15, p. 67): Let $0<\theta<1$ and let $q$ be a prime power satisfying
  $$
  q>B_\theta^2,\qquad B_\theta:=2^{\theta/(1-\theta)}\frac{e(1+\theta)}{1-\theta},\qquad \Delta:=\frac12-\log_q B_\theta>0.
  $$
  Then uniformly for integers $n,m$ with $2\le m\le\theta n$, every monic squarefree $g\in\mathcal M_m$, and every unit $a\in(\mathbb F_q[T]/(g))^\times$,
  $$
  \left|\sum_{\substack{f\in\mathcal M_n\\f\equiv a\pmod g}}\Lambda(f)-\frac{q^n}{\varphi(g)}\right|\ll_{q,\theta}q^{(1-\Delta)(n-m)},
  $$
  where $\varphi(g)=\#(\mathbb F_q[T]/(g))^\times$. Proposition 8.16 states $m\le\theta n$ for natural numbers $m$, while Lemma 8.15 in its proof starts at $m=2$; we invoke **S** only for $2\le m\le\theta n$ and prove $m=1$ directly in §2.

- **SS** (Will Sawin and Mark Shusterman, [*On the Chowla and twin primes conjectures over $\mathbb F_q[T]$*, arXiv:1808.04001v2](https://arxiv.org/abs/1808.04001v2), Theorem 2.1, p. 8): Let $q$ be an odd prime power, let $1\le t\le m$ be integers, let $g\in\mathcal M_m$ be squarefree, let $f\in\mathbb F_q[T]$, and let $\chi:(\mathbb F_q[T]/(g))^\times\to\mathbb C^\times$ be a nontrivial multiplicative character. Then
  $$
  \left|\sum_{\substack{h\in V_t\\\gcd(f+h,g)=1}}\chi(f+h)\right|\le(\sqrt q+1)\binom{m-1}{t}q^{t/2}.
  $$

**Why v2 avoids SS Theorem 4.5, Proposition 4.2, and Proposition 6.2.** In `arXiv:1808.04001v2`, the proof of Theorem 4.5 (pp. 22–23) splits $g=z+Pf$ by residues modulo an auxiliary prime $P$, which can fail to preserve monicity of $a_i+zM_i$ when $\ell_i=m_i+1$ and $\deg P\ge2$, passes through the non-coprime inclusion–exclusion case of Proposition 4.3, and quotes $\beta/(2p)$ in prose against $\beta/p$ in (4.35). Moreover, the coprime case of Proposition 4.3 cites Proposition 4.2 (a square-in-progression bound) without proof. In v2:

1. §2 proves the singular-series evaluation and truncation directly from the Euler product on $|u|\le\sqrt q$ (replacing SS Proposition 6.2).
2. §3 proves the coprime linear-forms Möbius estimate (**Proposition A**) directly from **SS (Theorem 2.1)**, using an elementary square-counting bound modulo $M_1^2$ (**Lemma P**) that covers shared primes $\gcd(J,M_1)\ne1$ uniformly (replacing SS Proposition 4.2 and Proposition 4.3).
3. §4 applies Proposition A directly to the small-divisor branch and uses an explicit monic prime-$\pi$ residue split $h=u+\pi(T+g)$ on the complementary branch, discarding at most two non-coprime residue classes modulo $\pi$ (replacing SS Theorem 4.5).

**Status disclaimer.** The proofs of **S** and **SS** (including their geometric inputs) are assumed from the cited arXiv preprints. The published journal texts have not been sight-checked. This draft has not been independently verified by a human, has not been formalized in Lean, and makes no claim of novelty or priority.

---

## 1. Convolution and outer split

Let $\mu:\mathcal M\to\{-1,0,1\}$ be the polynomial Möbius function ($\mu(1)=1$, $\mu(P_1\cdots P_r)=(-1)^r$ for distinct monic irreducibles $P_j$, and $\mu(f)=0$ if $P^2\mid f$ for some monic irreducible $P$), and let $\Lambda:\mathcal M\to\mathbb Z_{\ge0}$ be the von Mangoldt function ($\Lambda(P^a)=\deg P$ for monic irreducible $P$ and integer $a\ge1$, and $\Lambda(f)=0$ otherwise). All divisors below are monic.

**Lemma 1.1.** *For every $f\in\mathcal M_d$ with $d\ge1$,*

$$
\Lambda(f)=-\sum_{M\mid f}(\deg M)\mu(M).
$$

*Proof.* Factor $f=P_1^{e_1}\cdots P_r^{e_r}$ into distinct monic irreducibles with $r\ge1$ and $e_j\ge1$. Only the squarefree monic divisors $M_I=\prod_{j\in I}P_j$ ($I\subseteq\{1,\dots,r\}$) satisfy $\mu(M_I)\ne0$, with $\mu(M_I)=(-1)^{|I|}$ and $\deg M_I=\sum_{j\in I}\deg P_j$. Interchanging sums and writing $I=\{j\}\sqcup I'$ with $I'\subseteq\{1,\dots,r\}\setminus\{j\}$ gives

$$
-\sum_{M\mid f}(\deg M)\mu(M)
=-\sum_{j=1}^r(\deg P_j)\sum_{\substack{I\subseteq\{1,\dots,r\}\\j\in I}}(-1)^{|I|}
=\sum_{j=1}^r(\deg P_j)\sum_{I'\subseteq\{1,\dots,r\}\setminus\{j\}}(-1)^{|I'|}
=\sum_{j=1}^r(\deg P_j)(1-1)^{r-1}.
$$

When $r=1$ (so $f=P_1^{e_1}$) this equals $\deg P_1=\Lambda(f)$; when $r\ge2$ every term vanishes, giving $0=\Lambda(f)$. $\square$

Define the weighted twin-prime sum $\mathcal T_d:=\sum_{f\in\mathcal M_d}\Lambda(f)\Lambda(f+1)$. Substituting Lemma 1.1 for $\Lambda(f)$ and setting $f=NM$ (the $k=0$ weight vanishes) gives

$$
\mathcal T_d
=-\sum_{k=1}^d k\sum_{M\in\mathcal M_k}\mu(M)\sum_{N\in\mathcal M_{d-k}}\Lambda(1+NM).
$$

For $1\le d<2000$, both $\pi_2(d;1)\le q^d$ and $\mathfrak S_q(1)q^d/d^2$ are bounded by a finite constant depending only on $q$, so the main asymptotic holds trivially on $1\le d<2000$ by adjusting the implied constant in $O_q(\cdot)$. **Assume $d\ge2000$ throughout §§1–5.**

Set

$$
\theta=\frac{7}{10},\qquad K=\left\lfloor\frac{7d}{10}\right\rfloor\ge1400,\qquad r=d-k,\qquad \beta=\frac{1}{1000},\qquad \gamma_0=\frac{\beta}{p}=\frac{1}{3000}.
$$

Split the outer sum into small moduli ($1\le k\le K$) and large moduli ($K+1\le k\le d$):
- For $1\le k\le K$, we have $k\le\theta d$ and $r=d-k\ge\frac{3}{10}d\ge600$.
- For $K+1\le k\le d$, we have $k>\frac{7}{10}d\ge1400$ (so $k\ge1401$) and $0\le r=d-k<\frac{3}{7}k$.

---

## 2. Small moduli ($1\le k\le K$) and singular series

### Field-size check (pure rational bounds)

We verify $q>B_{7/10}^2$ and $\Delta>1/243$ without floating-point rounding. First,

$$
e=\sum_{j=0}^5\frac{1}{j!}+\sum_{j=6}^\infty\frac{1}{j!}
<\left(1+1+\frac12+\frac16+\frac{1}{24}+\frac{1}{120}\right)+\frac{1}{720}\sum_{t=0}^\infty\frac{1}{6^t}
=\frac{163}{60}+\frac{1}{600}=\frac{1631}{600}<\frac{68}{25},
$$

while $e>\sum_{j=0}^4\frac{1}{j!}=\frac{65}{24}>\frac{27}{10}$. Next, $63^3=250{,}047>250{,}000=2\cdot50^3$, so $2^{1/3}<\frac{63}{50}$ and $2^{7/3}=4\cdot2^{1/3}<\frac{126}{25}$. Therefore

$$
B_{7/10}=2^{7/3}\frac{17e}{3}<\frac{126}{25}\cdot\frac{17}{3}\cdot\frac{68}{25}=\frac{48{,}552}{625}<78<81=\sqrt q,
$$

since $78\cdot625=48{,}750>48{,}552$. Hence $q=6561>B_{7/10}^2$. Moreover,

$$
\ln\frac{81}{B_{7/10}}>\ln\frac{81}{78}=\ln\frac{27}{26}=-\ln\!\left(1-\frac{1}{27}\right)=\sum_{j=1}^\infty\frac{1}{j\cdot27^j}>\frac{1}{27},
$$

and $e^9>\left(\frac{27}{10}\right)^9=\frac{3^{27}}{10^9}=\frac{7{,}625{,}597{,}484{,}987}{10^9}>6561$, so $\ln q<9$. Consequently

$$
\Delta=\frac{\ln(81/B_{7/10})}{\ln q}>\frac{1/27}{9}=\frac{1}{243},\qquad \frac{3\Delta}{10}>\frac{1}{810}.
$$

### Degree $k=1$ (direct check) and $2\le k\le K$

**Degree $k=1$.** Let $M=T-a\in\mathcal M_1$ ($a\in\mathbb F_q$). For every $h\ge1$, writing $f(T)=f_0(T)(T-a)+c$ ($f_0\in\mathcal M_{h-1}$, $c=f(a)\in\mathbb F_q$) shows that each residue $c\in\mathbb F_q$ occurs $q^{h-1}$ times among $f\in\mathcal M_h$. Extend each multiplicative character $\chi$ of $\mathbb F_q^\times$ by $\chi(0)=0$, and consider $L(u,\chi):=\sum_{f\in\mathcal M}\chi(f(a))u^{\deg f}$ on $|u|<1/q$. By complete multiplicativity and unique factorization, $L(u,\chi)=\prod_P(1-\chi(P(a))u^{\deg P})^{-1}$, so $[u^d]\,uL'(u,\chi)/L(u,\chi)=\sum_{f\in\mathcal M_d}\Lambda(f)\chi(f(a))$. On the other hand:
- if $\chi\ne\chi_0$, then $\sum_{c\in\mathbb F_q}\chi(c)=0$, so $L(u,\chi)=1$ and $[u^d]\,uL'/L=0$;
- if $\chi=\chi_0$, then $\sum_{c\in\mathbb F_q}\chi_0(c)=q-1$, so $L(u,\chi_0)=1+\sum_{h=1}^\infty(q-1)q^{h-1}u^h=\frac{1-u}{1-qu}$ and $[u^d]\,uL'/L=q^d-1$.

Averaging over the $q-1$ characters of $\mathbb F_q^\times$ and using the bijection $N\mapsto1+N(T-a)$ from $\mathcal M_{d-1}$ onto $\{f\in\mathcal M_d:f(a)=1\}$ yields

$$
\sum_{N\in\mathcal M_{d-1}}\Lambda(1+N(T-a))=\frac{q^d-1}{q-1}=\frac{q^d}{\varphi(T-a)}-\frac{1}{q-1}.
$$

**Degrees $2\le k\le K$.** Only squarefree $M\in\mathcal M_k$ contribute because of $\mu(M)$. For each such $M$, $1\in(\mathbb F_q[T]/(M))^\times$ and $N\mapsto f=1+NM$ is a bijection from $\mathcal M_{d-k}$ onto $\{f\in\mathcal M_d:f\equiv1\pmod M\}$ (with inverse $N=(f-1)/M$). Applying **S** with $(n,m,g,a)=(d,k,M,1)$ (so $2\le k\le\theta d$) gives uniformly

$$
\sum_{N\in\mathcal M_{d-k}}\Lambda(1+NM)=\frac{q^d}{\varphi(M)}+O_q\!\left(q^{(1-\Delta)(d-k)}\right),
$$

and the degree-one identity above satisfies the same bound since $1/(q-1)\le q^{(1-\Delta)(d-1)}$. Summing absolute errors over $1\le k\le K$ (at most $q^k$ moduli of degree $k$) and using $d-k\ge3d/10$ gives

$$
|E_{\mathrm{small}}|\ll_q\sum_{k=1}^K kq^k q^{(1-\Delta)(d-k)}
=q^d\sum_{k=1}^K kq^{-\Delta(d-k)}
\le d^2 q^{(1-3\Delta/10)d}
\le d^2 q^{(1-1/810)d}.
$$

### Singular-series evaluation and truncation

Write $|P|:=q^{\deg P}$ for monic irreducibles $P$, and define $a_k:=\sum_{M\in\mathcal M_k}\mu(M)/\varphi(M)$ for $k\ge0$ ($a_0=1$). For $|u|<1$, we have $\sum_P\frac{|u|^{\deg P}}{|P|-1}\le\sum_{j=1}^\infty q^j\frac{|u|^j}{q^j-1}\le\frac{q}{q-1}\sum_{j=1}^\infty|u|^j<\infty$, so multiplicativity of $\mu/\varphi$ and unique factorization of squarefree monic polynomials yield

$$
Z(u):=\sum_{k=0}^\infty a_k u^k=\prod_P\left(1-\frac{u^{\deg P}}{|P|-1}\right)\qquad(|u|<1).
$$

Likewise, unique factorization of $\mathcal M$ gives $(1-u)^{-1}=\sum_{k=0}^\infty u^k=\prod_P(1-|P|^{-1}u^{\deg P})^{-1}$ on $|u|<1$. Since

$$
\frac{1-\frac{x}{|P|-1}}{1-\frac{x}{|P|}}=1-\frac{x}{(|P|-1)(|P|-x)},
$$

setting $x=u^{\deg P}$ gives $Z(u)=(1-u)G(u)$ on $|u|<1$, where

$$
G(u):=\prod_P\left(1-w_P(u)\right),\qquad w_P(u):=\frac{u^{\deg P}}{(|P|-1)(|P|-u^{\deg P})}.
$$

On the closed disk $|u|\le\sqrt q=81$, every monic irreducible $P$ of degree $j\ge1$ satisfies $|u|^j\le q^{j/2}\le\frac{1}{81}|P|$, so $|P|-|u|^j\ge\frac{80}{81}|P|$ and $|P|-1\ge\frac{6560}{6561}|P|$, whence $|w_P(u)|<2q^{-3j/2}$. Summing over all monic irreducibles (at most $q^j$ of degree $j$) gives

$$
\sum_P\sup_{|u|\le\sqrt q}|w_P(u)|\le\sum_{j=1}^\infty q^j\cdot 2q^{-3j/2}=\frac{2}{\sqrt q-1}=\frac{1}{40}<\infty.
$$

By Weierstrass's theorem for infinite products of holomorphic functions, $G(u)$ and hence $Z(u)=(1-u)G(u)$ extend holomorphically to an open neighborhood of $|u|\le\sqrt q$. In particular, $M_Z:=\sup_{|u|=\sqrt q}|Z(u)|<\infty$, and Cauchy's coefficient inequality on $|u|=\sqrt q$ gives

$$
|a_k|\le M_Z\,q^{-k/2}\qquad\text{for every }k\ge0.
$$

Differentiating $Z(u)=(1-u)G(u)$ inside $|u|<\sqrt q$ and evaluating at $u=1$ yields

$$
\sum_{k=1}^\infty k a_k=Z'(1)=-G(1)=-\prod_P\left(1-\frac{1}{(|P|-1)^2}\right)=-\mathfrak S_q(1).
$$

Every factor $1-(|P|-1)^{-2}$ lies in $[1-6560^{-2},1)$ and $\sum_P(|P|-1)^{-2}<\frac{1}{40}<\infty$, so the product converges absolutely to a strictly positive constant $\mathfrak S_q(1)>0$. Truncating at $K=\lfloor7d/10\rfloor$ (so $K>\frac{7}{10}d-1$) gives

$$
-q^d\sum_{k=1}^K k\sum_{M\in\mathcal M_k}\frac{\mu(M)}{\varphi(M)}
=q^d\mathfrak S_q(1)+E_{\mathrm{tail}},\qquad
|E_{\mathrm{tail}}|=q^d\left|\sum_{k=K+1}^\infty k a_k\right|
\le M_Z q^d\sum_{k=K+1}^\infty kq^{-k/2}
\ll_q d\,q^{(1-7/20)d}.
$$

---

## 3. Self-contained primitive linear-forms estimate (Proposition A)

In this section $q=p^e$ can be any odd prime power. Write $\omega(S)$ for the number of distinct monic irreducible divisors of a nonzero polynomial $S\in\mathbb F_q[T]$, and $\operatorname{rad}(S)$ for their product (with $\operatorname{rad}(c)=1$ for $c\in\mathbb F_q^\times$).

**Proposition A.** *Fix $\epsilon,\delta>0$, $0<\beta<1/2$, $n\in\{1,2\}$, and an odd prime power $q=p^e$ satisfying*

$$
q>(peC)^{\frac{2}{1-2\beta}},\qquad C:=n\max\!\left(1+\frac2\epsilon,\ \frac1\epsilon+\frac1\delta\right).
$$

*Then uniformly for all integers $D\ge1$ and $m_i,\ell_i\ge0$ ($1\le i\le n$) satisfying $D\ge\epsilon m_i$, $D\ge\delta\ell_i$, and $\ell_i\ne D+m_i$, and all monic pairs $(a_i,M_i)\in\mathcal M_{\ell_i}\times\mathcal M_{m_i}$ satisfying $\gcd(a_i,M_i)=1$ ($1\le i\le n$) and, when $n=2$,*

$$
\left(\frac{a_1}{M_1}\right)'\ne\left(\frac{a_2}{M_2}\right)',
$$

*one has*

$$
\left|\sum_{g\in\mathcal M_D}\prod_{i=1}^n\mu(a_i+gM_i)\right|\ll_{\epsilon,\delta,\beta,n,q}q^{(1-\beta/p)D}.
$$

We establish Proposition A from **SS (Theorem 2.1)** via four elementary lemmas.

### Lemma W (Elementary $\omega$-bound)

*For any real $A\ge1$, integer $K_0\ge1$, and nonzero $S\in\mathbb F_q[T]$,*

$$
A^{\omega(S)}\le A^{q^{K_0+1}}\,A^{\frac{\deg S}{K_0+1}}.
$$

*In particular, whenever $\deg S\le\kappa D$, for any $\zeta>0$ one has $A^{\omega(S)}\ll_{q,A,\kappa,\zeta}q^{\zeta D}$.*

*Proof.* The number of monic polynomials (hence of monic irreducibles) in $\mathbb F_q[T]$ of degree at most $K_0$ is $\sum_{j=1}^{K_0}q^j<q^{K_0+1}$. Every remaining distinct monic irreducible divisor of $S$ has degree at least $K_0+1$, so there are at most $\frac{\deg S}{K_0+1}$ of them. Thus $\omega(S)\le q^{K_0+1}+\frac{\deg S}{K_0+1}$. Choosing $K_0\ge1$ so that $\frac{\kappa}{K_0+1}\log_q A\le\zeta$ yields the second claim. $\square$

### Derivative-fiber parametrization and Lemma R (Pellet + resultant-norm factorization)

For $D\ge1$, put $\tau:=\lceil D/p\rceil=\lfloor\frac{D-1}{p}\rfloor+1$ and define

$$
\mathcal R:=\left\{T^D+\sum_{\substack{0\le k\le D-1\\p\nmid k}}c_k T^k:\ c_k\in\mathbb F_q\right\}\subset\mathcal M_D.
$$

Then $|\mathcal R|=q^{D-\tau}$. Since $\mathbb F_q$ is finite (hence perfect), $c\mapsto c^p$ is a bijection on $\mathbb F_q$, so $s\mapsto s^p$ maps $V_\tau$ bijectively onto $\{h\in V_D:h\in\mathbb F_q[T^p]\}$. Consequently $(r,s)\mapsto g=r+s^p$ is a bijection $\mathcal R\times V_\tau\to\mathcal M_D$. Moreover, if $r_1,r_2\in\mathcal R$ satisfy $r_1'=r_2'$, then $r_1-r_2\in\mathbb F_q[T^p]\cap V_D$ has all $T^{pj}$-coefficients zero by definition of $\mathcal R$, so $r_1=r_2$; thus $r\mapsto r'$ is **injective** from $\mathcal R$ into $V_D$.

Let $\psi:\mathbb F_q\to\{-1,0,1\}$ be the quadratic character ($\psi(0)=0$, $\psi(x)=x^{(q-1)/2}$ for $x\in\mathbb F_q^\times$). For any monic $F(T)=\prod_{u=1}^N(T-\xi_u)\in\mathcal M_N$ ($N\ge1$, roots $\xi_u\in\overline{\mathbb F}_q$), define its discriminant directly via the Vandermonde product $\Delta(F):=\prod_{1\le u<v\le N}(\xi_u-\xi_v)$:

$$
\operatorname{Disc}(F):=\Delta(F)^2=(-1)^{N(N-1)/2}\prod_{u=1}^N F'(\xi_u)\in\mathbb F_q,
$$

where the second equality holds identically in characteristic $p$ (including when $p\mid N$ or $F'=0$) because $F'(\xi_u)=\prod_{v\ne u}(\xi_u-\xi_v)$.

- **Pellet's formula:** For every $F\in\mathcal M_N$ ($N\ge1$), $\mu(F)=(-1)^N\psi(\operatorname{Disc}(F))$. Indeed, if $F$ is not squarefree then $\operatorname{Disc}(F)=0$ and both sides vanish. If $F=P_1\cdots P_t$ is a product of $t$ distinct monic irreducibles, the $q$-power Frobenius permutes the $N$ roots of $F$ as a product of $t$ disjoint cycles of lengths $\deg P_j$, whose permutation sign is $\prod_{j=1}^t(-1)^{\deg P_j-1}=(-1)^{N-t}$. Hence $\Delta(F)^q=(-1)^{N-t}\Delta(F)$, so $\psi(\operatorname{Disc}(F))=\Delta(F)^{q-1}=(-1)^{N-t}=(-1)^N\mu(F)$.

**Lemma R.** *Fix $(a_i,M_i)\in\mathcal M_{\ell_i}\times\mathcal M_{m_i}$ with $\gcd(a_i,M_i)=1$ and $\ell_i\ne D+m_i$, and fix $r\in\mathcal R$. Set $N_i:=\max(\ell_i,D+m_i)\ge D\ge1$, $F_i(s):=a_i+(r+s^p)M_i\in\mathcal M_{N_i}$ for $s\in V_\tau$, and*

$$
D_{r,i}:=M_i F_i'(s)-M_i' F_i(s)=M_i^2 r'+a_i' M_i-a_i M_i'\in\mathbb F_q[T],
$$

*which is independent of $s$.*
1. *If $D_{r,i}=0$, then $\mu(F_i(s))=0$ for every $s\in V_\tau$.*
2. *If $D_{r,i}\ne0$, define the monic squarefree polynomials*
   $$
   E_{r,i}:=\prod_{\substack{P\mid D_{r,i}\\P\nmid M_i}}P,\qquad
   E_{1,r,i}:=\prod_{\substack{P\mid D_{r,i}\\P\nmid M_i\\2\nmid v_P(D_{r,i})}}P,
   $$
   *and let $f_{r,i}\in V_{\deg E_{r,i}}$ be the unique polynomial satisfying $f_{r,i}^p\equiv a_i M_i^{-1}+r\pmod{E_{r,i}}$ (with $f_{r,i}=0$ if $E_{r,i}=1$). Define $\chi_{r,i}:(\mathbb F_q[T]/(E_{r,i}))^\times\to\{\pm1\}$ by $\chi_{r,i}(x):=\prod_{P\mid E_{1,r,i}}\psi_P(x\bmod P)$ (where $\psi_P(y)=y^{(|P|-1)/2}$ on $(\mathbb F_q[T]/(P))^\times$, and the empty product is $1$), extended by $\chi_{r,i}(x):=0$ when $\gcd(x,E_{r,i})\ne1$. Then there exists a sign $S_{r,i}\in\{\pm1\}$, independent of $s$, such that*
   $$
   \mu(F_i(s))=S_{r,i}\,\chi_{r,i}(f_{r,i}+s)\qquad\text{for every }s\in V_\tau.
   $$

*Proof.* Since $g=r+s^p\in\mathcal M_D$ and $\ell_i\ne D+m_i$, $F_i(s)$ is monic of degree $N_i\ge1$ for every $s\in V_\tau$, and $(s^p)'=0$ gives $M_i F_i'-M_i' F_i=M_i^2 r'+a_i'M_i-a_i M_i'=D_{r,i}$. Also $\gcd(F_i(s),M_i)=\gcd(a_i,M_i)=1$.

If $D_{r,i}=0$, then $M_i F_i'=M_i' F_i$, so $\gcd(F_i,M_i)=1$ forces $F_i\mid F_i'$. As $\deg F_i'<N_i=\deg F_i$, we get $F_i'=0$, hence $F_i\in\mathbb F_q[T^p]$ is a $p$-th power of degree $N_i\ge1$ (over perfect $\mathbb F_q$ with $p\ge3$), so $\mu(F_i(s))=0$.

Now suppose $D_{r,i}=\lambda_{r,i}\prod_P P^{e_P}\ne0$ ($\lambda_{r,i}\in\mathbb F_q^\times$, $e_P=v_P(D_{r,i})\ge0$). Write $F_i(s)(T)=\prod_{u=1}^{N_i}(T-\xi_u)$ in $\overline{\mathbb F}_q[T]$. At each root $\xi_u$ of $F_i(s)$, we have $D_{r,i}(\xi_u)=M_i(\xi_u)F_i'(\xi_u)$, so

$$
\prod_{u=1}^{N_i}D_{r,i}(\xi_u)
=(-1)^{N_i(N_i-1)/2}\left(\prod_{u=1}^{N_i}M_i(\xi_u)\right)\operatorname{Disc}(F_i(s)).
$$

Writing $M_i(T)=\prod_{v=1}^{m_i}(T-\eta_v)$, we get $\prod_{u=1}^{N_i}M_i(\xi_u)=(-1)^{N_i m_i}\prod_{v=1}^{m_i}F_i(s)(\eta_v)=(-1)^{N_i m_i}\prod_{v=1}^{m_i}a_i(\eta_v)=(-1)^{N_i m_i}\operatorname{Res}(M_i,a_i)\in\mathbb F_q^\times$, a nonzero constant independent of $s$ because $\gcd(a_i,M_i)=1$. On the left-hand side, for every monic irreducible $P(T)=\prod_{w=1}^{\deg P}(T-\zeta_w)$ with residue field $K_P=\mathbb F_q[T]/(P)$,

$$
\prod_{u=1}^{N_i}P(\xi_u)
=(-1)^{N_i\deg P}\prod_{w=1}^{\deg P}F_i(s)(\zeta_w)
=(-1)^{N_i\deg P}N_{K_P/\mathbb F_q}(F_i(s)\bmod P).
$$

For every $x\in K_P$, $\psi(N_{K_P/\mathbb F_q}(x))=x^{(|P|-1)/2}=\psi_P(x)$ (with $\psi_P(0)=0$). Applying $\psi$ to both sides of the product identity and invoking Pellet's formula gives

$$
\mu(F_i(s))=S'_{r,i}\prod_{P\mid D_{r,i}}\psi_P(F_i(s)\bmod P)^{e_P}
$$

for a sign $S'_{r,i}\in\{\pm1\}$ independent of $s$. For every $P\mid\gcd(D_{r,i},M_i)$, $F_i(s)\equiv a_i\pmod P$ is a fixed unit in $K_P^\times$ independent of $s$, so those factors fold into the sign. For $P\mid E_{r,i}$, we have $P\nmid M_i$. Because $E_{r,i}$ is squarefree, $\mathbb F_q[T]/(E_{r,i})\cong\prod_{P\mid E_{r,i}}K_P$ is a product of finite fields of characteristic $p$, on which $x\mapsto x^p$ is a ring automorphism; hence there is a unique $f_{r,i}\in V_{\deg E_{r,i}}$ with $f_{r,i}^p\equiv a_i M_i^{-1}+r\pmod{E_{r,i}}$. Then

$$
F_i(s)=a_i+(r+s^p)M_i\equiv M_i(f_{r,i}^p+s^p)=M_i(f_{r,i}+s)^p\pmod{E_{r,i}}.
$$

For each $P\mid E_{r,i}$, $P\mid F_i(s)$ iff $P\mid(f_{r,i}+s)$, and since $p$ is odd, $\psi_P((f_{r,i}+s)^p)=\psi_P(f_{r,i}+s)$. Absorbing the fixed units $\prod_{P\mid E_{r,i}}\psi_P(M_i\bmod P)^{e_P}\in\{\pm1\}$ into $S_{r,i}\in\{\pm1\}$ gives $\mu(F_i(s))=S_{r,i}\,\chi_{r,i}(f_{r,i}+s)$ for all $s\in V_\tau$ (including when $E_{r,i}=1$, where $\chi_{r,i}\equiv1$). $\square$

### Lemma D (Derivative congruence bound)

*Let $D\ge1$, let $U\in\mathcal M_\ell$ ($\ell\ge0$) be squarefree, and let $\alpha\in\mathbb F_q[T]$. Then*

$$
\#\{r\in\mathcal R:\ r'\equiv\alpha\pmod U\}\le q^{-\min(\ell,\,\lfloor(D-1)/p\rfloor)}|\mathcal R|.
$$

*Proof.* Group the exponents $k=pj+\nu$ ($1\le\nu\le p-1$) of $r\in\mathcal R$ by their residue modulo $p$ to write $r(T)=\delta_{p\mid D}T^D+\sum_{\nu=1}^{p-1}T^\nu r_\nu(T)^p$, where $\delta_{p\mid D}\in\{0,1\}$ is the indicator of $p\mid D$ and each $r_\nu$ is a polynomial over $\mathbb F_q$. Differentiating yields

$$
r'(T)=r_1(T)^p+\sum_{\nu=2}^{p-1}\nu T^{\nu-1}r_\nu(T)^p.
$$

Let $L_1:=\#\{j\ge0:pj+1\le D-1\}$ be the number of free coefficients of $r$ at exponents $k\equiv1\pmod p$ below $D$. Then $r_1(T)=\delta_{D\equiv1\bmod p}T^{L_1}+\tilde r_1(T)$, where $\tilde r_1$ ranges freely and uniformly over $V_{L_1}$ independently of $(r_2,\dots,r_{p-1})$. Writing $D-1=q_0 p+r_0$ ($0\le r_0\le p-1$) gives $\lfloor\frac{D-1}{p}\rfloor=q_0$, while $L_1=q_0$ if $r_0=0$ and $L_1=q_0+1$ if $r_0\ge1$ (and $L_1=0=q_0$ when $D=1$); thus always $L_1\ge\lfloor\frac{D-1}{p}\rfloor$.

Fix any choice of $(r_2,\dots,r_{p-1})$. Because $U$ is squarefree, $x\mapsto x^p$ is bijective on $\mathbb F_q[T]/(U)$, so $r'\equiv\alpha\pmod U$ is equivalent to a single congruence $\tilde r_1\equiv\tilde\beta\pmod U$ for a unique class $\tilde\beta\bmod U$. As $\tilde r_1$ runs over $V_{L_1}$:
- if $\ell\le L_1$, Euclidean division by $U$ shows there are exactly $q^{L_1-\ell}=q^{-\ell}|V_{L_1}|$ solutions;
- if $\ell>L_1$, two distinct elements of $V_{L_1}$ cannot be congruent modulo $U$, leaving at most $1=q^{-L_1}|V_{L_1}|$ solution.

Summing over all $|\mathcal R|/|V_{L_1}|$ choices of $(r_2,\dots,r_{p-1})$ gives at most $q^{-\min(\ell,L_1)}|\mathcal R|\le q^{-\min(\ell,\lfloor(D-1)/p\rfloor)}|\mathcal R|$ elements $r\in\mathcal R$. $\square$

### Lemma P (Square-counting modulo $M_1^2$ with shared primes)

*Let $q$ be an odd prime power, let $D\ge1$ and $m_1\ge0$ be integers, let $M_1\in\mathcal M_{m_1}$, $C_0\in\mathbb F_q[T]$, $\lambda\in\mathbb F_q^\times$, and let $J\in\mathcal M$ be monic and **squarefree** (with no assumption on $\gcd(J,M_1)$). Then*

$$
\#\mathcal F(\lambda,J)\le 2^{\omega(M_1)}q^{\lceil D/2\rceil},\qquad
\mathcal F(\lambda,J):=\big\{f\in V_D:\ \exists\,Y\in\mathcal M\text{ with }M_1^2 f+C_0=\lambda JY^2\big\}.
$$

*Proof.* We proceed in four steps.

1. *Uniqueness of $Y$.* For each $f\in\mathcal F(\lambda,J)$, $Y^2=(\lambda J)^{-1}(M_1^2 f+C_0)$ uniquely determines the monic polynomial $Y\in\mathcal M$. Assume $\mathcal F(\lambda,J)\ne\emptyset$ and fix one solution $(f_0,Y_0)$.

2. *CRT splitting across prime powers dividing $M_1$.* Factor $M_1=\prod_{u=1}^\omega P_u^{b_u}$ into distinct monic irreducibles with $b_u\ge1$ ($\omega=\omega(M_1)$). For any solution $(f,Y)$, subtracting the reference equation gives
   $$
   M_1^2(f-f_0)=\lambda J(Y-Y_0)(Y+Y_0).
   $$
   For each $1\le u\le\omega$, because $J$ is squarefree we have $v_{P_u}(J)\in\{0,1\}$, so
   $$
   v_{P_u}(Y-Y_0)+v_{P_u}(Y+Y_0)=v_{P_u}\!\big((Y-Y_0)(Y+Y_0)\big)\ge 2b_u-v_{P_u}(J)\ge 2b_u-1.
   $$
   Hence at least one of $v_{P_u}(Y-Y_0)$ or $v_{P_u}(Y+Y_0)$ is $\ge b_u$ (otherwise their sum would be $\le 2b_u-2$). Thus there exists a sign tuple $\varepsilon=(\varepsilon_1,\dots,\varepsilon_\omega)\in\{\pm1\}^\omega$ such that $Y\equiv\varepsilon_u Y_0\pmod{P_u^{b_u}}$ for every $u$. By the Chinese Remainder Theorem, every $Y$ belongs to at least one of the $2^{\omega(M_1)}$ residue classes $Y\equiv R_\varepsilon\pmod{M_1}$ defined by $R_\varepsilon\equiv\varepsilon_u Y_0\pmod{P_u^{b_u}}$ (when $M_1=1$, $\omega(M_1)=0$ and there is $1$ trivial class).

3. *Degree bound within each CRT class.* Let $(f_1,Y_1)$ and $(f_2,Y_2)$ be two distinct solutions in the same class $R_\varepsilon\bmod M_1$. Then $\lambda J(Y_2-Y_1)(Y_2+Y_1)=M_1^2(f_2-f_1)$ with $f_2-f_1\in V_D\setminus\{0\}$, so
   $$
   \deg J+\deg(Y_2-Y_1)+\deg(Y_2+Y_1)=2m_1+\deg(f_2-f_1)\le 2m_1+D-1.
   $$
   Because $Y_1,Y_2$ are monic and $\operatorname{char}(\mathbb F_q)\ne2$: if $\deg Y_1=\deg Y_2=d_Y$, then $Y_2+Y_1$ has leading term $2T^{d_Y}\ne0$ while the leading terms of $Y_2-Y_1$ cancel, so $\deg(Y_2-Y_1)<d_Y=\deg(Y_2+Y_1)$; if $\deg Y_1\ne\deg Y_2$, then $\deg(Y_2-Y_1)=\max(\deg Y_1,\deg Y_2)=\deg(Y_2+Y_1)$. In both cases $\deg(Y_2-Y_1)\le\deg(Y_2+Y_1)$, and since $\deg J\ge0$,
   $$
   2\deg(Y_2-Y_1)\le 2m_1+D-1\implies\deg(Y_2-Y_1)\le m_1+\left\lfloor\frac{D-1}{2}\right\rfloor.
   $$

4. *Counting each class.* Fix a reference solution $Y_{\varepsilon,0}$ in a nonempty CRT class $\varepsilon$. Every solution $Y$ in that class satisfies $Y-Y_{\varepsilon,0}=WM_1$ for a unique $W\in\mathbb F_q[T]$ with either $W=0$ or $\deg W\le\lfloor\frac{D-1}{2}\rfloor$, i.e., $W\in V_{\lfloor(D-1)/2\rfloor+1}=V_{\lceil D/2\rceil}$. There are at most $|V_{\lceil D/2\rceil}|=q^{\lceil D/2\rceil}$ solutions per class, and summing over all $2^{\omega(M_1)}$ sign tuples gives $\#\mathcal F(\lambda,J)\le 2^{\omega(M_1)}q^{\lceil D/2\rceil}$. $\square$

### Proof of Proposition A

If $1\le D<p$, the sum has size at most $q^D<q^p=O_q(1)$, which is absorbed into the implied constant. Assume $D\ge p$, so $\lfloor\frac{D-1}{p}\rfloor\ge1$ and $\tau=\lceil D/p\rceil=\lfloor\frac{D-1}{p}\rfloor+1\ge2$.

Using $\mathcal M_D=\mathcal R+V_\tau^p$ and Lemma R(1), discard every $r\in\mathcal R$ with $D_{r,i}=0$ for some $i$, leaving $\mathcal R^*:=\{r\in\mathcal R:D_{r,i}\ne0\text{ for all }1\le i\le n\}$. For $r\in\mathcal R^*$ and each $1\le i\le n$, since $\deg(r')\le D-1$,

$$
\deg E_{r,i}\le\deg D_{r,i}\le\max(D+2m_i,\ \ell_i+m_i)\le\max\!\left(1+\frac2\epsilon,\ \frac1\delta+\frac1\epsilon\right)D=\frac{C}{n}D.
$$

Define the auxiliary polynomial $Q$ and common factor $U_r\in\mathcal M_{\ell_r}$ ($\ell_r:=\deg U_r$):
- When $n=1$: set $Q:=1$ ($\deg Q=0$) and $U_r:=1$ ($\ell_r=0$).
- When $n=2$: set
  $$
  Q:=M_2^2(a_1'M_1-a_1M_1')-M_1^2(a_2'M_2-a_2M_2')=M_1^2 M_2^2\!\left(\left(\frac{a_1}{M_1}\right)'-\left(\frac{a_2}{M_2}\right)'\right)\ne0,
  $$
  and $U_r:=\gcd(E_{r,1},E_{r,2})$. Then $\deg Q\le\left(\frac3\epsilon+\frac1\delta\right)D$ and $M_2^2 D_{r,1}-M_1^2 D_{r,2}=Q$. Since $U_r$ is monic squarefree and divides both $D_{r,1}$ and $D_{r,2}$, we have $U_r\mid\operatorname{rad}(Q)$ (at most $2^{\omega(Q)}$ possibilities).

For both $n=1$ and $n=2$, whenever $r\in\mathcal R^*$ has $U_r=U$, we have $\gcd(U,M_1)=1$ (as $\gcd(E_{r,1},M_1)=1$) and $U\mid D_{r,1}=M_1^2 r'+a_1'M_1-a_1 M_1'$, forcing $r'\equiv -M_1^{-2}(a_1'M_1-a_1 M_1')\pmod U$. By Lemma D, for every monic $U\mid\operatorname{rad}(Q)$ of degree $\ell$ with $\gcd(U,M_1)=1$,

$$
\#\{r\in\mathcal R^*:\ U_r=U\}\le q^{-\min(\ell,\,\lfloor(D-1)/p\rfloor)}|\mathcal R|.
$$

Partition $\mathcal R^*$ into three regimes and bound their contributions $\Sigma_1,\Sigma_2,\Sigma_3$.

**Regime 1 ($\ell_r\ge\lfloor\frac{D-1}{p}\rfloor$).** Bounding each $s$-sum trivially by $q^\tau$ and summing over all $U\mid\operatorname{rad}(Q)$ with $\deg U\ge\lfloor\frac{D-1}{p}\rfloor$ gives

$$
\Sigma_1\le 2^{\omega(Q)}q^{-\lfloor(D-1)/p\rfloor}|\mathcal R|q^\tau
=2^{\omega(Q)}q^{D-\lfloor(D-1)/p\rfloor}
\le q\cdot 2^{\omega(Q)}q^{(1-1/p)D}.
$$

Since $\beta<1/2$, we have $1-\frac1p<1-\frac{1}{2p}<1-\frac\beta p$. Applying Lemma W to $2^{\omega(Q)}$ with $\zeta=\frac{1}{2p}$ yields $\Sigma_1\ll_{\epsilon,\delta,q}q^{(1-\beta/p)D}$.

**Character reduction for $\ell_r<\lfloor\frac{D-1}{p}\rfloor$.** Here $t_0:=\tau-\ell_r=\lfloor\frac{D-1}{p}\rfloor+1-\ell_r\ge2$. For each $1\le i\le n$, factor the squarefree modulus $E_{r,i}$ into coprime squarefree factors $\widetilde E_{r,i}:=\gcd(E_{r,i},U_r)$ and $\widehat E_{r,i}:=E_{r,i}/\widetilde E_{r,i}$, and factor $\chi_{r,i}=\widetilde\chi_{r,i}\widehat\chi_{r,i}$ accordingly by the Chinese Remainder Theorem (extending each factor by $0$ when not coprime to its modulus). When $n=2$, any prime dividing $\gcd(\widehat E_{r,1},\widehat E_{r,2})$ would divide $\gcd(E_{r,1},E_{r,2})=U_r$ and hence $\widetilde E_{r,1}$, impossible; thus $\gcd(\widehat E_{r,1},\widehat E_{r,2})=1$. Therefore

$$
E_r:=\prod_{i=1}^n\widehat E_{r,i}\in\mathcal M_{m_r}
$$

is monic and squarefree of degree $m_r:=\deg E_r\le\sum_{i=1}^n\deg E_{r,i}\le CD$, and $\gcd(U_r,E_r)=1$. Write each $s\in V_\tau$ uniquely via Euclidean division by $U_r$ as $s=u+hU_r$ ($u\in V_{\ell_r}$, $h\in V_{t_0}$). Since $\widetilde E_{r,i}\mid U_r$, $\widetilde\chi_{r,i}(f_{r,i}+u+hU_r)=\widetilde\chi_{r,i}(f_{r,i}+u)\in\{-1,0,1\}$ is independent of $h$. Choose $W_r\in\mathbb F_q[T]$ with $W_r U_r\equiv1\pmod{E_r}$ and, by CRT across the coprime moduli $\widehat E_{r,i}$, choose $f_{r,u}^*\in V_{m_r}$ satisfying $f_{r,u}^*\equiv W_r(f_{r,i}+u)\pmod{\widehat E_{r,i}}$ for every $1\le i\le n$. Then $f_{r,i}+u+hU_r\equiv U_r(f_{r,u}^*+h)\pmod{\widehat E_{r,i}}$, so letting $\chi_r(x):=\prod_{i=1}^n\widehat\chi_{r,i}(x\bmod\widehat E_{r,i})$ on $(\mathbb F_q[T]/(E_r))^\times$ (extended by $0$ when $\gcd(x,E_r)\ne1$), Lemma R gives

$$
\left|\sum_{s\in V_\tau}\prod_{i=1}^n\mu(F_i(s))\right|
\le\sum_{u\in V_{\ell_r}}\left|\sum_{\substack{h\in V_{t_0}\\\gcd(f_{r,u}^*+h,E_r)=1}}\chi_r(f_{r,u}^*+h)\right|.
$$

**Regime 2 ($\ell_r<\lfloor\frac{D-1}{p}\rfloor$ and $\chi_r$ nonprincipal).** Since $q>(peC)^{\frac{2}{1-2\beta}}$ is strict, we have $peC\sqrt q<q^{1-\beta}$; fix $\beta'\in(\beta,1/2)$ depending only on $(\epsilon,\delta,\beta,n,q)$ such that $peC\sqrt q\le q^{1-\beta'}$.

Because $\chi_r$ is nontrivial on $(\mathbb F_q[T]/(E_r))^\times$, we have $m_r\ge1$. For each $u\in V_{\ell_r}$:
- If $t_0\ge m_r$, Euclidean division $h=Q_h E_r+R_h$ ($Q_h\in V_{t_0-m_r}$, $R_h\in V_{m_r}$) partitions $V_{t_0}$ into $q^{t_0-m_r}$ complete residue systems modulo $E_r$, so the inner $h$-sum is $0$ by character orthogonality.
- If $2\le t_0<m_r$, **SS (Theorem 2.1)** applies directly and bounds the inner $h$-sum by $(\sqrt q+1)\binom{m_r-1}{t_0}q^{t_0/2}$.

For $2\le t_0\le\tau$, the Taylor term $e^{t_0}>\frac{t_0^{t_0}}{t_0!}$ gives $\frac{1}{t_0!}<\left(\frac{e}{t_0}\right)^{t_0}$, so

$$
\binom{m_r-1}{t_0}q^{t_0/2}\le\frac{(CD)^{t_0}}{t_0!}q^{t_0/2}\le\left(\frac{eCD\sqrt q}{t_0}\right)^{t_0}.
$$

Since $C>1$, $\sqrt q>1$, and $\tau=\lceil D/p\rceil\le D$, the derivative $\frac{d}{dx}\big[x\ln(eCD\sqrt q/x)\big]=\ln(CD\sqrt q/x)$ is strictly positive for all $x\in[1,\tau]$. Hence the upper bound increases with $t_0$ up to $\tau$, and using $D/\tau\le p$ gives

$$
\binom{m_r-1}{t_0}q^{t_0/2}\le\left(\frac{eCD\sqrt q}{\tau}\right)^\tau\le(peC\sqrt q)^\tau\le q^{(1-\beta')\tau}.
$$

Summing over $u\in V_{\ell_r}$ ($q^{\ell_r}$ terms) and then over all $U\mid\operatorname{rad}(Q)$ with $\ell=\deg U<\lfloor\frac{D-1}{p}\rfloor$ cancels $q^{\ell}$ against $q^{-\ell}$ in Lemma D:

$$
\Sigma_2\le(\sqrt q+1)\,2^{\omega(Q)}|\mathcal R|\,q^{(1-\beta')\tau}
=(\sqrt q+1)\,2^{\omega(Q)}q^{D-\beta'\tau}
\le(\sqrt q+1)\,2^{\omega(Q)}q^{(1-\beta'/p)D}.
$$

Applying Lemma W to $2^{\omega(Q)}$ with $\zeta=\frac{\beta'-\beta}{p}>0$ gives $\Sigma_2\ll_{\epsilon,\delta,\beta,n,q}q^{(1-\beta/p)D}$.

**Regime 3 ($\ell_r<\lfloor\frac{D-1}{p}\rfloor$ and $\chi_r$ principal).** By CRT, $\chi_r$ is trivial on $(\mathbb F_q[T]/(E_r))^\times$ only if $\widehat\chi_{r,1}$ is trivial on $(\mathbb F_q[T]/(\widehat E_{r,1}))^\times$. Because $q$ is odd, every quadratic character $\psi_P$ on $(\mathbb F_q[T]/(P))^\times$ is nontrivial; hence no prime dividing $E_{1,r,1}$ can divide $\widehat E_{r,1}$, forcing $E_{1,r,1}\mid\widetilde E_{r,1}\mid U_r\mid\operatorname{rad}(Q)$. Consequently, every monic irreducible dividing $D_{r,1}\ne0$ to an odd power divides $\operatorname{rad}(M_1 Q)$. Factoring $D_{r,1}$ uniquely as

$$
D_{r,1}=M_1^2 r'+(a_1'M_1-a_1 M_1')=\lambda JY^2
$$

with $\lambda\in\mathbb F_q^\times$ ($q-1$ choices), monic squarefree $J\mid\operatorname{rad}(M_1 Q)$ ($2^{\omega(M_1 Q)}$ choices), and $Y\in\mathcal M$, the injectivity of $r\mapsto r'\in V_D$ together with **Lemma P** (with $C_0=a_1'M_1-a_1 M_1'$) shows that there are at most $(q-1)\,2^{\omega(M_1 Q)}\cdot 2^{\omega(M_1)}q^{\lceil D/2\rceil}\le(q-1)\,4^{\omega(M_1 Q)}q^{\lceil D/2\rceil}$ fibers $r$ in Regime 3. Bounding each $s$-sum trivially by $q^\tau$ yields

$$
\Sigma_3\le(q-1)\,4^{\omega(M_1 Q)}q^{\lceil D/2\rceil+\tau}
\le q^3\,4^{\omega(M_1 Q)}q^{(1/2+1/p)D}.
$$

For every odd prime $p\ge3$ and every $0<\beta<1/2$,

$$
\left(1-\frac{\beta}{p}\right)-\left(\frac12+\frac1p\right)=\frac{p-2-2\beta}{2p}\ge\frac{1-2\beta}{2p}>0.
$$

Since $\deg(M_1 Q)\le\left(\frac4\epsilon+\frac1\delta\right)D$, applying Lemma W to $4^{\omega(M_1 Q)}$ with $\zeta=\frac{1-2\beta}{4p}>0$ gives $\Sigma_3\ll_{\epsilon,\delta,\beta,n,q}q^{(1-\beta/p)D}$.

Combining $\Sigma_1+\Sigma_2+\Sigma_3$ completes the proof of Proposition A. $\square$

---

## 4. Large moduli ($K+1\le k\le d$) and the prime-$\pi$ split

### Field-size check for Proposition A (pure integer bounds)

We verify $(3eC)^{\frac{2}{1-2\beta}}<q$ at $p=3$, $q=6561=81^2$, $\beta=\frac{1}{1000}$, and $C\le9$. From §2, $27e<27\cdot\frac{68}{25}=\frac{1836}{25}<74$. Moreover,

$$
\left(\frac{81}{74}\right)^{998}=\left(1+\frac{7}{74}\right)^{998}>\binom{998}{3}\left(\frac{7}{74}\right)^3>\frac{900^3}{6}\cdot\frac{1}{11^3}=\frac{121{,}500{,}000}{1331}>90{,}000>5476=74^2,
$$

so $74^{1000}<81^{998}=6561^{499}$, and hence $(27e)^{1000/499}<74^{1000/499}<6561$. Thus Proposition A applies with saving $\gamma_0=\frac{\beta}{p}=\frac{1}{3000}$ whenever $C\le9$.

### Divisor split and monic parametrization

Fix $K+1\le k\le d$ (so $k\ge1401$ and $0\le r=d-k<\frac37 k$), $N\in\mathcal M_r$, and set $F=1+NM\in\mathcal M_d$ for $M\in\mathcal M_k$. Put

$$
S(k,N):=\sum_{M\in\mathcal M_k}\mu(M)\Lambda(1+NM),\qquad z:=\left\lfloor\frac{4k}{5}\right\rfloor=k-\left\lceil\frac{k}{5}\right\rceil.
$$

Applying Lemma 1.1 to $\Lambda(F)=-\sum_{A\mid F}(\deg A)\mu(A)$ and splitting the divisors $A\mid F$ at $\deg A\le z$ (writing $B=A$, $b=\deg B$) versus $\deg A\ge z+1$ (writing $C=F/A$, $c=\deg C=d-\deg A$) gives

$$
\Lambda(F)=-\sum_{b=1}^{z}b\sum_{\substack{B\in\mathcal M_b\\B\mid F}}\mu(B)
-\sum_{c=0}^{d-z-1}(d-c)\sum_{\substack{C\in\mathcal M_c\\C\mid F}}\mu(F/C).
$$

Checking the free degrees $D=k-u$ for $U=B$ ($u=b$) and $U=C$ ($u=c$):

$$
\begin{aligned}
b&\le k-\lceil k/5\rceil, & k-b&\ge\lceil k/5\rceil>280,\\
c&\le d-z-1=r+\lceil k/5\rceil-1<\frac{3k}{7}+\frac{k}{5}=\frac{22k}{35}, & k-c&>\frac{13k}{35}>\frac{13}{50}d\ge520.
\end{aligned}
$$

(Note that $\lceil k/5\rceil-1<k/5$ holds for every integer $k\ge1$, including when $5\mid k$.) In both ranges $u+1<k$.

If $U\in\mathcal M_u$ divides $F=1+NM$, then $\gcd(U,N)=1$. Conversely, for each $U\in\mathcal M_u$ with $\gcd(U,N)=1$, let $R_U\in V_u$ be the unique reduced remainder satisfying $NR_U\equiv-1\pmod U$ when $u\ge1$, and set $R_1:=0$. Put

$$
L_U:=TU+R_U\in\mathcal M_{u+1},\qquad M=L_U+hU,\qquad h\in\mathcal M_{k-u}.
$$

Then $\gcd(L_U,U)=1$, $U\mid 1+NL_U$, and since $u+1<k$, $h\mapsto M=L_U+hU$ is a bijection from $\mathcal M_{k-u}$ onto $\{M\in\mathcal M_k:U\mid 1+NM\}$ with inverse $h=(M-L_U)/U$. For $U=C$, set $H_C:=(1+NL_C)/C$; because $NL_C\in\mathcal M_{r+c+1}$ has positive degree, $H_C\in\mathcal M_{r+1}$, $CH_C-NL_C=1$ (so $\gcd(H_C,N)=1$), and $F/C=H_C+hN$. Therefore $S(k,N)=S_B+S_C$, where

$$
\begin{aligned}
S_B&=-\sum_{b=1}^{z}b\sum_{\substack{B\in\mathcal M_b\\\gcd(B,N)=1}}\mu(B)\sum_{h\in\mathcal M_{k-b}}\mu(L_B+hB),\\
S_C&=-\sum_{c=0}^{d-z-1}(d-c)\sum_{\substack{C\in\mathcal M_c\\\gcd(C,N)=1}}\sum_{h\in\mathcal M_{k-c}}\mu(L_C+hC)\mu(H_C+hN).
\end{aligned}
$$

### Direct branch ($1\le b\le z$)

For each $1\le b\le z$ and $B\in\mathcal M_b$ with $\gcd(B,N)=1$, put $D:=k-b\ge281$. We have $(a_1,M_1)=(L_B,B)\in\mathcal M_{b+1}\times\mathcal M_b$, $\gcd(L_B,B)=1$, $\ell_1=b+1\ne D+b$ (since $D\ge2$), $b\le4D$, and $b+1<5D$. Applying Proposition A with $(n,\epsilon,\delta,\beta)=(1,1/4,1/5,1/1000)$ gives $C_B=\max(1+8,4+5)=9$, so the field check above applies and yields uniformly

$$
\left|\sum_{h\in\mathcal M_{k-b}}\mu(L_B+hB)\right|\ll_q q^{(1-1/3000)(k-b)}.
$$

### Complementary branch ($0\le c\le d-z-1$) via the prime-$\pi$ split

Fix $0\le c\le d-z-1$ and $C\in\mathcal M_c$ with $\gcd(C,N)=1$. Set

$$
D:=k-c\ge520,\qquad m:=\left\lfloor\frac{D}{500}\right\rfloor\ge1,\qquad D':=D-m.
$$

Then $D'\ge\frac{499}{500}D>518\ge499$, and $D<500(m+1)\le1000m$.

**Existence of an auxiliary prime $\pi\in\mathcal P_m$ with $\pi\nmid CN$.** Let $\mathcal P_e$ be the set of monic irreducibles of degree $e$ in $\mathbb F_q[T]$. Taking $u\frac{d}{du}\log$ of the Euler product $\prod_P(1-u^{\deg P})^{-1}=\sum_{n\ge0}q^n u^n=(1-qu)^{-1}$ and equating coefficients of $u^m$ gives $q^m=\sum_{e\mid m}e\,\#\mathcal P_e$. In particular $e\,\#\mathcal P_e\le q^e$ for all $e\ge1$. At $q=6561$:
- for $m=1$, $\#\mathcal P_1=q=6561>3000$;
- for $m\ge2$,
  $$
  m\,\#\mathcal P_m\ge q^m-\sum_{e=1}^{\lfloor m/2\rfloor}q^e
  >q^m-2q^{\lfloor m/2\rfloor}
  \ge\left(1-\frac{2}{\sqrt q}\right)q^m>\frac12 q^m,
  $$
  and since $6561^{m-1}\ge6561(m-1)\ge m$, we have $\#\mathcal P_m>\frac{6561}{2}\cdot\frac{6561^{m-1}}{m}\ge\frac{6561}{2}>3000$.

Meanwhile, since $c<\frac{22}{13}D$ and $r<\frac37 k<\frac{15}{13}D$, we have $\deg(CN)=c+r<\frac{37}{13}D<3D<3000m$, so $CN$ has fewer than $3000$ distinct monic irreducible factors of degree $m$. Fix a monic irreducible $\pi\in\mathcal P_m$ such that $\pi\nmid CN$.

**Monic residue split modulo $\pi$.** Because $D'\ge499\ge2$, $g\mapsto T+g$ permutes $\mathcal M_{D'}$, so Euclidean division by $\pi$ shows that

$$
V_m\times\mathcal M_{D'}\longrightarrow\mathcal M_D,\qquad (u,g)\longmapsto h=u+\pi(T+g)
$$

is a bijection. Substituting $h=u+\pi(T+g)$ yields

$$
L_C+hC=A_{1,u}+gM_1',\qquad H_C+hN=A_{2,u}+gM_2',
$$

where

$$
M_1':=C\pi\in\mathcal M_{c+m},\quad M_2':=N\pi\in\mathcal M_{r+m},\quad
A_{1,u}:=L_C+(u+\pi T)C,\quad A_{2,u}:=H_C+(u+\pi T)N.
$$

For **every** $u\in V_m$, since $m\ge1$ and $\deg u\le m-1$, we have $\deg(L_C+uC)\le c+m<\deg(\pi TC)=c+m+1$ and $\deg(H_C+uN)\le r+m<\deg(\pi TN)=r+m+1$. Therefore $A_{1,u}\in\mathcal M_{c+m+1}$ and $A_{2,u}\in\mathcal M_{r+m+1}$ are monic of degrees $\ell_1':=m_1'+1$ and $\ell_2':=m_2'+1$, with $\ell_i'\ne D'+m_i'$ because $D'\ge2$.

**Separating the bad residue classes.** Since $A_{1,u}\equiv L_C\pmod C$ and $A_{2,u}\equiv H_C\pmod N$, we always have $\gcd(A_{1,u},C)=\gcd(L_C,C)=1$ and $\gcd(A_{2,u},N)=\gcd(H_C,N)=1$. Thus coprimality $\gcd(A_{i,u},M_i')=1$ fails only if $\pi\mid A_{1,u}\equiv L_C+uC\pmod\pi$ or $\pi\mid A_{2,u}\equiv H_C+uN\pmod\pi$. Because $\pi\nmid CN$, both $C$ and $N$ are invertible in $\mathbb F_q[T]/(\pi)$, so each divisibility picks out a single residue class in $V_m$. Denote the set of excluded classes by $\mathcal B\subset V_m$ ($|\mathcal B|\le2$). Their total contribution is trivially bounded by

$$
\left|\sum_{u\in\mathcal B}\sum_{g\in\mathcal M_{D'}}\mu(A_{1,u}+gM_1')\mu(A_{2,u}+gM_2')\right|\le 2q^{D'}.
$$

**Applying Proposition A on $V_m\setminus\mathcal B$.** Fix $u\in V_m\setminus\mathcal B$. Then $\gcd(A_{1,u},M_1')=\gcd(A_{2,u},M_2')=1$, and

$$
\frac{A_{2,u}}{M_2'}-\frac{A_{1,u}}{M_1'}
=\frac{H_C+(u+\pi T)N}{N\pi}-\frac{L_C+(u+\pi T)C}{C\pi}
=\frac{CH_C-NL_C}{CN\pi}=\frac{1}{CN\pi}.
$$

Differentiating gives

$$
\left(\frac{A_{2,u}}{M_2'}\right)'-\left(\frac{A_{1,u}}{M_1'}\right)'=-\frac{(CN)'\pi+CN\pi'}{(CN\pi)^2}.
$$

Because $\pi\in\mathcal P_m$ ($m\ge1$) is irreducible over the perfect field $\mathbb F_q$, $\pi\notin\mathbb F_q[T^p]$, so $\pi'\ne0$ with $0\le\deg\pi'<m$, whence $\pi\nmid\pi'$. Together with $\pi\nmid CN$, this gives $(CN)'\pi+CN\pi'\equiv CN\pi'\not\equiv0\pmod\pi$; hence $(A_{2,u}/M_2')'\ne(A_{1,u}/M_1')'$, even if $CN$ is a cube.

For the degree ratios, $\max(c,r)<\frac{22}{13}D$, $m\le\frac{D}{500}$, and $D\le\frac{500}{499}D'$ yield ($i=1,2$)

$$
m_i'\le\max(c,r)+m<\left(\frac{22}{13}+\frac{1}{500}\right)D=\frac{11013}{6500}D\le\frac{11013}{6487}D',
$$

and using $D'\ge499$ (so $1\le\frac{1}{499}D'=\frac{13}{6487}D'$),

$$
\ell_i'=m_i'+1<\frac{11013+13}{6487}D'=\frac{11026}{6487}D'.
$$

Set $(n,\epsilon',\delta',\beta)=\left(2,\frac{6487}{11013},\frac{6487}{11026},\frac{1}{1000}\right)$. Then

$$
C_C'=2\max\!\left(1+\frac{22026}{6487},\ \frac{11013+11026}{6487}\right)=2\cdot\frac{28513}{6487}=\frac{57026}{6487}<9,
$$

because $9\cdot6487=58383>57026$. By the integer field check above, Proposition A applies uniformly to every $u\in V_m\setminus\mathcal B$ and gives $O_q(q^{(1-1/3000)D'})$. Summing over $u\in V_m\setminus\mathcal B$ (at most $q^m$ terms) and adding the bad-class bound $2q^{D'}$ yields

$$
\left|\sum_{h\in\mathcal M_D}\mu(L_C+hC)\mu(H_C+hN)\right|
\ll_q q^m q^{(1-1/3000)D'}+2q^{D'}
=q^D\!\left(q^{-D'/3000}+2q^{-m}\right).
$$

Since $D'/3000\ge\frac{499}{1{,}500{,}000}D$ and $m>\frac{D}{500}-1=\frac{3000}{1{,}500{,}000}D-1$, we have $q^{-m}<q\cdot q^{-\frac{499}{1500000}D}$, and therefore uniformly

$$
\left|\sum_{h\in\mathcal M_{k-c}}\mu(L_C+hC)\mu(H_C+hN)\right|\ll_q q^{\left(1-\frac{499}{1500000}\right)(k-c)}.
$$

---

## 5. Summation across both ranges and removing prime powers

For fixed $K+1\le k\le d$ and $N\in\mathcal M_{d-k}$, summing the §4 estimates over at most $q^b$ divisors $B\in\mathcal M_b$ ($1\le b\le z$, $k-b\ge\lceil k/5\rceil$) and at most $q^c$ divisors $C\in\mathcal M_c$ ($0\le c\le d-z-1$, $k-c>13k/35$) by geometric series gives

$$
\begin{aligned}
|S_B|&\ll_q\sum_{b=1}^z b\,q^b q^{(1-1/3000)(k-b)}
\le d\,q^k\sum_{D\ge\lceil k/5\rceil}q^{-D/3000}
\ll_q d\,q^{k-k/15000},\\
|S_C|&\ll_q\sum_{c=0}^{d-z-1}(d-c)q^c q^{\left(1-\frac{499}{1500000}\right)(k-c)}
\le d\,q^k\sum_{D>13k/35}q^{-\frac{499}{1500000}D}
\ll_q d\,q^{k-\frac{6487}{52500000}k},
\end{aligned}
$$

since $\frac{13}{35}\cdot\frac{499}{1{,}500{,}000}=\frac{6487}{52{,}500{,}000}$. Summing $k|S_B|$ and $k|S_C|$ over all $q^{d-k}$ choices of $N\in\mathcal M_{d-k}$ and over $K+1\le k\le d$ (where $k>7d/10$) via a second geometric series gives

$$
\begin{aligned}
|E_B|&\ll_q d^2 q^d\sum_{k=K+1}^d q^{-k/15000}\ll_q d^2 q^{\left(1-\frac{7}{150000}\right)d},\\
|E_C|&\ll_q d^2 q^d\sum_{k=K+1}^d q^{-\frac{6487}{52500000}k}\ll_q d^2 q^{\left(1-\frac{6487}{75000000}\right)d},
\end{aligned}
$$

because $\frac{7}{10}\cdot\frac{1}{15{,}000}=\frac{7}{150{,}000}$ and $\frac{7}{10}\cdot\frac{6487}{52{,}500{,}000}=\frac{6487}{75{,}000{,}000}$.

Comparing all four savings in units of $d$ from §2 and §5:

$$
\frac{7}{150{,}000}=\frac{3500}{75{,}000{,}000}<\frac{6487}{75{,}000{,}000}<\frac{1}{810}<\frac{3\Delta}{10}<\frac{7}{20}.
$$

Thus the direct large-modulus branch $E_B$ controls the total error in $\mathcal T_d$:

$$
|\mathcal T_d-q^d\mathfrak S_q(1)|\le|E_{\mathrm{small}}|+|E_{\mathrm{tail}}|+|E_B|+|E_C|\ll_q d^2 q^{(149993/150000)d}.
$$

**Removing proper prime powers.** For $d\ge1$, $f\mapsto f+1$ permutes $\mathcal M_d$. Every pair $(f,f+1)$ of monic irreducibles of degree $d$ contributes $\Lambda(f)\Lambda(f+1)=d^2$ to $\mathcal T_d$. Every remaining nonzero term in $\mathcal T_d$ has either $f\in\mathcal H_d$ or $f+1\in\mathcal H_d$, where

$$
\mathcal H_d:=\{P^a:\ P\text{ monic irreducible},\ a\ge2,\ a\deg P=d\}.
$$

For each degree $j=\deg P\in\{1,\dots,\lfloor d/2\rfloor\}$ dividing $d$, the exponent $a=d/j$ is unique and there are at most $q^j$ choices for $P$; hence $|\mathcal H_d|\le\sum_{j=1}^{\lfloor d/2\rfloor}q^j<2q^{d/2}$. Since $0\le\Lambda(f)\Lambda(f+1)\le d^2$ for every $f\in\mathcal M_d$,

$$
0\le\mathcal T_d-d^2\pi_2(d;1)\le 2d^2|\mathcal H_d|<4d^2 q^{d/2}.
$$

Dividing by $d^2$ cancels the $d^2$ factor in the error estimate for $\mathcal T_d$:

$$
\pi_2(d;1)=\mathfrak S_q(1)\frac{q^d}{d^2}+O_q\!\left(q^{(149993/150000)d}+q^{d/2}\right)
=\mathfrak S_q(1)\frac{q^d}{d^2}+O_q\!\left(q^{(149993/150000)d}\right).
$$

As shown in §2, $\mathfrak S_q(1)=\prod_P(1-(q^{\deg P}-1)^{-2})>0$ converges absolutely, so the main term dominates.
