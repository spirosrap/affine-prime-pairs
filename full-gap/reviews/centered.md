> **Informal audit or independent derivation · no formal certification.** [Scope and assumptions](../README.md) · [Original hashes and edits](../SOURCES.tsv) · [Reproduction](../CHECKS.md). Line numbers and digest references refer to the original records.

# Signed progressions before Cauchy and a common-factor cutoff after centering

**Independent extension, 16 December 2026.** We can remove the centered congruence terms of degree $t\le(16501/20000)s$ in the **scalar against the actual longer-side weight** in either varying-cutoff regime. This is stronger in range than stopping at $n/2-100\log_q n$ on the transfer remainder. It does not improve the unpaired norm by that argument. For the remaining centered terms I give a new logarithmic gcd bound on their own norm. No proof of the coprime off-diagonal estimate is obtained.

### Inputs and notation

Use the [signed snapshot budget](signed.md) and the centered identity (9) of the captured dispersion draft, SHA-256 `1e6486e5c072e842fe50c6a31afd3ad9c1407357f99f291c324a45326c1fcae0`. Its identity and the estimates needed here are derived below. The sole non-elementary estimate for this extension is the Möbius specialization of [Sawin, Theorem 1.7](https://arxiv.org/pdf/2102.09730v2#page=5), evaluated in the [base audit](smooth-and-inverse.md).

Let $q=729$, $R=\mathbb F_q[T]$, $\mathcal M_i$ the monics of degree $i$, $|X|=q^{\deg X}$, and $\mathbb E$ denote the uniform mean with full monic denominator. The symbol $\tau$ counts monic divisors. Use $.599n<r\le s<.884n$, $u=n-s$, $0\le g\le r$, $\varepsilon=\pm1$. Here $r,s$ are **integer lengths after grouping**, not fractions of $n$. The short-side weight $\alpha_Q$ is arbitrary, bounded by 1 in modulus and supported on squarefree $Q\in\mathcal M_r$. The longer-side weight on $\mathcal M_s$ must satisfy
\[
 \beta(P)=\mu(P)\chi(P_{<}),\qquad |\chi|\le1 ,
\]
where $P_{<}$ is its part on primes of degree $<z$. On squarefree inputs it is the product of those primes. This holds on either orientation after sorting $DC,EZ$ since the coefficient on any permitted small part is its Möbius sign, with the degree and allowed subsets selected by $\chi$. No restriction involving $Q$ may be inserted in $\beta$.

Use one of the two integer sequences $z=\lceil n^{4/5}\rceil$ (A) or $z=\max(2,\lceil\log_q\log n\rceil)$ (B) for sufficiently large $n$. Put $\rho=16501/20000$ and $\sigma=10^{-6}$. All statements below are as $n\to\infty$ uniformly in the indicated degree groups, $g$, signs and admissible weights. A fixed positive $z/n$ is outside the tail estimate used here.

## 1. Exact expansion and normalizations

Let $c_G(X)=\prod_{\pi\mid G}(|\pi|\mathbf1_{\pi\mid X}-1)$ for squarefree $G$. The entire primitive numerator sum at reduced degree $g$ with the monic phase is
\[
 L_g(P)=q^{-r}\sum_{Q\in\mathcal M_r}\alpha_Q
 \sum_{\substack{G\mid Q\\\deg G=g}}\left[
 \mathbb E_{B\in\mathcal M_u}\mathbf1_{(B,Q)=1}c_G(BP-\varepsilon)
 -\frac{\phi(Q)}{|Q|}\frac{\mu(G)}{\phi(G)}c_G(P)\right].
\]
It is the Fourier projection of the nonzero inverse packet. The scalar is $\mathbb E_{P\in\mathcal M_s}\beta(P)L_g(P)$. In particular there is no separate $(P,Q)=1$ inside this projection. The subtracted term is the first term with $B$ uniform on all residues modulo $Q$, since inversion permutes units and a primitive additive numerator sums over units mod $G$ to $\mu(G)$.

Write $G=HJ$, $Q=HJL$, $t=\deg H$. Expand $c_G$ by divisors $H$ and use that $H\mid BP-\varepsilon$ forces $(H,B)=1$. Expand the other unit condition by $E\mid JL$, $e=\deg E$. Here $E$ is a **new exclusion divisor**, not a complementary sieve degree group. For $(E,H)=1$ define
\[
 Z_{H,E}(P)=
 \mathbf1_{e\le u}\mathbb E_{F\in\mathcal M_{u-e}}\mathbf1_{H\mid EFP-\varepsilon}
 -q^{-t}\mathbf1_{(P,H)=1},
\]
where the first term is defined as zero if $e>u$. Set
\[
 w_{H,E}=q^{-(r-t)}
 \sum_{\substack{J\in\mathcal M_{g-t},\,L\in\mathcal M_{r-g}\\
 HJL\ {\rm squarefree},\,E\mid JL}}\alpha_{HJL}\mu(J)\mu(E).
\]
For inadmissible indices the coefficient is zero. Exact monic divisibility pays $1/|E|$ for $e\le u$ and the residue-ring average pays it for every $E$ by CRT. The factor $|H|$ from the Ramanujan sum cancels $q^{-t}$ in the outer modulus normalization. Thus
\[
 L_g(P)=\sum_{t=0}^g\sum_{H\in\mathcal M_t}\sum_E
 \frac{w_{H,E}}{|E|}\,Z_{H,E}(P),\quad
 |w_{H,E}|\le\frac{\tau(E)}{|E|},\quad
 \sum_{\deg E=e}\frac{\sup_H|w_{H,E}|}{|E|}\le(e+1)q^{-e}.
 \tag{1}
\]
The bound follows by allocating each prime of squarefree $E$ to $J$ or $L$. Each allocation costs $q^{-e}$ in the normalized count. This leaves **no** additional $q^{-t}$ on the hit term. The center has its displayed $q^{-t}$.

## 2. Large exclusion degrees

One can first take $e<60\log_q n$. For the discarded part and any fixed $E,t$, summing the absolute values of $Z$ over the squarefree $H$ costs at most $1+\mathbb E_F 2^{\omega(EFP-\varepsilon)}$ if $e\le u$, and at most 1 otherwise. For fixed $E,F$ the argument $X=EFP-\varepsilon$ is monic of degree $n$. Taking the smallest $\lfloor\omega(X)/2\rfloor$ primes gives
\[
 4^{\omega(X)}\le4\!\!\sum_{\substack{I\mid X,\ I\ {\rm squarefree}\\\deg I\le n/2}}16^{\omega(I)} .
\]
As $P$ varies, every displayed divisibility has probability at most $|I|^{-1}$ since $s>n/2$. The Euler product bounds the mean by $O_q((n+1)^{16})$. Hence the $L^2(P)$ norm of the absolute divisor sum is $O_q(n^8)$. By (1) and at most $n+1$ lengths the discarded norm is $O_q(n^{9-60}\log n)=O_q(n^{-50})$, including the cutoff equality. This step uses no information on $\beta$.

## 3. The signed progression estimate

Let $L_{\rm low}$ denote the part of (1) with $e<60\log_q n$ and $t\le\rho s$. For every fixed $A_0>0$,
\[
 \boxed{\left|\mathbb E_{P\in\mathcal M_s}\beta(P)L_{\rm low}(P)\right|
       \ll_{q,A_0} n^{-A_0}.} \tag{2}
\]
The following proof isolates the loss from any smooth divisor of $P$ whose degree is too large to fit the progression.

**Convolution.** Extend $\beta$ to monics of all degrees by the same function of the small part, with $\mu=0$ off squarefrees. Set $\psi=1*\beta$ for Dirichlet convolution. Then $\beta=\mu*\psi$, $|\psi(V)|\le\tau(V)$, and $\psi(V)=0$ if $V$ has a prime of degree $\ge z$. Indeed in the divisor sum defining $\psi$ the terms with and without that prime cancel in pairs, even for a repeated prime in $V$. No multiplicativity of $\chi$ is required.

**Large convolution divisors.** Put $W(P)=\sum_{V\mid P,\deg V>\sigma n}|\psi(V)|$ and $M_z(R)=\prod_{\deg p<z}(1-(R/q)^{\deg p})^{-1}$. For $1<R\le q^{1/4}$,
\[
 \mathbb E_P W(P)\le R^{-\sigma n}M_z(R)^2,\qquad
 \|W\|_2\le(\mathbb E W)^{1/4}(\mathbb E W^3)^{1/4}
 \le (R^{-\sigma n}M_z(R)^2)^{1/4}\binom{s+63}{63}^{1/4}.
\]
The first inequality uses exact divisibility and the Euler series for $\tau$ on the permitted support. The second uses $W(P)\le\tau(P)^2$ and $\tau^6\le d_{64}$ by the prime-exponent ratio inequality $(1+x)^6\le1+63x$ for $0\le x\le1$. In A use $R=e^{1/z}$ and $M_z(R)\ll_q z$. In B use $R=q^{1/4}$ and $M_z(R)=n^{o(1)}$. Both yield faster than any fixed power decay for $\|W\|_2$, since $\sigma n/z$ grows like $\sigma n^{1/5}$ in A. The $O_q(n^8)$ norm bound of §2, (1) and the $O(n)$ choices of $t$ give $\|L_{\rm low}\|_2=O_q(n^9)$ by absolute majorization. Thus the large-$V$ part is harmless by Cauchy. This weighted tail avoids multiplying a stretched exponential by an uncontrolled $q^{o(n)}$.

**Short convolution divisors.** Write $P=VP'$, $l=\deg V\le\sigma n$, $N=s-l$. Fix $H,E,F$. The hit term vanishes if $(EFV,H)>1$. Otherwise $P'$ is in the single unit class $\varepsilon(EFV)^{-1}\bmod H$. The center only needs $(V,H)=1$ and $(P',H)=1$. If $(F,H)>1$ one must still include the center when $(V,H)=1$. Uniformly $t\le\rho s<N$ for large $n$, as $(1-\rho)s-\sigma n>.104n$. There is no short-length exception here.

The unnormalized Möbius sum over units in $\mathcal M_N$ has size $q^{o_q(n)}$ by extracting from $(1-qX)\prod_{\pi\mid H}(1-X^{\deg\pi})^{-1}$. Dividing by $\phi(H)$ costs $q^{-t+o_q(n)}$. For the class discrepancy when $t\ge2$ the progression bound is
\[
 \ll_q(n+1)^2 \binom{N+t}{N-t}27^{N-t}.
\]
The modulus $H$ is squarefree on support. For $t=1$ nonprincipal sums vanish at positive length by the inverse character series, and $H=1$ is immediate. For a fixed $V$ there are at most $q^t$ choices of $H$. The original mean is $q^{-s}\sum_{P'}=q^{-l}\mathbb E_{P'}$. Thus the principal and center parts together cost $q^{-l}q^{-N+o_q(n)}$ after summing $H$. The discrepancy, **after the modulus count**, costs at most
\[
 q^{-l}O_q((n+1)^2)\binom{N+t}{N-t}27^{-(N-t)} .
\]
These bounds omit only the common $\sup_H|w_{H,E}|/|E|$, $|\psi(V)|$, and the probability average in $F$. No summation over $F$ costs $q^{u-e}$.

Take $y=(1-\rho)/(2\rho)$. Since $27y(1+y)>1$, the binomial test increases in $t$ and gives
\[
 \binom{N+t}{N-t}27^{-(N-t)}
 \le (1+y)^{N+t}(27y)^{-(N-t)}
 \le \left[(1+y)^{1+\rho}(27y)^{-(1-\rho)}\right]^s
       \left(\frac{27y}{1+y}\right)^l .
\]
This handles $t=\rho s$ as well. The bracket to the power $.6$ saves more than $8.186375\cdot10^{-6}$ in base $q$ by the exact interval calculation. Even at $s=.599n$ and charging $27^{\sigma n}$, the saving per $n$ is greater than
\[
 (599/600)\,8.186375\cdot10^{-6}-.5\cdot10^{-6}>7.67\cdot10^{-6}>1/200000.
\]
Summing the remaining short coefficients costs at most $\sum_{l\le\sigma n}q^{-l}\sum_{\deg V=l}\tau(V)=O(n^2)$. Summing (1) over exclusion lengths costs $O_q(1)$, with another $O(n)$ for $t$. Thus this short part is $O_q(q^{-n/200000})$. This proves (2), including the stretched-exponential tail separately.

## 4. New norm after the scalar deletion

Define $L_{\rm high}=\sum_H V_H$ by (1) with $t>\rho s$, $e<60\log_q n$, writing $V_H$ for the sum over $E$ at fixed $H$. The correctly justified conclusion is
\[
 \mathbb E_P\beta(P)L_g(P)=\mathbb E_P\beta(P)L_{\rm high}(P)+O_q(n^{-50}).
\]
There is no claim that $\|L_g-L_{\rm high}\|_2$ is small from (2). In the original transfer remainder $s>.608n$ since the whole lower triangle up to $.608$ fails the entropy test. Thus $\rho s>.5016304n$ and this removes a positive additional range **in the scalar**. If $g\le\rho s$ the high sum is empty.

For this new norm, let $c_*=\lceil36\log_q n\rceil$. I get the independent bound
\[
 \sum_{\deg(H,H')\ge c_*}\mathbb E_P|V_H(P)V_{H'}(P)|=O_q(n^{-18}), \tag{3}
\]
where $\deg(H,H')$ denotes degree of the monic gcd, and both moduli run through all retained lengths. These are the centered divisors $H$, not the earlier reduced denominators $G$.

For a fixed integer $c\ge c_*$, bound the contribution with exact gcd degree $c$ by $\sum_{D\in\mathcal M_c}\mathbb E_P(\sum_{D\mid H}|V_H(P)|)^2$. For fixed $t,E$ the corresponding sum over multiples of $D$ of $|Z_{H,E}|$ is at most
\[
 q^{-c}+\mathbb E_F\tau(X)\mathbf1_{D\mid X},\qquad X=EFP-\varepsilon .
\]
Conditional on $P$ the event has probability at most $q^{-\min(c,u-e)}$ because it fixes one class in $F$ if possible. Use Cauchy with that probability and sum over $D$. This gives a squared norm over counting measure on $D$ and probability on $P$ at most
\[
 2q^{-c}+2q^{-\min(c,u-e)}\mathbb E_{P,F}\tau(X)^3 .
\]
For fixed $E$ the law of $X$ has density at most $q^e\tau(X+\varepsilon)$ relative to the uniform mean on $\mathcal M_n$, by counting factorizations of $(X+\varepsilon)/E$. Hölder and translation therefore bound the last moment by $q^e\binom{n+15}{15}$ using $\tau^4\le d_{16}$. As $u-e\ge c_*$ eventually, the norm per $t,E$ is at most $O_q(n^{15/2}q^{-c_*/2}q^{e/2})$. Minkowski with (1) costs $O_q(1)$ over $E$ since $\sum_e(e+1)q^{-e/2}<\infty$, then $O(n)$ for $t$. Square and sum over at most $n+1$ values of $c$. The result is $O_q(n^{18}q^{-c_*})$, proving (3). Cross terms between different $t$ have been included.

## 5. The open estimate and its scope

One sufficient target in either dual retention is a uniform upper bound $O_q(n^{-16})$ on
\[
 \sum_{\deg(H,H')<c_*}\mathbb E_P V_H(P)\overline{V_{H'}(P)}.
\]
The sum is real. By (3) and Cauchy with $\|\beta\|_2\le1$ the bound would cost $O_q(n^{-8})$ per group before at most $O_f(n^7)$ exterior costs. In B there are only $O_{q,f}(n^4(\log n)^3)$ such costs, so an upper bound $o_q(n^{-8}(\log n)^{-6})$ suffices. The diagonal is covered by (3) for large $n$. The coprime off-diagonal remains open. No estimate in this note is a lower bound for the signed scalar, and the new mask cannot be intersected termwise with an old mask on $G$ or $W$.

## 6. Reproducibility

The centered identity and its two coefficient bounds are identical in the [finished seven-entry dispersion snapshot](../notes/dispersion.md) with manifest SHA-256 `88b9c12ade15a55b9f9c3618825ce48ce48ee9ff6972032e59d46b63f93bdced`. They were derived again in §1. The finite program only needs [check.py](../checks/early/centered-correlation/check.py) and the included [arithmetic.py](../checks/early/centered-correlation/arithmetic.py), SHA-256 `3fbe56c0ee1ef0e6a849decf51a2037cb9ccbf210835edbc57044fc82482ebab`, from the earlier arithmetic checks. The results include the exact rational slack, equality at $t=\rho s$, shifted binomial tests and 162 comparisons between direct sums and the convolution over unit progressions in $\mathbb F_3$. Omitting the center when $F$ is a nonunit made a difference in 30 cases. For $e>u$ there were 26 nonzero contributions from the center alone. An initial test fixture had no eligible $e>u$ case because $T^3+1$ is a cube in characteristic three. Including the irreducible $T^3+2T+1$ fixed coverage. These enlarged auxiliary scales test identities only.
