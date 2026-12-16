> **Research draft · UNVERIFIED.** [Scope and assumptions](../README.md) · [Original hashes and edits](../SOURCES.tsv) · [Reproduction](../CHECKS.md). Line numbers and digest references refer to the original records.

# Final regrouping check for the full gap-one sum

16 December 2026, stopped for reassessment. No proof of the $q=729$ asymptotic. The regrouping gives an exact cancellation on even squarefree factorizations and a new description of the unpaid scalar. **It supplies no estimate for the correlation of the surviving odd factorizations.** The independent reviews of the shorter comparisons cannot be transferred to this scalar.

## 1. What is being regrouped

Fix $q=729$. Let $X$ be uniform on $\mathcal M_n$, the monic degree-$n$ polynomials over $\mathbb F_q$. Let $N_n$ count all $X$ for which $X,X+1$ are irreducible. All gcds, primes and divisors are monic. Use
\[
 b_r(X)=\sum_{\substack{C\mid X\\\deg C=r}}\mu(C),\qquad
 S=\prod_{\pi}(1-(q^{\deg\pi}-1)^{-2}),\qquad
 \Delta_n=n^2 q^{-n}N_n-S .
\]
The earlier [capped-triples calculation (48a)](triples.md) retained a restricted set of ordered degree pairs with caps depending on the pair. That expression does **not** allow arbitrary exchanges of all four factors within a polynomial. In particular the complementary factor was distinguished by its degree and the opposite degree. Here I first prove a single-polynomial identity, then justify its own full-sum normalization from [base (1)–(7)](frozen-base.md). Section 3 below supplies the explicit bridge back to (48a). I do not replace that note's caps while holding its other restrictions fixed.

Take any integer $n/2<t\le n$, and define
\[
 U_t(X)=\sum_{\substack{A Y_1 Y_2 Y_3=X\\
                    \deg A,\deg Y_1,\deg Y_2,\deg Y_3<t}}
 \left(\tfrac14-\frac{\deg A}{n}\right)\mu(Y_1)\mu(Y_2).
\]
The four positions are ordered. No coprimality restriction. The following is an identity on every input including prime powers:
\[
 U_t(X)=\sum_{r=0}^n h_{n,t}(r)b_r(X),\qquad
 h_{n,t}(r)=
 \begin{cases}
 -r/n,&r\le n-t,\\
 r/n-1/2,&n-t<r<t,\\
 1-r/n,&r\ge t.
 \end{cases} \tag{1}
\]
In particular the central line is needed when $2t>n+1$.

**Proof.** For fixed $A$ put $C=X/A,\ r=\deg C$. The negative of the signed triple sum inside is $-\mu(C)$ if $r<t$, since no triple is cut. For $r\ge t$ it is
\[
 \mu(C)+\sum_{D\mid C,\ \deg D\le r-t}(\mu*\mu)(D)
\]
by disjointness of the three omitted tails when $2t>r$. This also holds for $r=t$ directly from the omitted tails. Multiply these expressions by $\deg A/n-1/4$. In the extra sum group $L=AD$, so $\deg L\le n-t$ automatically enforces $\deg A<t$. Its coefficient at $L$ is
\[
 \left((\deg/n-1/4)*\mu*\mu\right)(L)
 =-\left(\deg L/n+1/4\right)\mu(L).
\]
Indeed the degree function convolved with $\mu$ is $\Lambda$, and $\Lambda*\mu=-(\deg)\mu$ by applying the degree derivation to $1*\mu$. Here $1$ denotes the constant arithmetic function. Thus the three coefficients before simplification are $-r/n-1/4,\ r/n-3/4,\ 3/4-r/n$ in increasing degree order. Adding $1/4$ everywhere is allowed by $\sum b_r(X)=0$ for $n>0$. This proves (1).

**Exact zeros.** If some prime factor of $X$ has degree at least $t$, no factorization in the definition is possible. If $X$ is squarefree then $b_{n-r}(X)=\mu(X)b_r(X)$ by taking the complementary divisor. The coefficients in (1) are antisymmetric, so $U_t=0$ for every squarefree $X$ with $\mu(X)=+1$. This includes equal-degree boundaries since the middle coefficient at $n/2$ is zero. Equivalently, on squarefree inputs of even parity exchanging the signed and unsigned pairs preserves each sign product, and the average degree of the first position over all such symmetries is $n/4$. Without squarefreeness the complementary-divisor identity can fail. For example $X=T(T-1)^2$ has two distinct primes, $n=3,t=2$ and $U_t=1$.

## 2. Smoothing and the actual whole-sum main term

Use a fixed smooth probability density $\psi$ supported in $[.54,.59]$. For definiteness normalize $\exp(-1/((v-.54)(.59-v)))$ on the interior and use zero elsewhere. Put
\[
 U(X)=\int U_{\lceil vn\rceil}(X)\psi(v)\,dv=\sum_{r=0}^n h(r/n)b_r(X).
\]
Equivalently $h$ is the mean of the three-piece formula with breakpoints $1-v,v$. For almost every $v$ the integer breaks agree exactly at every $r/n$. The average is smooth with $h(1-x)=-h(x)$, $h(x)=-x$ on $[0,.41]$ and $h(x)=1-x$ on $[.59,1]$. In particular $h(0)=h(1)=0$ and $h'(0)=-1$. No estimates uniform in an increasingly sharp density are assumed.

I obtain the whole-sum comparison
\[
 \boxed{\quad n^2\mathbb E_n U(X)U(X+1)
       = S+\Delta_n+O_{q,\psi}(q^{-n/200000}).\quad} \tag{2}
\]
This step uses the earlier base arguments, with their published progression and derivative inputs. It does not follow from the algebra alone. To check the changed main term, let
\[
 M_{r,s}=[x^ry^s]\prod_\pi(1-q^{-\deg\pi}(x^{\deg\pi}+y^{\deg\pi})),\qquad
 B_{r,s}=\mathbb E_n b_r(X)b_s(X+1).
\]
Base (1) with $c_1=c_2=1$ uses weights $(r-n)(s-n)$. At $r,s\ge .59n$ these equal $n^2 h(r/n)h(s/n)$. At all other pairs $B-M$ is zero for $r+s\le n$ and exponentially small after summation by the **small-degree progression argument** of base §3 for $\min(r,s)\le.6n$. The mark on that side is squarefree when its Möbius coefficient is nonzero. The bound has strict slack at $.6$, so $O(n^4)$ external factors are included in the error of (2). This application needs neither an unexplained exceptional-shift estimate nor a conjectural derivative improvement. In fact only the small-degree progression input is needed here in addition to base (1).

For the reference term $n^2 h(r/n)h(s/n)=rs$ when both degrees are $\le .41n$. The other terms and the omitted infinite tails cost $O_{q,\psi}(q^{-.09n})$ using the absolute coefficient bound at radius $q^{1/4}$ of base §1. The infinite weighted sum $\sum rs M_{r,s}=S$ by the two factors $1-x,1-y$ of the generating series. This proves (2). Omitting this main term would lead to a false zero target for the regrouped statistic. The alternate exact description is $U=\Lambda/n-\sum_r g(r/n)b_r$ with $g(x)=1-x-h(x)$, so $g(x)+g(1-x)=1$. Here $\Lambda$ has the degree normalization and vanishes outside prime powers.

## 3. Roughness, powers and accumulated error

Take $z=\lceil n^{4/5}\rceil$. A rough input has no prime of degree below $z$. For any fixed smooth $h$ just used, base (7) bounds
\[
 n^2\mathbb E_n |U(X)U(X+1)|\mathbf1_{\text{either input is not rough}}
 \ll_{q,\psi} n^{-1/5},\qquad n^2\mathbb E_n|U(X)U(X+1)|\ll_{q,\psi}1 .
\]
I rechecked the support issue. Expanding over the first at most 19 distinct primes below $\lfloor n/200\rfloor$ produces a finite difference bounded by the product of the normalized degrees times a constant for the first 19 derivatives, times $2^{\omega}$ for the remaining radical. The proof uses only arguments in $[0,1]$, with no requirement that the weight vanish near zero. For each residual radical the smallest quarter of its primes give the divisor bound using $16^{\omega(D)}$ at $\deg D\le n/4$. The two forced divisors including the lists have total degree at most $.69n$. The sieve and list sum in base (7)–(8) therefore apply unchanged. The result is for the **combined smooth statistic**. It need not hold for one discontinuous cap or after separating all its terms.

On the rough set either input having a repeated prime has probability $O_q(q^{-z})$ by counting prime squares. Since $|U(X)|\le \|h\|_\infty\tau(X)$, Cauchy and the fourth divisor moment give a normalized loss $\ll_{q,\psi} n^2(n+1)^{15/2}q^{-z/2}$. This uses uniform marginals for both translates. Thus the parity test is used only after the powers have been charged.

Define $\mathcal O_n$ to be the squarefree monics of degree $n$ with an odd number of distinct prime factors, at least three of them, and all factor degrees in $[z,.59n)$. An input with a factor of degree $\ge.59n$ is omitted exactly by the cap argument. For $X$ in this set with normalized prime degrees $\boldsymbol{x}=(x_1,\ldots,x_m)$ define
\[
 F(\boldsymbol{x})=\sum_{I\subseteq\{1,\ldots,m\}}(-1)^{|I|}
           h\left(\sum_{i\in I}x_i\right),\qquad
 \mathcal A_n=n^2q^{-n}\!\sum_{X,X+1\in\mathcal O_n}
             F(\boldsymbol x(X))F(\boldsymbol x(X+1)).
\]
The ordering of the prime factors is immaterial. This normalization counts each polynomial once. Combining (1)–(2) with the two losses gives
\[
 \boxed{\quad \Delta_n=\mathcal A_n-S+O_{q,\psi}(n^{-1/5}).\quad} \tag{3}
\]
In particular the **entire** signed sum in capped-triples (48a), including its $n^2$ multiplier, equals $\mathcal A_n-S+O_{q,f,\psi}(n^{-1/5})$ on the earlier reductions. No separate small block is silently removed from the new scalar. The absolute bound above gives only $\mathcal A_n=O_{q,\psi}(1)$. What would be needed is $\mathcal A_n=S+o(1)$ along all degrees.

## 4. Why the remaining signs cannot just be dropped

For three factors with every normalized degree $<.41$, the weight is $+2$. For five with every two degrees summing to $<.41$, the weight is $-6$. Both assertions follow by summing the singleton and pair contributions and using the complementary subsets. These are open sets of normalized profiles. Even a one-variable check shows the higher odd types cannot be discarded on the basis of their marginal mass.

Indeed $n\mathbb E_n U=1$ for large $n$ by the means of $b_0,b_1,b_r$ being $1,-1,0$ for $r\ge2$. Its rough and squarefree restriction changes this by $o(1)$, by the same one-sided list estimate as in §3 (use $v=1$ in base (8)) and the prime-square estimate. The contribution of the squarefree rough three-prime part to this one-variable mean tends to
\[
 I_3=\frac16\int_{x,y>0,\ x+y<1}
 \frac{-2(h(x)+h(y)+h(1-x-y))}{xy(1-x-y)}\,dx\,dy.
\]
For a fixed positive lower cutoff this is the prime-count formula and a Riemann sum, ordering the three primes and dividing by six. Repeated choices at fixed positive lower cutoff are exponentially negligible. The lower cutoff can be sent to zero afterwards by the one-variable absolute-tail estimate. The integral converges absolutely since the smooth finite difference is $O(\min(x,y,1-x-y))$ and vanishes near any vertex with one coordinate $\ge.59$.

As a numerical scale check take $h_0(x)=-x$ below $1/2$, $1-x$ above it, with value zero at equality. Its triple numerator is $2$ on the half-bounded triangle and zero off it, up to the boundary. Thus its integral with the factor $1/6$ is
\[
 \frac13\int_0^{1/2}\frac{-2\log(1-2x)}{x(1-x)}\,dx=\frac{\pi^2}{6}.
\]
For instance with $u=2x$ the two integrals of $-\log(1-u)$ against $1/u$ and $1/(2-u)$ are $\pi^2/6$ and $\pi^2/12$ by their series. Write $d(x)=h(x)-h_0(x)$, antisymmetric and supported in $[.41,.59]$, with $0\le d\le1/2$ on the left half. Integrating the difference first on the simplex with all coordinates above $\epsilon$, the inner $y$ integral contributes $2\log((1-x-\epsilon)/\epsilon)/(1-x)$. The $\log\epsilon$ coefficient vanishes by antisymmetry, giving
\[
 I_3-\frac{\pi^2}{6}
 =-2\int_{.41}^{.5} d(x)\frac{\log((1-x)/x)}{x(1-x)}\,dx
 \ \ge -\tfrac12\log^2(.59/.41).
\]
Consequently $I_3>1.57$ while the total mean is 1. The aggregate of the remaining odd types has a strictly negative limiting one-variable contribution. This does not assert any sign or lower bound for their joint contribution at shift one. It diagnoses a failure of a three-factor-only approximation even before testing dependence between translates.

## 5. Coverage and audit boundary

The [joint audit](../reviews/joint.md) covers (32)–(37) subject to the ordinary finite-field Weil bound. The mixed improvement, logarithmic losses and selected subfamilies are separate auditor-derived estimates, not an audit of (1)–(3) here.

* At $m=.52n,\ u=.28n$, $n+u-3m+k/2\le-.14n$ even allowing $k=u$. A mixed-term improvement cannot fix that exponent. Reversing the central pair places the two $.10n$ marks below the reversed $.1095n$ high cutoff. The $.730n$ illustration has zero smooth weight. A nonzero example with all margins positive is recorded in the capped-triples note and its test output.
* The selected signed deletion using a divisor of $AY$ keeps $\mu(Z)$ unrestricted. For selections using both signs, the discrepancy involves the explicit center in capped-triples (49). The complementary patterns retain their hit **minus their center**. An exponential saving with fixed slack on selected terms, or the auditor's $O_q(n^{-89})$ per specified unscaled component under logarithmic slack and its partner cap, survives polynomial summation only on that stated support. The missing-divisor and long-factor patterns have no such bound. None of these errors is claimed for the unrestricted scalar in (3).
* The [adaptive-transition working file](transition.md) preserves a proposed diagnostic, with no independent verification of its limiting argument. It is not a dependency of (1)–(3). It addresses the worst coefficients after observing a partner variable, a different quantifier from the fixed weights in $\mathcal A_n$.
* Equation (50) of the capped-triples package concerns the termwise absolute majorant **before** recombination. It cannot contradict the bounded absolute mean after the smooth regrouping here. The latter bound is insufficient to establish the required main term.

The exact identity (1), its zero sets and the marginal checks isolate what the regrouping achieves. The aggregate error in (3) tends to zero, but no estimate here compares the surviving weighted joint distribution to $S$. There is no inferred independence from either the marginal calculation or the prime progression bound. This is the stopping point for this route.

## 6. Finite checks and provenance

Run with Python 3.9 or later and the standard library. [The script](../checks/research/check_regrouping.py) compares two integer computations of $4nU_t$. One allocates prime powers across all four positions, with exponents 0 or 1 on each signed position. The other computes the signed divisor-degree vector and tests (1). The output covers 1,579 factorization types and 8,556 type/cap combinations through degree 12, including 7,177 with repetitions. The squarefree even case vanished in all 694 instances. The false extension to even counts of distinct primes allowing powers has 3,069 nonzero examples. These tests do not evaluate the limiting correlation.

The F729 calculation uses radix-three digits, constant first, modulo $Z^6+Z^5+Z^4+1$ with the modulus checked over $\mathbb F_3$. The helper is adapted from the arithmetic of CD's counterexample program. For $X=T^3-T$ all three roots are distinct, encoded $0,1,2$, and $X+1$ has three distinct roots $654,655,656$. Both normalized weights $U$ are $2$ before rough restriction. This is a finite test of simultaneous nonvanishing. A search of the much narrower family $T^5-T+c$ over the same field did not find simultaneous full splitting for any $c$. It proves no general exclusion for quintics or negative weights.
