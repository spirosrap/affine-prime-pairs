> **Research draft · UNVERIFIED.** [Scope and assumptions](../README.md) · [Original hashes and edits](../SOURCES.tsv) · [Reproduction](../CHECKS.md). Line numbers and digest references refer to the original records.

# Gap one via inverse classes and complementary averages

Research working note, 16 December 2026. This is a separate continuation of the [smooth-divisor checkpoint](frozen-base.md), abbreviated CP. No claims of external verification or priority.

## 1. Audit before further deductions

I take $q=729$ fixed throughout the new work. $\mathcal M_m$ denotes monics of degree $m$ in $\mathbb F_q[T]$, $V_m$ polynomials of degree $<m$, and norms are $|D|=q^{\deg D}$. $\mu$ is Möbius, $R_z$ indicates no prime of degree $<z$. CP uses
\[
 b_j(F)=\sum_{D\mid F,\ \deg D=j}\mu(D),\qquad B_{jk}=\mathbb E_{F\in\mathcal M_n} b_j(F)b_k(F+1).
\]
All divisors and prime indices are monic. Write $N_n$ for the prime-pair count on **all** of $\mathcal M_n$, $S=\prod_P(1-(|P|-1)^{-2})$ and $\Delta_n=n^2q^{-n}N_n-S$.

### Identities and progression deletion

* CP (1) uses two zero-sum identities, one on the finite polynomial and one on the infinite reference coefficients. For the latter, after dividing by the two linear factors the local change from 1 is $-q^{-2d}X^dY^d/((1-q^{-d}X^d)(1-q^{-d}Y^d))$ at degree $d$. Absolute coefficient summability at radius $q^{1/4}$ is enough even for the truncated rows, since $(j+n)(k+n)q^{-(j+k)/4}\ll_q n^2q^{-n/4}$ outside the square. No symmetry of $B$ is needed. The proper-power bound is harmless.
* I checked [Sawin, Theorem 1.7 and definitions](https://arxiv.org/pdf/2102.09730v2#page=5). It gives a bound relative to the **unit mean** for a representation of $S_n$, invertible class, squarefree modulus of degree $m\le n$. To check the sign convention independently, the Frobenius trace polynomial on exterior powers of the root permutation module after stabilizer invariants is $\prod_{P\mid F}(1-(-t)^{\deg P})$. For a multiplicity block, the exterior powers of its permutation module have invariants only in degrees 0 and 1, as seen by transposing two selected letters. Frobenius permutes the resulting block sums. Thus the trace in degree $j$ is $(-1)^jb_j$ also for nonsquarefree $F$. The mixed derivatives in CP (2) are consistent with this convention. Explicitly $C_1=\sum_{i=0}^{m-2}\binom{m-1-i}{n-j-i}\binom{n+m-2-i}{n-m}$ and $C_2=\binom{m-1}{n-j}\binom{n+m-2}{n+1-m}$ for $m\ge2$. There is no need to interchange a binomial upper and lower index at an endpoint. When $m=1$ the only relevant $j+k>n$ case has the other degree $n$. Uniform sums of positive-degree monics kill every nonprincipal character mod a linear prime, hence its inverse series is 1. The omitted unit mean for each $Q$ is bounded by the reciprocal zeta expansion in CP, using at most $\binom{n+\omega(Q)}{\omega(Q)}=q^{o_q(n)}$ exponent choices.
* In the unbalanced switch the class of the large divisor is $\pm B^{-1}$ modulo the smaller squarefree divisor. It is a unit by the equation. The normalized principal contribution is $\le q^{-a+o_q(n)}$ with $a$ here the larger divisor degree. In CP (3), the ratio between the binomials with lower indices $n+1-m$ and $n-m$ costs at most $2n$, also when $m=n$. The triangle claim is about ordered degrees. It does not extend to a square straddling the entropy threshold.
* I checked the precise character estimate in [Sawin–Shusterman, Theorem 2.1](https://arxiv.org/pdf/1808.04001v2#page=8). Its length is $t\le m$ on an arbitrary translate of $V_t$ modulo a **squarefree** degree-$m$ modulus, with nontrivial character extended by zero. The bound is $(1+\sqrt q)\binom{m-1}t q^{t/2}$. The modulus in CP is the product of private odd primes left after conditioning, not the possibly repeated slopes. The $T$ split when $AB$ is a cube replaces the ratio difference by $\pm1/(TAB)$ even at a common slope prime of the split. A forced factor then has valuation exactly one in the gcd of the new slope and offset, because the old slope must have been a unit there. The quotient must avoid another $T$. In the exceptional derivative count the difference of two squares is divisible by $P^{2e-1}$ for $P^e$ exactly dividing the slope, even if $P$ divides the squarefree kernel. The congruence for a fixed common radical $J$ is on the derivative, whose image contains a cubed subspace of dimension $\lfloor l/3\rfloor$, paying the cost of splitting into shared residue classes up to one power of $q$. These checks are needed for uniformity in the two complementary polynomials.
* I reran the CP script with bytecode disabled and obtained identical output. In CP (4) the three exponential savings at 729 are approximately $.0004111561,.0000081864,.0000063198$, each strictly beyond $1/200000$. At $3^{14}$ the three tests exceed $9/250$ and the two strict inequalities $a>\theta n,m>\rho a$ contradict $a+m\le(1+\rho)\theta n$. The earlier large-field conclusion survives this audit. The finite coefficient tests and numerical slack do not by themselves verify the arithmetic argument.

### Smoothing, roughness and model

CP uses $I=(.599,.864)$ and $f(t)=(t-.73)w(t)$ with the fixed CP smooth cutoff equal to one on $[.6,.863]$ and zero off $I$. The upper endpoint $1.575/1.82505<.863$ is strict. The multiplier $f(j/n)f(k/n)$ retains every undeleted block with the proper centering after multiplication by $n^2$. It would be invalid to replace the smooth product by a sharp polygon before differencing.

For the small-factor tail I checked specifically the use of distinct primes, the degrees allowed in the sieve square, and the unbounded number of remaining factors. A list of 19 primes on each side and the two quarter-degree auxiliary divisors force at most $.69n$ degrees. Adding twice $\lfloor n/8\rfloor$ leaves positive room for CRT. The fact that a prime of the other list can remove a prohibition only increases the upper bound by the displayed correction in CP (8). With 19 entries and last degree $u$, the sum with first degree $<\delta n$ is bounded on that side by a constant times $\sum_{u\le n/200}n^{-19}(n/u)^{17}\delta n\,u^{17}=O(\delta)$. If $\delta n\le1$ the discarded event is empty. For CP (10) use the smaller sieve cutoffs relative to $a,b,L$ specified there, since the original $.7n$ allowance does not always cover $a+b$.

CP (9) is equivalent to the goal. CP (10a) is **sufficient only**, even for a sequence of fixed $\delta\downarrow0$. Fixed $\delta$ then $n\to\infty$ is essential for its density-of-exceptions statement. The factorial estimate uses $m(v_m-v_{m-1})=-v_{m-z}$, $m\ge1$, with negative subscripts zero. The discarded proper-divisor logarithmic tail has summable size $\ll_q q^{-z/2}$. The separate tilted law in CP is a test of block information only. In particular it cannot be used to lower-bound an actual translate discrepancy. Its pole removal uses an $\ell^1$ error at radius 1 before coefficient extraction, not a uniform bound on the growing mark polynomial at larger radius.

I found no fatal error in these steps. They remain working deductions from the cited theorems. With $0<\delta<1/400$ fixed, $z=\lceil\delta n\rceil$, $j/n,k/n\in I$, define
\[
 a=n-j,\quad b=n-k,\quad L=n-a-b,\qquad
 D_{ab}=q^{-n}\!\!\sum_{\substack{A,B,C,Z\ {\rm monic}\\
 (\deg A,\deg B,\deg C,\deg Z)=(a,b,j,k)\\BZ-AC=1}}
 R_z(A)R_z(B)(\mu R_z)(C)(\mu R_z)(Z).
\]
Then $D_{ab}=B^{(z)}_{jk}$,
\[
 \Delta_n=n^2\sum_{j/n,k/n\in I} f(j/n)f(k/n)D_{ab}
          +O_{q,f}(\delta+q^{-n/200000}),\qquad |D_{ab}|\ll_q z^{-4}.
 \tag{A}
\]
Here $.136n<a,b<.401n$, $L>.198n$. All new estimates below use these meanings of $a,b$. Even the strip $|a-b|\le\tau n$ costs $O_{q,f}((\tau+1/n)\delta^{-4})$ for fixed $\delta$ before passing to $\tau\downarrow0$. A priori one cannot discard all comparable degrees.


## 2. A short replacement for the two complementary roughness weights

The goal here is enough uniformity to act on the inverse classes, without assuming a power saving for a single pair of prime indicators. In this and subsequent sections it suffices to take $0<\delta\le10^{-5}$ and $n$ sufficiently large depending on $\delta$. Numerical upper bounds on $\delta$ are conveniences. Set $\sigma=1/50$.

**Claim.** There exist real coefficients $\ell_D$, supported on squarefree products of primes of degree $<z$, $\deg D\le\sigma n$, $|\ell_D|\le1$, with
\[
 U(X)=\sum_{D\mid X}\ell_D\ge R_z(X),\quad
 \mathbb E_{\mathcal M_a} U\ll_q1/z,
\]
and similarly at $b$. Replacing $R_z(A)R_z(B)$ in $D_{ab}$ by $U(A)U(B)$ costs in absolute value
\[
 O_q\big(z^{-4}\mathcal E(\delta)+q^{-n/100}\big),\qquad
 \mathcal E(\delta)=\exp[-c\delta^{-1}\log(1/\delta)]
 \tag{B}
\]
for some absolute $c>0$. The signs and the roughness of $C,Z$ are retained. No assertion of vanishing error for fixed $\delta$ relative to $n^{-4}$ is intended.

**Construction.** Group prime degrees into $z/2^{i+1}\le d<z/2^i$, $i\ge0$, stopping once empty forever. Each band has $\sum_P1/|P|\le 2$ by the prime count. Put $K=\lfloor1/(1000\delta)\rfloor$, $m_i=2(K+i)$. For $s_i$ the number of distinct primes in that band dividing $X$, take
\[
 U_i=\sum_{l=0}^{m_i}(-1)^l\binom{s_i}l,\quad
 U=\prod_i U_i,\qquad T=\sum_i\binom{s_i}{m_i+1}\prod_{t\ne i}U_t.
\]
The alternating partial sum identity gives $0\le U-R_z\le T$ by telescoping. A term of $U$ or $T$ only uses degrees totalling at most $(4K+6)z<\sigma n$ for large $n$. Each selected divisor determines the whole choice of bands, including a potential excess band in $T$. In particular $U,T\ll q^{o_q(n)}$ for these input lengths by the distinct-factor bound, uniformly in the cutoffs.

For a uniform monic of degree $a$ or $b$, any expectation after expansion into divisibilities of total union degree at most that length equals the independent Bernoulli calculation with success probabilities $r_P=1/|P|$. Each band has survival probability bounded below by a positive constant and expected excess at most $2^{m_i+1}/(m_i+1)!$. The sum of these errors over $i$ is $O(\mathcal E(\delta))$, by the factorial bound, on reducing $c$ if necessary. Independence of bands and $\prod_{d(P)<z}(1-r_P)\asymp_q1/z$ prove
\[
 \mathbb E U\ll_q z^{-1},\qquad \mathbb E T\ll_q\mathcal E(\delta)z^{-1}.
\]
Here and below the lower Mertens estimate follows from the same logarithmic expansion as the upper one.

We will also need these bounds with the factor
$K_z(X)=\prod_{P\mid X,\ d(P)<z}(1-2r_P)^{-1}$.
Expand it positively in squarefree divisors $J$ with coefficients $\beta_J=\prod_{P\mid J}2/(|P|-2)$. Truncate at $\deg J\le n/20$. The discarded expectation with $U$ or $T$ is at most $q^{-n/40+o_q(n)}\sum_J\beta_J |J|^{-1/2}$ by divisibility and the pointwise bound above. The series converges by the prime count. For the rest, all union degrees are at most $.07n$, so we can transfer to the Bernoulli model and then restore the full positive product since $U,T\ge0$. Tilting by $K_z$ there has normalization $\prod(1+O(r_P^2))=O_q(1)$, preserves independence and changes probabilities to $r_P/(1-2r_P+2r_P^2)=r_P+O(r_P^2)$. The same band proof works with 3 in place of 2 and with comparable survival products.

For fixed coprime $A,B$, $C=C_0+Bw,\ Z=Z_0+Aw$ for $w\in V_L$. Away from $AB$, roughness excludes two different residues per prime. At a prime dividing $AB$ it excludes one. The sieve square in CP (8), now of cutoff $\lfloor L/3\rfloor$, therefore bounds the joint probability by $\ll_q z^{-2}K_z(A)K_z(B)$. Bound the error in the two complementary weights by $T(A)U(B)+U(A)T(B)$, average with this correction, and drop coprimality in the nonnegative upper bound. This proves (B). A naive truncation by the number of prime factors across all degrees would instead encounter an unbounded harmonic sum.

## 3. The exact inverse-class expansion

Orient the marked factors by length, using $j\le k$ and $h=k-j=a-b\ge0$. If necessary swap the two pairs of variables, writing $BZ-AC=\varepsilon$ with $\varepsilon=1$ or $-1$. The estimates are independent of this sign. Put $F_z=\mu R_z$. For $D\mid A,E\mid B$ from (B), write $d=\deg D,e=\deg E$. We may assume $(D,E)=1$ and $(C,Z)=1$. Any prime of $DE$ is smaller than $z$, so $C,Z$ in the support of $F_z$ are automatically prime to $DE$. The monic $B/E$ of degree $b-e$ is forced to equal the representative of $\varepsilon (EZ)^{-1}\bmod DC$ since $b-e<j+d$. Conversely the degree and leading-coefficient test for this representative suffices, since $(BZ-\varepsilon)/(DC)$ then exists and is monic of degree $a-d$. This is where the constant determinant is used.

For Laurent series use $\mathbf e(u)=\exp(2\pi i\,\mathrm{Tr}_{q/3}([T^{-1}]u)/3)$. Define $m=L+d+e=j+d-(b-e)$ and
\[
 T_{DE}(W)=q^{-j-k}\sum_{\substack{C\in\mathcal M_j,Z\in\mathcal M_k\\(C,Z)=1}}
 F_z(C)F_z(Z)\,\mathbf e\!\left(\frac{\varepsilon W\overline{EZ}}{DC}\right)
 \tag{C}
\]
on the support just specified, where a bar denotes the modular inverse. Then the sifted replacement in (B) is exactly
\[
 \sum_{(D,E)=1}\frac{\ell_D\ell_E}{|DE|}
 \sum_{W\in V_m}\mathbf e(-[T^{m-1}]W/T)\ T_{DE}(W).
 \tag{D}
\]
In this formula $\mathbf e(-[T^{m-1}]W/T)$ means the character of the negative scalar coefficient times $T^{-1}$. Indeed the annihilator of $V_{b-e}$ modulo the monic $DC$ is $V_m$ under the top-coefficient pairing (the opposite top monomial detects the leading coefficient). Subtracting $T^{b-e}$ contributes exactly the scalar displayed. The projection costs $q^{-m}$, and $q^{j+k-n-m}=q^{-d-e}$. In particular there is **no** further $q^{-m}$ saving left. Reciprocity permits moving the inverse to the other modulus because $\deg W<\deg(DC)+\deg(EZ)-1$.

### Zero term

For $W=0$, (C) equals $u_j u_k+O_q(q^{-z})$ with $u$ from CP. Indeed any common prime must have degree at least $z$. The signed coefficient sum
\[
 L_0=\sum_{(D,E)=1}\ell_D\ell_E/|DE|
\]
is the expectation of $U(A)U(B)$ in independent prime-by-prime flag pairs with probabilities $(1-2r_P,r_P,r_P,0)$ for neither, only left, only right, both. Within any band the inclusion-exclusion terms where one side uses more than $m_i$ primes have total absolute mass at most $2\exp(2)\sum_{l>m_i}2^l/l!$ by comparison to independently selecting subsets. Band survival on both sides is bounded below, so multiplication gives
\[
 L_0=\prod_{d(P)<z}(1-2r_P)(1+O_q(\mathcal E(\delta)))\ll_q z^{-2}.
\]
With the CP factorial estimate the normalized total zero term, after summing $O(n^2)$ blocks and multiplying by $n^2$, has limsup $\ll_q \delta^{-2}/(\lfloor .5/\delta\rfloor!)^2$. Bounding this term by the absolute sieve mass would have lost powers of $n$.


## 4. Nonzero inverse frequencies, uniformly over arbitrary one-side weights

The following is an unconditional estimate in the inverse expansion, using the classical finite-field Weil bound. The Cauchy step accommodates coefficients far more general than signs.

**Lemma.** Assume the parameter ranges of (A)–(D), $j\le k$, and $0\ne W\in V_m$. Replace the two $F_z$ in (C) by arbitrary complex coefficients of modulus at most 1 supported on squarefree monics prime to $DE$. Then, uniformly,
\[
 |T_{DE}(W)|\le q^{-\gamma(h,d)+o_q(n)},\qquad
 \gamma(h,d)=\max\{h/4,(h-d)/2\}. \tag{E}
\]
The $o_q(n)$ can be taken $O_q(n/\log(2+n))$ in this lemma. The first argument is useful even when $d\ge h$. This is a bound for a **single** nonzero frequency, including ones divisible by some of the primes in the moduli. There is no assumption of a generic shift or invertible $W$.

**Complete sums used below.** For squarefree $M$, extend inverse expressions by zero at excluded residues. A complete additive Fourier sum factors by CRT. On a field of size $Q$ a nonconstant reciprocal phase $a/x+\ell x$ with $a\ne0$, or $a/(x+t)-a/x+\ell x$ with $at\ne0$, costs at most $4\sqrt Q$ in absolute value, omitting the finite poles. This follows for example from [Cochrane–Pinner, Theorem 1.1 and (1.9)–(1.13)](https://www.math.ksu.edu/~cochrane/research/stepmix.pdf#page=3), taking trivial multiplicative factor $g=1$, nontrivial additive character, finite poles of order one and polynomial part degree 0 or 1. In particular no Artin–Schreier degeneracy can absorb a simple pole. The CRT character induced by $\mathbf e(\cdot/M)$ on each prime is nontrivial by the perfect pairing. The bound for a complete sum also bounds a sum over a translated $V_s$ when $s\le\deg M$, since the Fourier expansion of an affine-subspace indicator has absolute coefficient sum 1. For $s>\deg M$ multiply by $q^{s-\deg M}$. At primes with zero coefficients or colliding poles use the trivial norm instead. Factors $4^{\omega(M)}$ are $q^{O_q(n/\log(2+n))}$ by splitting at degree $\lfloor\frac12\log_q n\rfloor$. The same subexponential bound holds for the number of squarefree divisors of any nonzero polynomial of degree $O(n)$.

**First estimate.** Write $K_C(Z)$ for the kernel of (C), including $(Z,DC)=1$ and zero elsewhere. We can omit the extra restriction $(Z,E)=1$ in this kernel since it is imposed by the $Z$ coefficient before Cauchy. Cauchy in $Z$ bounds the square of (C) by the average over $C_1,C_2$ of
\[
 \left|\mathbb E_{Z\in\mathcal M_k} K_{C_1}(Z)\overline{K_{C_2}(Z)}\right|. \tag{F}
\]
Here the average has denominator $q^{2j}$ with unsupported pairs contributing zero. Let $G=(C_1,C_2)$ and $M=D[C_1,C_2]$ where brackets denote lcm. At primes of $C_i/G$ not dividing $W$ a single nonzero reciprocal remains, since $E$ is a unit. All other primes can be paid for trivially. For $\deg M\ge k$, (F) is therefore at most
\[
 q^{-k+o_q(n)}|M|^{1/2}|DG|^{1/2}
 |(W,C_1)(W,C_2)|^{1/2}
 =q^{d-h+o_q(n)} |(W,C_1)(W,C_2)|^{1/2}.
\]
The mean of $|(W,C)|^{1/2}$ over the supported $C$ with denominator $q^j$ is $\le\sum_{J\mid\operatorname{rad} W}|J|^{-1/2}=q^{o_q(n)}$, by counting multiples. For $\deg M<k$ just bound (F) by 1. The fraction with $\deg G>2j+d-k$ is $\ll_q q^{-(2j+d-k)}$ by summing over common divisors. This suffices since $j>2h$ in our range. Taking a square root gives the second saving in (E).

**Second estimate.** In (F) separate the local factors at $C_1$ from all others. Their product is a bounded function invariant under $Z\mapsto Z+C_1H$ for $H\in V_h$, including its zeros. Denote the remaining product by $J(Z)$ of modulus at most 1 and period $M'=D(C_2/G)$. These shifts permute $\mathcal M_k$. Averaging them and then using Cauchy bounds the square of (F) by
\[
 \mathbb E_{H\in V_h}\mathbb E_{Z\in\mathcal M_k}
 J(Z+C_1H)\overline{J(Z)}. \tag{G}
\]
This is a real nonnegative number by the square identity. $H=0$ costs at most $q^{-h}$. For each $H\ne0$, at primes in $C_2/G$ not dividing $WH$ there are two distinct simple poles, since $C_1$ is a unit there. Using the complete bounds and their incomplete versions, the inner absolute average costs
\[
 q^{o_q(n)}(1+q^{\deg M'-k})\,|C_2/G|^{-1/2}
 |(C_2/G,WH)|^{1/2}
 \le q^{-j/2+d+o_q(n)} |(C_2,C_1WH)|^{1/2}.
\]
Here $C_2$ is squarefree, so the whole of $G$ is included on the right. For fixed $C_1,H,W$ all nonzero, the final gcd factor averages to $q^{o_q(n)}$ over $C_2$ by the earlier divisor argument. Since $j/2-d>.279n$ and $h<.265n$, the averaged (G) is at most $q^{-h+o_q(n)}$. Taking the two square roots proves (E). This argument does not divide by $H$ modulo a prime where it vanishes.

**Consequence.** For each fixed $\tau>0$ and $h\ge\tau n$ we can discard, for each $D,E$ and each degree pair, *any* set of nonzero modes of cardinality at most $q^{\gamma(h,d)-\tau n/16}$, allowing dependence on those data. Indeed $\sum|\ell_D|/|D|\le1+\sigma n$, so the total error after (A) is $O_{q,f,\tau}(q^{-\tau n/32})$ for sufficiently large $n$. In particular this removes the low digits $\deg W<\lfloor h/8\rfloor$. Taking $\tau=\delta^6$ for each fixed $\delta$ first, the $h<\tau n$ strip has normalized limsup $O_{q,f}(\delta^2)$ by (A). This is a deletion inside the comparable-degree range even for $h$ much smaller than a typical sieve degree.

**Why it does not sum immediately.** With $j=.68n,k=.72n$, $D=E=1$, there are $q^{.4n}$ modes and (E) saves $.02n$ in the exponent. The elementary absolute bound after this substitution is exponentially worse than (A). The degenerate $W=0$ was correctly treated separately. In particular one cannot set $W=0$ in the gcd averages or interchange the rough and unsieved diagonal deletions.


## 5. Summing packets by averaging the complementary factors first

A second estimate improves on termwise summation. It also locates an obstruction in a dispersion argument.

Collect (D) at fixed $d,e$ and put $Q=DC,\ P=EZ$. The part of $Q$ supported below $z$ determines $D$ exactly. Likewise for $P,E$. Thus each side now has just one coefficient of modulus $\le1$, supported on squarefree monics. The condition $(D,E)=1$ is built into $(P,Q)=1$. Reciprocity permits exchanging the variables and changing the sign in the inverse phase. Put
\[
 r=\min(j+d,k+e),\quad s=\max(j+d,k+e),\quad H=s-r,\quad
 u=n-s,\quad m=r+s-n=r-u .
\]
Now $Q$ denotes the shorter variable. We have $r>.599n,\ s<.884n,\ H<.285n,\ 2H<r,\ u>.116n$. For a set $\mathcal W\subset V_m\setminus\{0\}$ of size $N$ and $|\lambda_W|\le1$, the packet, including the original normalization $q^{-d-e}$, has form
\[
 \mathcal T=q^{-r-s}\sum_{Q\in\mathcal M_r,\ P\in\mathcal M_s,\ (Q,P)=1}
 \alpha_Q\beta_P\sum_{W\in\mathcal W}\lambda_W\,\mathbf e(W\bar P/Q).
\]
The signs of $W$ can be changed. The packet must be common to this degree group. No factor of $q^{d+e}$ is missing.

**Large sieve bound.** For arbitrary $|\alpha|,|\beta|\le1$ with $\alpha$ supported on squarefrees, one has
\[
 |\mathcal T|\le q^{o_q(n)}
 \big(q^{-H/2}\sqrt N +q^{-r/2} N\big).
 \tag{H}
\]
In particular for $H\ge\tau n$ and any fixed $0<\eta<\tau$ one can delete $q^{H-\eta n}$ nonzero modes in a packet, with exponential saving after all polynomial costs. The second term saves since $r>2H$. The estimate complements (E) when $d-e$ nearly equals $h$.

**Proof by frequency multiplicity.** Let $K_Q(P)$ be the sum over the packet, extended by zero off units. Expand on $\mathcal M_s=T^s+V_s$ in normalized additive Fourier coefficients. The frequencies are the truncations to $s$ digits of $A/Q$, $\deg A<r$, distinct for a fixed $Q$. The phase from $T^s$ has modulus one. The sum of squares of the coefficients is $\le N$ by inversion permuting units and ordinary additive orthogonality on $R/Q$ applied before restriction to units. At any one frequency the coefficient is bounded by
\[
 q^{-r/2+o_q(n)}\sum_{W\in\mathcal W}|(W,Q)|^{1/2}.
 \tag{I}
\]
Indeed complete at each prime in $Q$ with the one-pole Weil estimate. Its **mean square upper bound over $Q$**, also valid for the largest coefficient per $Q$, is $q^{-r+o_q(n)}N^2$, by Cauchy and $\mathbb E_Q|(W,Q)|\le q^{o_q(n)}$ on this squarefree support for nonzero $W$.

Let the reduced denominator of $A/Q$ be $G$, $\deg G=g$. For any other contributing $Q'$ at the same frequency,
\[
 [T^{-1}]\, (A/Q)\,Q'v=0\quad(v\in V_H).
\]
This follows because the first $s$ digits agree with a fraction of denominator $Q'$ and $\deg Q'v<s$. These are $\min(g,H)$ independent scalar constraints on $V_r$: reduce modulo $G$, use $g\le r$, the numerator unit, and the perfect pairing. Hence there are at most $q^{r-\min(g,H)}$ monic $Q'$ of degree $r$. This includes the case of denominator 1.

Cauchy over $P$, then Parseval, bounds $|\mathcal T|$ by the Fourier $\ell^2$ norm of $q^{-r}\sum_Q\alpha_Q K_Q$. In the part $g\ge H$, apply Cauchy at each frequency with multiplicity $\le q^{r-H}$ and use the energy bound $N$. This gives $q^{-H}N$ for the squared norm. For each $g<H$ there are at most $q^{g+o_q(n)}$ such frequencies per $Q$ by counting divisors of $Q$ and numerators. Use multiplicity $q^{r-g}$ and the mean square of (I). This gives $q^{-r+o_q(n)}N^2$ for the squared norm per $g$. Summing norms proves (H).

For example take $(j,k)=(.68,.72)n$, $D=E=1$. At any fixed loss $\eta>0$ the length allowed for a full low-frequency space increases from $(.02-\eta)n$ in (E) to $(.04-\eta)n$ in (H). The desired length is $.4n$. With every frequency the first term in (H) is $q^{(2r-n)/2}$, which grows everywhere in this problem.

### What can nevertheless be removed for the entire packet

Take now $\lambda_W=\mathbf e(-[T^{m-1}]W/T)$ for $W\in V_m$, temporarily **including zero**, reflecting $W$ and the coefficient together if reciprocity changed orientation. The kernel is exactly $q^m$ times
\[
 (P,Q)=1,\quad \varepsilon\bar P\bmod Q\in\mathcal M_u .
\]
For a reduced Fourier fraction $A/G$ with $G\mid Q$, its coefficient up to the monic translate phase equals
\[
 V_Q(A/G)=q^{-u}\!\!\sum_{\substack{B\in\mathcal M_u\\(B,Q)=1}}
             \mathbf e(-\varepsilon A\bar B/G).
 \tag{J}
\]
This complete-to-incomplete transformation uses no geometric input. Subtraction of $W=0$ subtracts the Fourier coefficient of the unit indicator, namely $(\phi(Q)/|Q|)\mu(G)/\phi(G)$, by CRT. Write $V_Q^*$ for the difference. At $G=1$ the two leading terms cancel.

For $g\le u$, expand $(B,Q/G)=1$ by divisors $J\mid Q/G$. If $u-\deg J\ge g$, the remaining monics are uniform modulo $G$ and the unit reciprocal sum is $\mu(G)$ since $A$ is a unit. Extending this main term to all $J$ gives exactly the subtracted coefficient. Shorter lengths and the artificial extension cost at most $q^{g-u+o_q(n)}$, using the divisor count and no cancellation. Thus $V_Q^*\ll q^{g-u+o_q(n)}$. **A second, different estimate holds for all $g$**:
\[
 \sum_{A\bmod G}^{*}|V_Q^*(A/G)|^2\ll q^{\max(0,g-u)} .
 \tag{K}
\]
Indeed additive Parseval counts pairs of monics $B,B'$ of degree $u$ in the same unit class modulo $G$. There are at most $q^u q^{\max(0,u-g)}$ such ordered pairs, and the subtracted unit indicator has energy at most one. The star selects reduced numerators. For $g>u$, injectivity actually gives the full unstarred energy for (J) equal to $q^{g-2u}$ times the number of eligible $B$.

By the multiplicity calculation for (H), the squared contribution at denominator degree $g$ after averaging $Q$ and Cauchy in $P$ is
\[
 \le q^{-\min(g,H)+o_q(n)}
       \min\big(q^{3g-2u},1\big)\quad(g\le u),\qquad
 \le q^{g-u-\min(g,H)+o_q(n)}\quad(g>u).
\]
The factor counting divisors of $Q$ is absorbed. Hence, if $H\ge\tau n$ and $0<\eta<\tau$, **the whole nonzero packet at reduced denominators $g\le u+H-\eta n$ is negligible**, without restricting its number of modes. For $g\le u$ split at $g=u/2$. For $g>u$ the saving is at least $\min(u,\eta n)$ in the squared norm. The unresolved portion includes the full denominator $g=r$, with excess
\[
 r-u-H=2r-n>.198n .
\]
The frequency in this last deletion is the dual of $P$, distinct from the original inverse variable $W$. Do not count both deletions twice. A previously removed sparse $W$-packet also has negligible projection onto any subset of these dual frequencies, since the proof of (H) bounds the full Fourier norm.
