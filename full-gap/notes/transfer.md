> **Research draft · UNVERIFIED.** [Scope and assumptions](../README.md) · [Original hashes and edits](../SOURCES.tsv) · [Reproduction](../CHECKS.md). Line numbers and digest references refer to the original records.

# Strict-slack transfer to rough determinant sums, version 1

Frozen research snapshot, 16 December 2026. Working proof for independent audit. This does not prove the prime-pair asymptotic at 729. The [frozen base](frozen-base.md) is the earlier smooth-divisor note copied byte for byte, SHA-256 `1e3061752abe2a8d83f1203ed3cb853f387b9109429ffa279004fc3fed7039c7`. The new proof here can be read independently of the inverse-frequency calculations. It uses base (2), the derivative argument for base (4) with the exclusions specified below, and base (6)–(7) for the final implication only.

## Claim and exact range

Fix $q=729$ and work in $\mathbb F_q[T]$, with all divisors and prime indices monic, $\mathcal M_i$ the degree-$i$ monics and $V_i$ the polynomials of degree $<i$. Put $|P|=q^{\deg P}$. Let $\mu$ be polynomial Möbius, $R_z(X)=1$ if $X$ has no prime divisor of degree $<z$, zero otherwise. Fix
\[
 \sigma=10^{-6},\quad 0<\delta\le\sigma/1000,\quad
 z=\lceil\delta n\rceil,\quad K=\lfloor\sigma/(16\delta)\rfloor,\quad
 E_\delta=K^{-K}.
\]
Let $n\to\infty$ through integers. Take integers $j\le k$ with $.599< s=j/n\le t=k/n<.864$, and $a=n-j,\ b=n-k,\ h=k-j,\ L=j+k-n$. Thus $.136n<b\le a<.401n$, $L>.198n$. For $\varepsilon=\pm1$ define
\[
 D_{jk}(\varepsilon)=q^{-n}
 \sum_{\substack{A\in\mathcal M_a,B\in\mathcal M_b,C\in\mathcal M_j,Z\in\mathcal M_k\\ BZ-AC=\varepsilon}}
 R_z(A)R_z(B)\,(\mu R_z)(C)(\mu R_z)(Z).
\]
Swapping the two products negates $\varepsilon$. Write $H(x,y)=x\log x-y\log y-(x-y)\log(x-y)$ with natural logs and $0\log0=0$. Put
\[
 g(s,t)=H(s,1-t)+H(1+s,1-s)-(1-s)\log27,\quad
 \rho=16501/20000,\quad d_0=23/40.
\]

**Transfer estimate.** If **any** of the following three tests holds,
\[
 \mathrm{(P)}\quad g(s,t)\le-1/20000,\qquad
 \mathrm{(U)}\quad j\le\rho k,\qquad
 \mathrm{(L)}\quad j+k\ge(1+d_0)n,
\]
then uniformly in the degrees and both signs
\[
 \boxed{|D_{jk}(\varepsilon)|\ll_q E_\delta z^{-4}+q^{-n/200000}.} \tag{T}
\]
The constant is independent of $\delta$, for all $n$ sufficiently large depending on $q,\delta$ (in particular $n\ge 1/\delta$). The term $E_\delta z^{-4}$ persists for fixed $\delta$. The result is a two-limit estimate. At general degrees of this box, $|D_{jk}|\ll_q z^{-4}$ by the elementary sieve below or frozen base (10). All terms in (T) include the sum over the complementary factors. In (U) one may put $C$ and $B$ in the outer sum and take absolute values around the remaining sum, in (P) put $C$ outside, and in (L) put $A,B$ outside. We will only need (T).

## 1. Short divisibility weights and the absolute replacement error

Partition positive prime degrees below $z$ into bands $[z/2^{i+1},z/2^i)$, $i\ge0$. Denote by $s_i(X)$ the number of distinct prime divisors of $X$ in band $i$. Set $m_i=2(K+i)$, and
\[
 U_i(X)=\sum_{l=0}^{m_i}(-1)^l\binom{s_i(X)}l,\quad
 U=\prod_i U_i,\quad T=\sum_i\binom{s_i}{m_i+1}\prod_{v\ne i}U_v.
\]
All products are effectively finite. By the binomial identity for alternating partial sums,
$0\le R_z\le U$ and $U-R_z\le T$. Both $U,T$ are linear combinations of divisibility indicators with coefficients of modulus at most 1, supported on squarefree products of primes of degrees $<z$, total degree
\[
 \le z\sum_{i\ge0}(2K+2i+1)2^{-i}=(4K+6)z<\sigma n .
\]
The excess band in $T$ is unique for a given chosen subset. The expansion of $U$ has coefficients denoted $\ell_D$. Both functions are at most $q^{o_q(n)}$ on inputs of degree at most $n$, since the number of squarefree divisors is $q^{o_q(n)}$ uniformly. Here and below, an input of degree $O(n)$ has $O_q(n/\log(2+n))$ distinct primes by splitting at degree $\lfloor\frac12\log_q n\rfloor$.

**One-variable calculation.** Under independent prime flags with success probabilities $r_P=|P|^{-1}$ the band sum of probabilities is at most 2, using $d\#\mathcal P_d\le q^d$. The survival product in each band is bounded below by an absolute constant for this $q$. The expectation of the binomial excess is at most $2^{m_i+1}/(m_i+1)!$. The sum over $i$ is $O(E_\delta)$, also with 2 replaced by 3 or 4, since $K\ge62$ and $(2K)!\ge (2K/e_{\rm nat})^{2K}$ with $e_{\rm nat}=\exp(1)$. Multiplying band estimates and using $\prod_{\deg P<z}(1-r_P)\asymp_q z^{-1}$ gives $\mathbb E U\ll_q z^{-1},\ \mathbb E T\ll_q E_\delta z^{-1}$. The product estimate follows by logging and using $d\#\mathcal P_d=q^d+O_q(q^{d/2})$, from the factorization of $T^{q^d}-T$. For monics of degrees $a,b$ the same expectations hold exactly as in the independent calculation since every term involves divisibility of total degree below the input degree.

The bounds are still valid up to $O_q(q^{-n/50})$ with the extra positive weight
\[
 K_z(X)=\prod_{P\mid X,\ \deg P<z}(1-2r_P)^{-1}.
\]
To see this expand $K_z$ in squarefree divisibility indicators with nonnegative coefficients $\beta_J=\prod_{P\mid J}2/(|P|-2)$ on primes below $z$. For $\deg J>n/20$ bound the absolute expectation with $U$ or $T$ by $q^{-n/40+o_q(n)}\sum_J\beta_J |J|^{-1/2}$, using their pointwise bounds and the probability $\le1/|J|$ of divisibility. The series converges uniformly by the prime count. For the remaining $J$ the union degree is at most $(.05+\sigma)n<\min(a,b)$. Transfer exactly to the independent model, then restore the omitted positive weight there using $U,T\ge0$. Tilting by $K_z$ has normalization $\prod(1+O(r_P^2))\ll_q1$ and changes the probabilities to $r_P/(1-2r_P+2r_P^2)$. Band sums are now $\le3$ and survival products are comparable. This proves the stated weighted version.

**Conditional calculation for the two signs.** Fix $(A,B)=1$. The solutions for $C,Z$ are $C=C_0+Bw,\ Z=Z_0+Aw,\ w\in V_L$, with monic starting solutions. For primes below $z$ not dividing $AB$, the flags of divisibility of $C,Z$ are disjoint, with probabilities $r_P,r_P$. At primes of $AB$ just one is possible and has probability $r_P$. For products of $U$ or $T$ in both variables, the expectation in $w$ agrees with the independent-across-primes model with these per-prime laws, because $2\sigma n<L$. In a band, the probability of neither flag throughout is bounded below by a positive constant. Its difference from the expectation of the product of the two $U_i$ is bounded by the total absolute omitted inclusion-exclusion mass $\le 2\exp(2)\sum_{l>m_i}2^l/l!$. This follows by ignoring disjointness when bounding the sum over selected subsets in absolute value. The product of an excess binomial in one variable and $U_i$ in the other has expectation at most $\exp(2)2^{m_i+1}/(m_i+1)!$. Hence
\[
 \mathbb E_w U(C)U(Z)\ll_q z^{-2}K_z(A)K_z(B),\qquad
 \mathbb E_w [T(C)U(Z)+U(C)T(Z)]\ll_q E_\delta z^{-2}K_z(A)K_z(B).
\]
Indeed the joint survival product is at most $\prod_{\deg P<z}(1-2r_P)$ times the displayed correction, and this product without the correction is $\ll_q z^{-2}$. The conditional probability statement uses the determinant to distinguish the two forbidden residues.

**Replacement.** One can replace any subset of the four $R_z$ factors by $U$ with absolute normalized error $O_q(E_\delta z^{-4}+q^{-n/100})$. Telescope, bound each difference by $T$, other factors by $U$ and the signs by 1. The conditional calculation and the one-variable estimates with $K_z$ apply after using $q^{a+b+L}=q^n$ and dropping $(A,B)=1$ in the nonnegative majorants. This proves the assertion including repetitions of small primes within one polynomial. The same calculation without a difference gives the general $O_q(z^{-4})$ bound. It would be invalid to require independence at all primes simultaneously on the polynomial space.

## 2. Progressions and the two inverse orientations

The progression input is [Sawin, Theorem 1.7](https://arxiv.org/pdf/2102.09730v2#page=5) as evaluated in frozen base (2). For a squarefree modulus of degree $m\ge2$, a unit class, output length $N\ge m$, and $0\le i\le N$, the sum of $b_i$ on monics of degree $N$ in that class differs from the unit average by
\[
 \ll_q (n+1)^2\binom{m}{N-i}\binom{N+m}{N-m}q^{(N-m)/2},\qquad N,m\le n .
 \tag{1}
\]
Here $b_i(Y)=\sum_{X\mid Y,\ \deg X=i}\mu(X)$. The bound uses $\mathrm{Ind}_{S_i\times S_{N-i}}^{S_N}(\mathrm{sgn}\boxtimes1)$, including repeated roots, with the sign $(-1)^i$ removed in absolute value. The unit average itself costs $q^{N-i-m+o_q(n)}$ by the inverse-zeta coefficient argument in frozen base §2. When $i=N$ this is precisely a bound for a Möbius sum. When $N<m$ use at most one monic and $|b_i|\le q^{o_q(n)}$.

For (P) retain $R_z(C)$ and replace the other three roughness factors. Expand with $D\mid A,E\mid B,J\mid Z$ of degrees $d,e,v\le\sigma n$. Fix a contributing $C$ with $\mu(C)\ne0$. Thus $C$ is squarefree and prime to $DEJ$. We can impose $(D,EJ)=1$. No coprimality of $E,J$ is needed. Because $J$ is squarefree,
\[
 \mu(JX)=\mu(J)\mu(X)\mathbf1_{(X,J)=1},\qquad
 \mu(X)\mathbf1_{(X,J)=1}=\sum_{\substack{R\mid X\\\operatorname{rad}R\mid J}}\mu(X/R).
\]
The second identity follows prime by prime, with cancellation $1-1$ at primes common to $J,X$. There are $q^{o_q(n)}$ possible $R$ through degree $n$ by stars and bars on $\omega(J)=o_q(n)$ primes. Put $l=\deg R$. Discard $v+l>k$. Writing $Z=JRX'$ and $B=EB'$, the remaining variable $Y=B'X'$ runs through the class
\[
 Y\equiv \varepsilon(EJR)^{-1}\pmod{DC},\qquad
 m=j+d,\quad N=n-e-v-l,\quad i=k-v-l,\quad N-i=b-e .
\]
It has weight $b_i(Y)$. Indeed the degree and leading coefficient determine $A=(EJRY-\varepsilon)/C$ monic of degree $a$, divisible by $D$. The modulus is squarefree, and the class a unit, despite the possible repeated factors of $EJR$.

For $N\ge m$ multiply (1) by $q^{j+d+e+v-n}$, accounting for the total number of choices and normalization. The unit average contributes $q^{-k+v+o_q(n)}$. For the error the power of $q$ becomes
\[
 q^{-(n-j)/2+(d+e+v-l)/2}.
\]
Further,
\[
 \binom{m}{b-e}\le 3^e 4^d\binom{j}{b},\qquad
 \binom{N+m}{N-m}\le\binom{n+j}{n-j}.
\]
For the first inequality lower $b$ stepwise at cost $\le b/(j-b+1)<3$ and raise $j$ at cost $\le1+b/(j-b+1)<4$. For the second increase $N$ first and note that the ratio when increasing $m$ by one at $N=n$ is $(n+m+1)(n-m)/((2m+2)(2m+1))<1$ for $m\ge .599n$. Thus after summing lengths the error is at most
\[
 q^{o_q(n)}\exp(n g(s,t))\,(12\cdot27^3)^{\sigma n}. \tag{2}
\]
In particular the costs for enumerating the $E,J$ divisors must both be included. For $N<m$ the trivial term costs $\le q^{-a+3\sigma n+o_q(n)}$. These estimates imply (T) on (P). They include the whole lower range $s\le.6$ since $H(s,1-t)\le s\log2$ and the resulting upper bound increases to a value below $-.002$ at $.6$.

For (U), keep both $B,C$ rough, fix them and expand only $D\mid A,J\mid Z$. Carry out the same $R$ convolution. Here $B,C$ must be coprime, $(D,BJ)=1$ and $BJ R$ is a unit modulo $DC$. The remaining monic $X'=Z/(JR)$ has degree $N=k-v-l$ in class $\varepsilon(BJR)^{-1}\bmod DC$, with weight $\mu(X')$. This is the direct inverse-class switch, retaining the short congruence length $h-d-v-l$ only when nonnegative. The normalization and counts cost $q^{-h+d+v}$. For $N\ge m=j+d$ the unit average costs $q^{-k+v+o_q(n)}$. The binomial with upper index $N+m$ is at most $\binom{k+j}{k-j}$ by the same monotonicity (here $m/k>.599$). The error is at most
\[
 q^{o_q(n)}27^{2\sigma n}\binom{k+j}{k-j}27^{-(k-j)}
 \le q^{o_q(n)}27^{2\sigma n}
 \big[(1+y)^{1+\rho}(27y)^{-(1-\rho)}\big]^{.6n},\quad
 y=(1-\rho)/(2\rho).
\]
Indeed $k\ge j/\rho>.6n$ and $27y(1+y)>1$. For $N<m$ use $q^{-h+2\sigma n+o_q(n)}$ with $h\ge(1-\rho)k>.1n$. This proves (T) on (U) after the numerical checks below.


## 3. Large combined degree

For (L), keep $A,B$ rough and coprime, and expand only $J\mid C,\ I'\mid Z$ with $\deg J=v,\deg I'=w_0\le\sigma n$ (also $v\le\sigma n$). Require $(J,I')=1$, as forced by the equation. With $C=JC',Z=I'Z'$ one has
\[
 BI' Z'-AJ C'=\varepsilon,\quad
 C'=C'_0+BI' x,\quad Z'=Z'_0+AJ x,\qquad x\in V_{L'},\quad L'=L-v-w_0.
\]
Both quotients are monic of degrees $j-v,k-w_0$. A monic starting solution exists by first solving the single unit congruence for $C'$ and fixing its leading term. The slopes are coprime and each form is primitive by the determinant. The signs cost the extra conditions $(C',J)=(Z',I')=1$, i.e. at most one excluded residue per indicated prime, specified before the derivative split. The sum of degrees of offsets and slopes is exactly $2n$.

For completeness, the bound used from frozen base (4) with these exclusions, for $\xi=d_0/(6-d_0)$, is
\[
 \left|q^{-L'}\sum_x^*\mu(C')\mu(Z')\right|
 \le q^{o_q(n)}\left((1+\xi)^{2n}(27\xi)^{-L'/3}+q^{-L'/6}\right).
\]
The rational offset difference is $\pm1/(AJBI')$. If its derivative vanishes the denominator is a cube, so split $x$ modulo $T$ and divide any forced $T$ out of the forms, excluding a further $T$ in that quotient. The new difference has nonzero derivative and lengths shift by $O(1)$. All exclusions become constant conditions or at most a bounded number of forbidden residues per prime. For the resulting forms $b_i+a_i x$ on $V_l$, $l=L'+O(1)$, use $x=r+y^3,\ y\in V_{\lceil l/3\rceil}$ on derivative fibers. The derivative numerators $D_i=a_i^2r'+a_i b_i'-a_i'b_i$ have combined degree at most $2n+O(1)$. Zero numerators give zero weight. The discriminant resultant in frozen base §3 converts the signs to translated quadratic characters at the odd primes and exclusions at the private even primes, with the shared primes treated by conditioning. Shared radicals divide the fixed nonzero $a_2^2 D_1-a_1^2D_2$, and their conditioning costs at most $q^{o_q(n)}$ on average by the derivative subspace of cubes.

The extra exclusion primes in $JI'T$ number $o_q(n)$, uniformly. Before inclusion-exclusion, mark fibers with no private odd prime outside these primes. The squarefree kernel of $D_1$ on such fibers is supported on the slopes, fixed difference and extra primes. This still allows only $q^{o_q(n)}$ kernels, so the square-root congruence count in frozen base §3 gives at most $q^{l/2+o_q(n)}$ derivatives. After division by the number of derivatives the cost is $q^{-l/6+o_q(n)}$. On the rest, admissible residue intersections from the exclusions are $q^{o_q(n)}$ in number since at most a bounded number per prime are forbidden. Each surviving positive-length translated character sum has at least one nonprincipal prime left, on a squarefree modulus. Apply [Sawin–Shusterman, Theorem 2.1](https://arxiv.org/pdf/1808.04001v2#page=8) for length at most modulus degree, completeness above it and the trivial bound for a singleton. This is the same binomial bound as in the frozen base. No squarefreeness of $A,B$ is used.

After fixing degrees, $q^{a+b+v+w_0}q^{L'}=q^n$ pays for all choices. The first term has base at most
\[
 (1+\xi)^2(27\xi)^{-d_0/3}(27\xi)^{2\sigma/3}
\]
and the second saves $(d_0-2\sigma)/6$ in base $q$. This proves (T) on (L).

## 4. Slack and the unresolved sum

Write $\eta=1/200000$. In (P) the required inequality is
\[
 \sigma\log(12\cdot27^3)+\eta\log729 < 1/20000 .
\]
For (U) and (L) the displayed upper bases including all $\sigma$ penalties are strictly below $729^{-\eta}$. This leaves room for the uniform $q^{o_q(n)}$ factors, polynomial enumeration and the replacement tail. See [transfer-checks.py](../checks/research/transfer-checks.py) and transfer-results.txt. No polynomial loss in $n$ multiplies the $E_\delta z^{-4}$ term at the individual-block level.

For the original count let $S=\prod_P(1-(|P|-1)^{-2})$ and $\Delta_n=n^2q^{-n}\#\{F\in\mathcal M_n:F,F+1\ \mathrm{prime}\}-S$. Use the frozen base §4 fixed smooth $f(t)=(t-.73)w(t)$ supported in the closure of $(.599,.864)$, with $w=1$ on $[.6,.863]$. In the following sum let $j,k$ range in **both orders**, put $s=\min(j,k)/n,\ t=\max(j,k)/n$ and take $\varepsilon=1$ if $j\le k$ and $-1$ otherwise. The only retained region $\mathcal R$ is
\[
 .599<s\le t<.864,\quad g(s,t)>-1/20000,\quad s>\rho t,\quad s+t<1.575.
\]
It implies $.6<s\le t<10500/12167$. From frozen base (6) and (7) **first**, and only then the rough deletions (T),
\[
 \Delta_n=n^2\sum_{\mathcal R} f(j/n)f(k/n)D_{\min(j,k),\max(j,k)}(\varepsilon)
  +O_{q,f}\big(\delta+\delta^{-4}E_\delta+n^4q^{-n/200000}\big).
\]
One can also delete $|j-k|\le\tau n$ at additional cost $O_{q,f}((\tau+1/n)\delta^{-4})$, e.g. choose $\tau=\delta^6$ at fixed $\delta$ and let $n$ grow first. The strip deletion must be made on the rough sums. For $(s,t)=(.68,.72)$ and $(.7,.7)$ all three numerical tests fail. A neighborhood remains even when the diagonal strip is deleted. The limit as $\delta\downarrow0$ of the limsup in $n$ of the absolute retained normalized sum must be zero for the full asymptotic, and would suffice. No such estimate is claimed here.

### Verification boundary

The transfer and the earlier CP inputs are mathematical arguments for review, independent of the unverified additive-twists geometry. The finite programs test arithmetic and identities. They do not check geometric theorems, asymptotic uniformity or prime-pair cancellation.
