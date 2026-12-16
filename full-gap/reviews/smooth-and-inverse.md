> **Informal audit or independent derivation · no formal certification.** [Scope and assumptions](../README.md) · [Original hashes and edits](../SOURCES.tsv) · [Reproduction](../CHECKS.md). Line numbers and digest references refer to the original records.

# Independent audit of the smooth-divisor and inverse-class route at q = 729

16 December 2026 UTC. **The full asymptotic remains open in these arguments.** I verified the reduction and the stated truncation budgets using the cited inputs. There is no established bound of the required size for the retained signed average. The estimates on isolated modes, sparse collections and reduced denominators solve distinct parts of the problem. They cannot simply be multiplied or their deletions intersected.

Only this route was reviewed. The comparison model, other field sizes, proposed additive-twist geometry and Lean work are outside the conclusions. Each input capture used two agreeing byte reads and a separate byte-verified copy. The [base](../notes/frozen-base.md) has SHA-256 `1e3061752abe2a8d83f1203ed3cb853f387b9109429ffa279004fc3fed7039c7`. The initial inverse draft has SHA-256 `23fe95a0e23c6eea50ecd4dd39199d6a5648985ab595a27176b11c4a072104cf` and the expanded version `2429d700d17dd08d1f0883365e92a51584cd9d6f6a930b7c9afeed2059a405be`. I use the expanded line numbers below. The finite source programs were inspected and re-executed on copies, with checkpoint and inverse outputs identical. The independent diagnostics have separate code. None provide asymptotic evidence in place of a proof.

## 1. Reference identity and sharp length checks

Let $q=729$, $\mathcal M_n$ be the monics of degree $n$ over $\mathbb F_q$, $V_n$ the polynomials of degree $<n$, and $\mathbb E_n$ the normalized monic mean. Write $|P|=q^{\deg P}$, $b_j(F)=\sum_{D\mid F,\deg D=j}\mu(D)$, $B_{jk}=\mathbb E_n b_j(F)b_k(F+1)$. Put
\[
 S=\prod_P(1-(|P|-1)^{-2}),\qquad
 \Delta_n=n^2q^{-n}\#\{F\in\mathcal M_n:F,F+1\ {\rm prime}\}-S .
\]
Primes and divisors are monic. The goal is $\Delta_n\to0$ through all integer degrees. For $j+k\le n$, including equality, CRT gives $B_{jk}=M_{jk}$, the coefficients of $\prod_P(1-X^d/|P|-Y^d/|P|)$ with $d=\deg P$. A common prime divisor is impossible. Factoring out $(1-X)(1-Y)$ leaves local changes of absolute norm $O_q((R/q)^{2d})$ at $R=q^{1/4}$. The sum over primes converges. Hence the row and column sums vanish, and the mixed derivative at $(1,1)$ equals $S$. For $n>0$ the corresponding polynomial sums are $\sum b_j=0$, $\sum jb_j=-\Lambda$ by inversion. Thus centering both factors by any fixed $cn$ preserves the moment. Truncating the reference costs $O_q(n^2q^{-n/4})$ by the weighted coefficient norm. Proper powers cost $O_q(n^2q^{-n/2})$ since their base degrees are at most $n/2$. This proves base (1) without an assumption of symmetry.

### Progressions, base lines 49–88

I checked [Sawin, Definition 1.6 and Theorem 1.7](https://arxiv.org/pdf/2102.09730v2#page=5). For degree $N\ge m$, squarefree modulus of degree $m$, and a unit residue it controls discrepancy from the **unit mean** by $2(C_1+\sqrt q C_2)q^{(N-m)/2}$. The representation $\bigwedge^j\mathbb C^N$ is the induced sign/trivial representation. Taking stabilizer invariants on each multiplicity block only degrees zero and one survive, since swapping two selected equal roots changes the wedge sign. Frobenius on the block sums permutes distinct roots. The exterior trace series is $\prod_{P\mid F}(1-(-t)^{\deg P})$, giving $(-1)^j b_j$ even for repeated factors.

With $x$ tracking sign letters, $y$ the rest, the sign twist of the remaining letters gives $\prod_i(1+y\lambda_i)/(1-x\lambda_i)$. In the removed letters only zero or one sign letter can survive, giving the extra factor $(1+vx)/(1-vy)$. The mixed derivative contributes $(x+y)/(1-x)^2$ per differentiated variable. For $C_1$ subtract the divided $m$th derivative in $v$ at $-1$ from the mixed derivative there, yielding
\[
 \frac{(x+y)^m}{(1+y)(1-x)^{2m-1}}
 -\frac{(x+y)y^{m-1}}{(1+y)(1-x)^m}
 =x\sum_{i=0}^{m-2}\frac{(x+y)^{m-1-i}y^i}{(1-x)^{2m-1-i}} .
\]
Consequence for $m\ge2$, with out-of-range binomials zero,
\[
 C_1=\sum_{i=0}^{m-2}\binom{m-1-i}{N-j-i}\binom{N+m-2-i}{N-m},\quad
 C_2=\binom{m-1}{N-j}\binom{N+m-2}{N+1-m}.
\]
This implies base (2), including $N=m$ and $j=N$. At $m=1$ in the upper triangle the larger mark is $n$ and every nonprincipal inverse series is 1 by uniformity on positive-degree monics. At $m=0$ there is no upper triangle. The unit mean itself is $O(q^{N-j-m+o_q(n)})$ using $(1-qt)\prod_{P\mid Q}(1-t^{\deg P})^{-1}$ and at most $q^{N-j}$ remaining factors. Uniform subexponential bounds follow by splitting primes at half $\log_q n$, then using $\binom{n+\omega(Q)}{\omega(Q)}$ for supported powers.

Sort the two marks as $m\le a$, $s=m/n,t=a/n$. In the upper triangle fix the smaller squarefree divisor. There are at most $q^m$ choices at unit shift $\pm1$. With the $q^{-n}$ normalization the error power is $27^{-(n-m)}$. Applying the binomial entropy inequality and allowing the one-step lower-index shift gives
\[
 |B_{jk}|\le q^{-a+o_q(n)}+O_q((n+1)^2e^{n g(s,t)}),
\quad g=H(s,1-t)+H(1+s,1-s)-(1-s)\log27,
\]
where $H(x,y)=x\log x-y\log y-(x-y)\log(x-y)$. On $.6\le s\le t\le.608$ both derivatives are positive, by $27(1-s^2)/(4s^2)>1$ and $1-t>s-1+t$. At $.608,.608$ the exponent is below $-.0032944$, while at $.609,.609$ it is positive. Only a fixed negative margin pays for summation.

### Three deletions, base lines 91–148

Use $\theta=.6$, $\rho=16501/20000$, $d_0=23/40$, $\eta=1/200000$. With $x=(1-\theta)/(2\theta)$, $y=(1-\rho)/(2\rho)$, $\xi=d_0/(6-d_0)$, the respective bases are
\[
 X=2^\theta(1+x)^{1+\theta}(27x)^{-(1-\theta)},\quad
 Y=((1+y)^{1+\rho}(27y)^{-(1-\rho)})^\theta,\quad
 Z=(1+\xi)^2(27\xi)^{-d_0/3}.
\]
For $m\le\theta n$ use $2^m$ and the binomial test at $x$. Monotonicity follows from $54x(1+x)>1$. For $a>\theta n,m\le\rho a$, fix the complement of the larger mark and the smaller mark, necessarily coprime. This leaves the degree-$a$ Möbius sum in an invertible class. The $q^{n-a+m}$ choices give the normalized exponential part $\binom{a+m}{a-m}27^{-(a-m)}$. Monotonicity uses $27y(1+y)>1$, then the endpoint base below 1. For $L=j+k-n>d_0 n$, fix coprime complementary factors $A,B$ of degrees $n-j,n-k$. The equation $BZ-AC=1$ leaves the forms $C=C_0+Bw,Z=Z_0+Aw$ with $w\in V_L$ and primitive slopes. Taking the unique reduced solution to the unit congruence and adding the monic leading term constructs the starting pair. The $q^{n-L}$ choices exactly pay for normalizing by $q^L$.

For the derivative bound in the last case, the difference of offsets is $\pm1/(AB)$. A vanishing derivative means $AB$ is a cube. Split $w=c+Tv$, remove the forced gcd of each form (at most $T$ by primitivity), and exclude a second $T$ in that quotient. The new difference $\pm1/(TAB)$ has nonzero derivative. This works also at $T\mid AB$. The resulting forms $f_i=b_i+a_i v$ have length $l=L+O(1)$ and total degree of offsets and slopes $2n+O(1)$. Each derivative fiber is $v=r_0+w_0^3$ with $w_0\in V_h$, $h=\lceil l/3\rceil$. The numerators $D_i=a_i f_i'-a_i'f_i$ are fixed on it. If $D_i=0$, primitivity implies $f_i\mid f_i'$ and the nonconstant cube has weight zero. Otherwise the discriminant sign follows from Frobenius permuting the Vandermonde, with zero at repeated roots. Evaluating $\operatorname{Res}(f_i,D_i)/\operatorname{Res}(f_i,a_i)$ and reversing the resultant gives, up to a constant on the fiber, translated quadratic residue characters on $w_0$ to exponents $v_P(D_i)$ at primes away from $a_i$. Indeed cubing is bijective in each residue field and preserves the quadratic character. Slope primes are fixed units. Even valuations retain zero exclusions.

The common radical divides the nonzero fixed $a_2^2D_1-a_1^2D_2$. For each possible radical $J$ the derivative constraint has rank at least $\min(\deg J,\lfloor l/3\rfloor)$ because derivatives of $Ty^3$ include the required cubes and Frobenius is invertible modulo squarefree $J$. The number of conditioning classes of $w_0$ is at most $q^{\min(\deg J,h)}$, covered up to $q$. There are $q^{o_q(n)}$ possible radicals. With no private odd prime outside the prescribed exclusions, the first numerator has only $q^{o_q(n)}$ possible squarefree kernels. The square-root congruence argument in the [transfer review, §3](transfer.md) gives bad fraction $q^{-l/6+o_q(n)}$. Other fibers retain a nonprincipal prime after conditioning on shared primes and expanding exclusions. For positive remaining length $h'\le g'$ use [Sawin–Shusterman, Theorem 2.1](https://arxiv.org/pdf/1808.04001v2#page=8) on the translated character modulo the remaining squarefree modulus of degree $g'$. Its cost is $(1+27)\binom{g'-1}{h'}27^{h'}$, bounded by $O_q((1+\xi)^{2n}(27/\xi)^h)$. Above $g'$ use completeness, and for a singleton use 1. Divide by $q^h$, using $27\xi>1$. This proves base (4) without independent-character assumptions.

My rational logarithm bounds give $-\log_q(X,Y,Z)$ componentwise greater than $.000411156071,.000008186375,.000006319842$, respectively. All exceed $\eta$ strictly, and $d_0/6>\eta$. Thus the subexponential and $O(n^4)$ exterior costs fit. The undeleted degrees obey
\[
 .6<s\le t<\frac{1+d_0}{1+\rho}=\frac{10500}{12167},\qquad
 s>\rho t,\qquad s+t\le1.575 .
\]
The upper endpoint lies below $.863$ by exactly $121/12167000$. Here the base retains equality at $s+t=1.575$ as a possible boundary. The transfer later removes equality with its own slack.

## 2. Smoothing and roughness

Let $f(t)=(t-.73)w(t)$ for the fixed smooth filter of base line 153, equal to the centered linear function on $[.6,.863]$ and zero off $I=(.599,.864)$. Put $H_f(X)=\sum_{D\mid X}\mu(D)f(\deg D/n)$. In the centered identity the undeleted multiplier agrees exactly. On the smooth support $j+k>1.198n$ so the reference coefficients there are exponentially small. Thus
\[
 \Delta_n=n^2\mathbb E_n H_f(F)H_f(F+1)+O_{q,f}(q^{-\eta n}).
\]
Use this product **before** any rough degree polygon. A sharp cutoff would remove the derivative control.

To verify the small-prime tail, force coprime divisors $U,V$ on the two sides of total degree $\le.7n$. On the remaining primes forbid the two prescribed residues up to cutoffs $u,v\le n/200$ with minimum 1. The upper-bound sieve square uses divisors through $h_0=\lfloor n/8\rfloor$, so all paired lcms fit. For local bad probability $g_P$ use $b_P=g_P/(1-g_P)$. The identity $g([D,E])=g(D)g(E)\sum_{K\mid(D,E)}1/b(K)$ diagonalizes the quadratic form. Invert $y_K=\sum_{K\mid D}\alpha_Dg(D)$ on the divisor-closed support and take $y_K=\mu(K)b(K)/\sum b$ to get $\alpha_1=1$ and reciprocal cost $1/\sum b$. The full product measure has expected degree $\sum_P g_P\deg P\le u+v$ so more than half its mass fits. Using $d\pi_d=q^d+O_q(q^{d/2})$ gives the bound
\[
 \ll_q (uv)^{-1}\!\!\prod_{P\mid UV,\ \deg P<\max(u,v)}(1-2/|P|)^{-1}.
\]

List up to 19 distinct prime factors below $m_0=\lfloor n/200\rfloor$ on each side in increasing degree, breaking ties deterministically. For a list of length $h$ use threshold $u=m_0$ if $h<19$ and the last degree otherwise. The finite difference on the listed factors contributes at most $C_f\prod_i(d_i/n)$, with the remaining radical $M$ costing $2^{\omega(M)}$. Repetitions inside the original polynomial do not duplicate a Möbius mark. The smallest $\lfloor\omega(M)/4\rfloor$ primes have degree at most $n/4$, so $2^{\omega(M)}\le8\sum_{D\mid M,\deg D\le n/4}16^{\omega(D)}$. Forcing both lists and both short divisors uses at most $.69n$. Including the sieve square costs at most $.94n$. Incompatible gcds are dropped. The remaining divisor product per side costs at most $\prod_{u\le d(P)\le n}(1+16/(|P|-2))\ll_q(n/u)^{16}$. The list correction is bounded and each fixed degree contributes at most $1/n$ after summing its primes with the finite-difference factor.

After one exterior $n$ per side the bound per tuple is $O_{q,f}(n^{-h}(n/u)^{17})$. For $h<19$ the number of tuples is $O(n^h)$, or $O(\delta n^h)$ if the first degree is $<\delta n$. For $h=19$ and fixed $u$ the counts are $\le u^{18}$ or $\le\delta n u^{17}$. The corresponding sums are bounded by $n^{-2}\sum u$ and $\delta n^{-1}\sum1$. The event of degree $<\lceil\delta n\rceil$ is exactly degree $<\delta n$ on integers and empty for $\delta n\le1$. Thus the absolute tail is $O_{q,f}(\delta)$ uniformly for $0<\delta<1/400$ and large $n$. The total absolute smooth expectation after normalization is $O_{q,f}(1)$.

For fixed $\delta$, let $z=\lceil\delta n\rceil$ and write $B^{(z)}_{jk}$ for the rough marked mean of base §5. The determinant parameterization gives it exactly, with $a=n-j,b=n-k$ both in $(.136n,.401n)$ and $L=j+k-n>.198n$. Roughness of a product is the conjunction on factors, not a requirement that the two same-side factors be coprime. The one-sided sieve on each complement uses its own cutoff $\lfloor a/3\rfloor,\lfloor b/3\rfloor$, then the two-sided sieve on $V_L$ uses $\lfloor L/3\rfloor$. Their expected bad degrees are at most $z,z,2z$, respectively. Since $A,B$ are rough the two small-prime roots are distinct and both free. Thus $|B^{(z)}_{jk}|\ll_q z^{-4}$. Replacing this with the earlier $.7n$ forced-divisor allowance is invalid when $a+b$ approaches $.802n$. Large repeated primes may be discarded at cost $O_{q,\delta}(n^2q^{-z})$ by the union bound and bounded divisor count at fixed $\delta$ only.

Consequently base (9), the vanishing of the normalized smooth rough scalar in the order $\lim_{\delta\downarrow0}\limsup_n$, is equivalent to the goal, even along a vanishing subsequence of fixed cutoffs. The fixed-$\delta$ exceptional budget is $o_\delta(n^2)$ degree pairs or $O_{q,f}((\tau+1/n)\delta^{-4})$ on a strip. This gives no such statement for an unsieved sharp diagonal. Base (10a) is sufficient only. For its comparison use the series
\[
 \sum_m u_m X^m=(1-X)\prod_{\deg P<z}(1-(X/q)^{\deg P})^{-1},\quad
 u_m=q^{-m}\sum_{\mathcal M_m}\mu R_z .
\]
In the logarithm of the product the coefficients through $z-1$ are $1/i$, and the remaining absolute sum is $O_q(q^{-z/2})$ by the proper-divisor bound. For the exponential of the truncated log, $v_0=1$, $mv_m=\sum_{i=1}^{z-1}v_{m-i}$, negative indices zero. Hence $m(v_m-v_{m-1})=-v_{m-z}$. Positivity and block iteration give $v_b\le1/\lfloor b/(z-1)\rfloor!$. The discarded log tail changes first differences by $O_q(q^{-z/2})$ in sup norm. This gives the claimed factorial bound for $z\ge2$. With the two rough complement means the normalized comparison has limsup $O_q(\delta^{-2}/(\lfloor.5/\delta\rfloor!)^2)$. Uniform rectangle approximation is justified at each fixed cutoff by $z^{-4}$ and the corresponding comparison bound. The elementary absolute block sum on its own is only $O_q(\delta^{-4})$.

## 3. Complementary weights and inverse classes

In the inverse draft lines 45–79 use $0<\delta\le10^{-5}$ fixed, $\sigma=1/50$, $K=\lfloor1/(1000\delta)\rfloor$. The even truncations at $2(K+i)$ on dyadic degree bands have nonnegative product $U\ge R_z$ and one-excess majorant $T$. Their selected divisors are squarefree of degree at most $(4K+6)z<\sigma n$ for large $n$, even with $z\le2\delta n$. Each band has total reciprocal mass $\le2$ and survival bounded below. The factorial tail summed over bands is $O(\mathcal E(\delta))$, where $\mathcal E=\exp(-c\delta^{-1}\log(1/\delta))$ for some absolute $c>0$. The calculation in the [transfer review](transfer.md) applies with these constants since the union degrees including the $n/20$ correction are at most $.07n<.136n$ and $2\sigma n<L$. This proves the complementary replacement with absolute error $O_q(\mathcal E z^{-4}+q^{-n/100})$. Its first part persists at fixed $\delta$. The transfer's later smaller $\sigma$ and different $K$ must travel together.

Sort $j\le k$ and change the determinant to $\varepsilon=-1$ if the original order was reversed. Write $h=k-j=a-b$. For $D\mid A,E\mid B$ in the short expansions, $(D,E)=1$ and $(C,Z)=1$ are forced. Rough $C,Z$ are prime to $DE$. Then
\[
 B/E\equiv\varepsilon(EZ)^{-1}\pmod{DC},\qquad
 0\le b-e<j+d,\quad m=j+d-b+e=L+d+e .
\]
The degree and leading coefficient of the representative are essential. If correct, $(BZ-\varepsilon)/(DC)$ is monic of degree $a-d$. For the Laurent trace character, annihilating $V_{b-e}$ modulo $DC$ uses $V_m$. The top monomial requires all scalar multiples because $\operatorname{Tr}_{729/3}(1)=0$. The exact projection cost is $q^{-m}$ and $q^{j+k-n-m}=q^{-d-e}$. Thus each sieve pair contributes $\ell_D\ell_E/|DE|$ times
\[
 \sum_{W\in V_m}\mathbf e(-([T^{m-1}]W)/T)
 q^{-j-k}\!\!\!\sum_{\substack{C\in\mathcal M_j,Z\in\mathcal M_k\\(C,Z)=1}}
   F_z(C)F_z(Z)\mathbf e(\varepsilon W\overline{EZ}/(DC)).
\]
No additional $q^{-m}$ remains. Reciprocity is legitimate because $W/(DCEZ)$ has zero $T^{-1}$ coefficient. The zero inverse frequency is the independent coprime signed mean. At fixed $\delta$ it equals $u_j u_k+O_q(q^{-z})$ by a union bound. The combined signed sieve scalar is $O_q(z^{-2})$ by the independent disjoint local flags and band survival, exactly as in the transfer. This yields the factorial limsup bound. For a slowly growing cutoff use the [joint Euler repair](signed.md), since the isolated union bound need not sum.

## 4. Individual nonzero modes and their summation

For a fixed $D,E$ call the normalized inner sum $T(W)$. Its two signs may be replaced by bounded **separated** complex coefficients on squarefree inputs prime to $DE$. They cannot depend jointly on $C,Z$. For $W\ne0$ of degree below $m$ I obtain
\[
 |T(W)|\le q^{-\max(h/4,(h-d)/2)+O_q(n/\log(2+n))}.
\]
The proof uses [Cochrane–Pinner, Theorem 1.1 and (1.7)–(1.13)](https://www.math.ksu.edu/~cochrane/research/stepmix.pdf#page=3) for the complete additive sums at each prime. A nonzero simple reciprocal pole, or two distinct simple poles with opposite nonzero residues, and a linear twist cost at most $4\sqrt{|P|}$, because the polynomial part has degree zero or one, the local orders are one and the multiplicative factor is trivial. A local character is nontrivial by the residue pairing and CRT. Degenerate factors must be paid for trivially. The indicator of a translated coefficient subspace has Fourier coefficient absolute sum 1, so completion for length at most the modulus degree uses the same bound. Above the modulus degree pay the number of complete periods. Products of the local constants are $q^{O_q(n/\log(2+n))}$.

Cauchy in $Z$ leaves the mean over $C_1,C_2$ of the absolute correlation of the two inverse kernels. Exclude nonunits modulo $DC_i$ within each kernel. The $Z$ coefficient had already supplied the $E$ restriction. For $G=(C_1,C_2)$, the squarefree period is $M=D[C_1,C_2]$. For $\deg M\ge k$ the correlation is at most
\[
 q^{-k+o_q(n)}|M|^{1/2}|DG|^{1/2}
 |(W,C_1)(W,C_2)|^{1/2}
 =q^{d-h+o_q(n)}|(W,C_1)(W,C_2)|^{1/2}.
\]
Each private prime away from $W$ has a nonzero pole. Counting multiples bounds the normalized mean of $|(W,C)|^{1/2}$ by $\sum_{J\mid\operatorname{rad} W}|J|^{-1/2}=q^{O_q(n/\log(2+n))}$. For $\deg M<k$ the trivial cost 1 is paid by the fraction with $\deg G>j+d-h$, at most $O_q(q^{-(j+d-h)})$. This suffices since $j>2h$.

For the other saving, factor out the bounded kernel at all primes in $C_1$. It is invariant under $Z\mapsto Z+C_1H$, $H\in V_h$, including its zeros. The remaining product $J(Z)$ has period $D(C_2/G)$. The square of the correlation is at most $\mathbb E_{Z,H}J(Z+C_1H)\overline{J(Z)}$ by averaging translates and Cauchy. This quantity is nonnegative by the square identity. $H=0$ costs $q^{-h}$. For $H\ne0$ the two-pole bound applies at primes of $C_2/G$ away from $WH$. The absolute inner mean is at most
\[
 q^{o_q(n)}(1+q^{\deg(D C_2/G)-k})
 |C_2/G|^{-1/2}|(C_2/G,WH)|^{1/2}
 \le q^{-j/2+d+o_q(n)}|(C_2,C_1WH)|^{1/2}.
\]
Here squarefreeness is essential. Average the gcd over $C_2$ with $C_1,H,W$ fixed and nonzero. Since $j/2-d>.279n>h$, the diagonal dominates. Two square roots give $h/4$. At $h=0$ there is no saving, and at $W=0$ the divisor argument fails.

For fixed $\tau>0$ and $h\ge\tau n$, a set of at most $q^{\gamma-\tau n/16}$ nonzero modes for each $D,E$ costs $O_{q,f,\tau}(q^{-\tau n/32})$ after all exterior sums, with $\gamma=\max(h/4,(h-d)/2)$ and $\sum|\ell_D|/|D|\le1+\sigma n$. This includes $\deg W<\lfloor h/8\rfloor$. The strip with $\tau=\delta^6$ may first be paid on rough blocks in the fixed-order limit. In the sample $j=.68n,k=.72n,D=E=1$ the absolute termwise exponent is $.40-.02=.38$ per $n$. In fact $m-\gamma\ge j+k-n-h/2=2j-n+h/2>.198n$ throughout. Failure of this estimate to sum is not evidence of a large signed value.

### Common packets, inverse lines 155–227

Fix $d,e$ and group by $Q=DC,P=EZ$ ordered by length $r\le s$, with $H=s-r$. Unique small parts give separated weights, with the gcd restriction in the kernel. Then $r>.599n$, $s<.884n$, $u=n-s>.116n$, $H<.285n$, $2H<r$. Here $H=|h+e-d|$ may be zero even for $h>0$. For a common packet of $N$ nonzero modes with bounded weights, the per-modulus normalized Fourier energy is at most $N$ by permutation of units under inversion and ordinary orthogonality, since $m=r-u<r$. At any frequency the complete reciprocal estimate gives $q^{-r/2+o_q(n)}\sum_W|(W,Q)|^{1/2}$. The mean square of this bound over squarefree $Q$ with denominator $q^r$ is at most $q^{-r+o_q(n)}N^2$ using $\mathbb E_Q|(W,Q)|\le\sum_{J\mid\operatorname{rad} W}1$ on that support.

A reduced fraction of denominator degree $g$ and another contributing modulus $Q'$ agreeing through digit $s$ impose $\min(g,H)$ independent scalar constraints on $Q'$ by testing $Q'V_H$ in the residue pairing. For $g\ge H$ use multiplicity $q^{r-H}$ and energy $N$. For $g<H$ there are at most $q^{g+o_q(n)}$ candidates per modulus at each degree. Use multiplicity $q^{r-g}$ and the preceding mean square. The normalized norm is at most
\[
 q^{o_q(n)}(q^{-H/2}\sqrt{N}+q^{-r/2}N).
\]
This verifies (H) for common packets. At the sample lengths $N=q^m-1$ gives exponents $.18$ and $.06$ respectively, still inadequate. Replacing $Q'$ by its reduced denominator in the multiplicity count yields the [improved lemma](reduced-denominator.md), and the later [signed estimates](signed-audit.md) need the actual coefficient structure.

## 5. What has and has not been established

The above deductions accept the three explicitly linked theorems. They do not rely on a new cancellation conjecture. The [signed snapshot review](signed.md) gives exact retained sums and the verified $O_{q,f}(n^{-1/10})$ or $O_{q,f}(z/n)$ reduction errors. The remaining normalized signed sum being $o(1)$ is equivalent to the desired result. The open [small-gcd correlation](signed-remainder.md) would suffice in one second-moment approach and is stronger than necessary. Finite examples refute some proposed simplifications, not the asymptotic. No proof of the missing signed estimate, full asymptotic, counterexample to it, or formal verification is claimed.
