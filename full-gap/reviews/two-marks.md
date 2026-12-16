> **Informal audit or independent derivation · no formal certification.** [Scope and assumptions](../README.md) · [Original hashes and edits](../SOURCES.tsv) · [Reproduction](../CHECKS.md). Line numbers and digest references refer to the original records.

# Two marked factors with the other factorization held fixed

Independent continuation, 16 December 2026. The [frozen note](../notes/balanced.md) (BF) ends with a question at line 309. I distinguish an estimate for the average of conditional discrepancies, a pointwise substitution, and a signed comparison. Only the first is proved below in a short range. Sections 3–5 give additional obstructions and a separate repair. The open prime-pair estimate is unaffected.

## 1. An averaged comparison with the exact coprimality mask

Fix $q=729$, $n=s+u$, $.599n<r,s<.884n$ in either order, $a=n-r$, $\lambda=\log_q n$, $\varepsilon=\pm1$. All lengths are integers. Take independent uniform monics $P,B,B'$ of degrees $s,u,u$, and set $X=BP-\varepsilon,\ X'=B'P-\varepsilon$. Let $\mathcal M_m$ denote the degree-$m$ monics, $|D|=q^{\deg D}$, $\tau$ the monic divisor count. For each $H'\mid X'$ allow
\[
 b_D=b_D(P,B',H'),\quad |b_D|\le \tau(D),\qquad
 W(H)=\sum_{D\mid H,\ \deg D=k} b_D.
\]
Dependence on the whole second factorization and on $P$ is allowed, including using the sign of a conditional discrepancy. Dependence on the sampled first $B$ is excluded. Write
\[
 T_{H'}=\mathbb E_{B}\!\sum_{H\mid X,\ \deg H=r,\ (H,H')=1}W(H),\qquad
 C_{H'}=q^{-r}\!\sum_{H\in\mathcal M_r,\ (H,PH')=1}W(H).
\]
Both functions still depend on $P,B'$. Then **uniformly for**
\[
 0\le k\le\min(u,r-n/2)-1000\lambda
\]
and all sufficiently large $n$,
\[
 \boxed{\quad\mathbb E_{P,B'}\sum_{H'\mid X'}\tau(H')^2
                 |T_{H'}-C_{H'}|\ll_q n^{-41}.\quad} \tag{A}
\]
The choice of 1000 is deliberately loose. This is a single-length assertion, valid also at the displayed equality. The absolute value comes after summing $B,H$, with the *same* fixed partner on the two sides. In particular this is not uniform convergence for each fixed $P$. There is no $q^{-\deg H'}$ factor on the partner, which is already a divisor of the sampled $X'$.

### Input for a prescribed divisor and a draft correction

I used a separate copy of the researcher's then-unfrozen conditional draft, SHA-256 `0d294107fdde8db3243a56ba0ec1a805b5de75332542e2bf5cf64c806bf27821`, for the comparison to (26)–(28). It is outside the requested manifest. Here is the argument with the needed correction, so (A) does not rely on the correctness of a moving version.

Put $p_m(Y)=q^{-m}\#\{Z\in\mathcal M_m:(Z,Y)=1\}$. For $J$ monic of degree $j\le u$, $a\le s-j$, write
\[
 N_J(P)=\mathbb E_B\sum_{H\mid X,\ \deg H=r}\mathbf1_{J\mid H}.
\]
Then
\[
 \|N_J-q^{-j}\mathbf1_{(P,J)=1}p_a(P)\|_{2,P}
 \le 2q^{-j}(s+1)^6
 \big(q^{-\min(u-j,s-u)/2}+q^{a+j-n/2}\big). \tag{B}
\]
If $(P,J)>1$ both sides inside the norm vanish. Otherwise write $P=p+JU$, $B=b+JL$ with $\deg p,\deg b<j$, $pb\equiv\varepsilon\bmod J$, and zero representatives for $J=1$. The required $B$ class costs $q^{-j}$ even at $j=u$. The free monics have degrees $S=s-j,v=u-j$. Count $A\in\mathcal M_a$ dividing
\[
 X/J=JUL+bU+pL+h,\qquad h=(pb-\varepsilon)/J .
\]
This is equivalent to the hit since $H=X/A$ and $J\mid H$. Powers shared between $A$ and $J$ are allowed. The determinant $bp-Jh=\varepsilon$ implies a unique $L\bmod A$ on $(JU+p,A)=1$, and no solutions otherwise. The complete center after summing $A$ is $p_a(P)$. The alternate map $L\mapsto -(pL+h)/(JL+b)$ where defined is injective modulo every $G\mid A$, again by the determinant.

For clarity, the rank and energy proof with these affine terms is as follows. For $|A|\mathbb E_L\mathbf1_{A\mid X/J}-\mathbf1_{(P,A)=1}$ take the residue transform in $U$. At primitive $N/G$, $G\mid A$, the coefficient is
\[
 (\mathbb E_{\mathcal M_v}-\mathbb E_{L\bmod A})
 \mathbf1_{(JL+b,A)=1}
 \mathbf e\!\left(\frac{N(pL+h)\overline{JL+b}}{G}\right).
\]
The complete mean is over all residues. Inversion at $U=T^S+U_0$ includes the factor $\mathbf e(NT^S/G)$ with $\mathbf e$ using the field trace of the $T^{-1}$ digit. At $G=1$ the phase is one. With $g=\deg G>v$, injectivity gives squared energy at most $q^{g-v}$ for the monic vector by Parseval over all numerators. The complete image masses are at most $q^{-g}$ and sum to at most one, giving norm at most one. Their difference on primitive numerators has energy $\le4q^{g-v}$.

For $g\le v$ enforce units at $G$ and expand the outside prime exclusions. Primes dividing $J$ impose no exclusion. Each squarefree product $I$ of the other excluded primes prescribes one residue class of $L$ modulo $I$, independent of $G$. Write $i=\deg I$. For $i\le v-g$ exact uniformity cancels the contribution. At $v-g<i\le v$ the monic norm is at most $q^{-i}q^{(g-v+i)/2}\le q^{g-v}$. **At $i>v$ the monic term need not vanish.** A class contains at most one such monic, giving norm $\le q^{-v+g/2}\le q^{g-v}$. The complete norm in either tail is at most $q^{-i}$ by independence and the image-mass bound. This gives energy $\le4\tau(A)^2q^{2(g-v)}$. For an explicit failure of the vanishing assertion in the first draft take $J=1$, $b=-1,p=0,h=-1$ in its general bilinear form, determinant 1, $G=1$, $v=0$, $I=A=T+2$. The monic $L=1$ always hits the forbidden class. This example concerns the general form. Even in the extracted form one can take $J=T$, $p=b=1$, $\varepsilon=1$, $v=0$, $I=A=T+1$ and $L=1$. The later draft, SHA-256 `8e7aa6a9751ff8a8e4d2d3397afa115620b3f1061fb11f8e64d0d855acf75a2c`, already includes the same repair at line 37. This error was outside BF. Neither draft was modified.

For fixed $g$, at most $q^{a-\min(g,S-g)}$ triples $(A,G,N)$ have the same first $S$ negative digits of $N/G$. In fact a competing $G'$ obeys $[T^{-1}]{}(N/G)G'w=0$ for every $w$ of degree below $S-g$. Varying its low $g$ coefficients has rank $\min(g,S-g)$ by the perfect residue pairing and primitive numerator. There is one possible numerator at most per denominator and $q^{a-g}$ multiples. The constant case is direct. After bin Cauchy with weights $q^{-a}$ the squared norm at fixed $g$ costs $q^{-\min(g,S-g)}$ times the energy summed over these divisors and averaged over $A$. The mean number of degree-$g$ divisors is one and $\mathbb E\tau(A)^3\le(a+1)^7$. Taking square roots gives exponents at most $-\min(v,S-v)/2$ for small $g$, and $-v/2$ or $g-(S+v)/2$ for larger $g$. Summing over $g$ fits $2(S+1)^6$ as in [SD (2)](../notes/dispersion.md). Multiply by $q^{-j}$ and average the squared estimate over the actual residue masses of $P\bmod J$. This proves (B). A fixed-$P$ bound was never used.

### Proof of (A)

Expand $\mathbf1_{(H,H')=1}$ by $\sum_{I\mid H,\ I\mid H'}\mu(I)$ **after** removing $D$ with $(D,H')>1$, which never contribute to either original sum. Thus $(I,D)=1$ and the combined modulus for a term is $J=DI$. Let $L_0=\lceil720\lambda\rceil$. For $i=\deg I<L_0$ we have $j=k+i<\min(u,r-n/2)-280\lambda$, $s-u>.198n$, $a+j<n/2-280\lambda<s$. By (B) the $L^2$ error is at most $4q^{-j}(s+1)^6n^{-140}$ eventually. The exact center for $J\mid H$ uses $p_{r-j}(P)$ in place of $p_a(P)$. Inclusion-exclusion gives
$\left|p_m(P)-\phi(P)/|P|\right|\le\tau(P)q^{-m}$, so the extra cost is $q^{-j-.116n+o_q(n)}$ or smaller.

For a uniform degree-$n$ monic, $\mathbb E\tau^b\le\binom{n+2^b-1}{2^b-1}$ by comparing each prime exponent to the $2^b$-fold divisor count. The law of either $X$ or $X'$ has density at most $\tau(X+\varepsilon)$ or its counterpart relative to uniform monics. Hölder and translation therefore give $\mathbb E\tau(X)^b\le(n+1)^{2^{b+1}-1}$. For each *fixed* $I,D$, take Cauchy against the partner total $\le\tau(X')^3$, of norm at most $(n+1)^{127/2}$, after extracting $\tau(D)$. Summing over all $I,D$ uses $\sum_{\deg D=k}\tau(D)=q^k(k+1)$ and $q^i q^k q^{-j}=1$. This part costs
\[
 O_q\big((n+1)^{6+127/2}L_0(k+1)n^{-140}\big)=O_q(n^{-68}).
\]
In particular there was no maximum over $P$-dependent moduli inside (B).

For $i\ge L_0$, sum the $D$ weights first, bounded by $\tau(H)^2$. At each $I\mid X'$ the absolute hits cost at most $\mathbb E_B\tau(X)^3\mathbf1_{I\mid X}$. Given $P,B'$, the divisibility probability is $\le q^{-\min(i,u)}\le n^{-720}$ for large $n$. Conditional Cauchy and then ordinary Cauchy bound the entire hit tail by
\[
 n^{-360}\mathbb E_{P,B'}\tau(X')^4(\mathbb E_B\tau(X)^6)^{1/2}
 \le n^{-360}(n+1)^{(511+127)/2}=O(n^{-41}).
\]
For the uniform center use $H=IH_0$ to bound the cost at $I$ by $q^{-i}\tau(I)^2(r+1)^3$ (zero at $i>r$). The partner, all its divisors $I$ and $\tau(I)^2$ cost at most $\tau(X')^6$. The resulting $O(n^{-720+3+127})$ suffices. This proves (A) with explicit polynomial losses, avoiding any subexponential loss against a logarithmic gap.

## 2. The two-factor consequence and its size

Take ordered marks $Y,Z$ of degrees $i,j$ with $i+j=k$, and
\[
 b_D=\sum_{YZ=D,\ \deg Y=i,\ \deg Z=j}\xi_Y(P,B',H')\,\mu(Z),\qquad |\xi_Y|\le 1.
\]
In particular $\xi_Y=\mu(Y)$ is allowed. There is no restriction $(Y,Z)=1$ or $(YZ,H/(YZ))=1$. The center is exactly
\[
 q^{-k}p_{r-k}(PH')
 \left(\sum_{Y\in\mathcal M_i,\ (Y,PH')=1}\xi_Y\right)
 \left(\sum_{Z\in\mathcal M_j,\ (Z,PH')=1}\mu(Z)\right). \tag{C}
\]
Indeed write $H=YZC$ and test the three factors against $PH'$ independently. The signed sum is the degree-$j$ coefficient of $(1-qx)\prod_{\pi\mid PH'}(1-x^{\deg\pi})^{-1}$, of size $q^{o_q(n)}$ uniformly. There are $o_q(n)$ distinct primes in a polynomial of degree at most $2n$ by splitting at a growing degree below $\log_q(n)/2$. Stars and bars bounds the possible exponents of total sum at most $n$ by $q^{o_q(n)}$. Consequently (C) costs $q^{-j+o_q(n)}$. A coefficient depending arbitrarily on **both** marks still permits (A), but need not give this signed saving.

In BF (22) with exact gcd one, $r,s\in I_n=(.599n,.864n)\cap\mathbb Z$ and $U_r=\lfloor(r-.501n)/2\rfloor$. Both marked lengths in $R_r$ are $>U_r$, hence $>.049n$. Remove the entire subrange
\[
 i,j>U_r,\qquad i+j\le \min(u,r-n/2)-1000\log_q n \tag{D}
\]
in the coprime correlation, even against the actual second weight $\mu$ or $R$, or a bounded multiple of either. The cost is $O_{q,f}(n^{-41})$ per $r,s,i,j$, since the partner's absolute weight on each divisor is at most a fixed multiple of $\tau(H')^2$, and all partner lengths were included. The sum over $r,s,i,j$ costs $O_{q,f}(n^{-37})$. The same proof applies to the second side, with the first restricted to the remaining ordered terms since their absolute weight is still $\le\tau^2$. This is an unconditional averaged estimate before discarding signs in the selected marks. It concerns the $D_{\rm gcd}=1$ term, without a fixed $p_0$ after extraction in another gcd class.

At $(r,s)=(.68,.72)n$ and multiples of 25 the minimum in (D) is $.18n$. The allowed totals start at $2\lfloor.0895n\rfloor+2$ and end at $\lfloor.18n-1000\lambda\rfloor$. This can be empty for very large finite $n$. Asymptotically its width is $.001n-1000\lambda+O(1)$. When $u\le r-.501n$, (D) is empty. Outside (D), neither holding the partner fixed nor calling both marks short gives the required estimate. In (B) the modulus uses their **sum**. The marks $.10n,.10n$ at the sample lengths each fit the one-factor test, but together give exponent $+.02n$. The entire cofactor of degree $r-i-j$ cannot be treated as an independent sign. If $i+j$ reaches $u$ the $u-j$ saving in (B), with $j$ there denoting the total, disappears too.

For the actual fixed $\mu,\mu$ marks there is an overlap with changing the low convolution cutoff. A fixed rectangle with total maximum below $r-n/2$ by a linear margin can already be handled by BF's dispersion plus a mask argument when its coefficients are independent of $P,B'$. The extra features of (A) are the partner-dependent coefficients, absolute discrepancies after conditional averaging, and the explicit logarithmic slack for those coefficients. This does not cure parity in the bulk.

## 3. Exact failure of a pointwise substitution with the same partner

There are infinitely many examples **in the requested field**, with a common $P$ and either a common prime or a common two-prime partner. Work over $\mathbb F_9=\mathbb F_3[\iota]/(\iota^2+1)\subset\mathbb F_{729}$, encoding $a+b\iota$ as $a+3b$ for $0\le a,b<3$. Strings of coefficients start with the constant. Take $P_0=46761$. In each row $B_0P_0-1=A_0 H_0$. The last column lists the monic factors of $H_0$.

| Role | $B_0$ | $A_0$ | Factors |
|---|---|---|---|
| first, prime | 011 | 881 | 56421 |
| first, two distinct | 161 | 271 | 511 and 771 |
| first, square | 041 | 611 | 401 twice |
| fixed second, prime | 071 | 451 | 73421 |
| alternative fixed second, two distinct | 721 | 331 | 521 and 731 |

The finite base certificate is verified by [tower.py](../checks/late/tower.py) and its output. Multiply the two sides in each row. Trial division by the nine monic linear and, for quartics, the 81 monic quadratic polynomials suffices to check that $P_0$ and all listed marked factors are irreducible. Each has constant in the nonsquares $\{4,5,7,8\}$. Here is why the examples extend to infinitely many degrees. Each degree 2 or 4 is coprime to the extension degree 3, so Frobenius cubed has the same orbit size. A nonsquare in the smaller field stays nonsquare in the odd extension. For any of these monic irreducibles $h$ of even degree, a root $\alpha$ has norm $h(0)$ to the ground field. It cannot be a square since its norm is a nonsquare. Thus a square root of $\alpha$ generates a quadratic extension over the field of $\alpha$, so $h(T^2)$ is irreducible by its degree. Its constant is unchanged and the argument iterates.

For $m=2^b$, $b\ge0$, substitute $T^m$ for $T$ everywhere. This preserves all polynomial identities with $n=6m,\ r=s=r'=4m,\ u=2m$, and the marked prime degrees become $4m$ or $2m$. The two factorizations are exactly coprime on their marked divisors since the prime lists are disjoint. $P$ is even irreducible. Fix the other row including its $B',A',H'$ and any marking of $H'$. The first three rows give exactly the same set of divisors of $H$ through **every degree below $2m$**, namely $\{1\}$. In particular this includes the whole short range in (D), even up through $r-n/2=m$. The values are

| First $H$ | $\mu$ | $M_r$ | $R_r$ |
|---|---:|---:|---:|
| prime | −1 | −1 | 0 |
| distinct pair | 1 | −1 | 2 |
| square | 0 | −1 | 1 |

Any function of $P$, the fixed partner and that short-divisor data must err by at least 1 on one of the prime and distinct-pair rows, for either $\mu$ or $R_r$. This is a pointwise obstruction even on squarefrees. The distinct-pair and square values count ordered factorizations with multiplicity. It is for unsieved (22). No assertion is made that the small complementary factors obey additional roughness tests. A single family of hits does not control their normalized signed average.

## 4. A positive two-prime slice inside the remaining coprime sum

For $r\le s$ in the BF smooth interval, let $\mathcal T_r$ consist of $H=\pi\pi'$ with primes of degrees $i,r-i$ and $.40r\le i\le .45r$. They are automatically distinct, both degrees exceed $U_r$, and the only ordered pairs of long factors are the two prime orders. Thus $R_r(H)=2$ and $\mu(H)=1$. None of them fall in (D). Define $W(P)=\mathbb E_B\sum_{H\in\mathcal T_r}\mathbf1_{H\mid X}$. Uniformity of $P\bmod H$ gives
\[
 \mathbb E W=q^{-r}\sum_{H\in\mathcal T_r} p_u(H)
 \ge (1-2q^{-.40r})q^{-r}\sum_{.40r\le i\le .45r}\pi_i\pi_{r-i}
 \gg_q 1/r.
\]
Here $\pi_d$ counts monic primes. The elementary identity $\sum_{h\mid d}h\pi_h=q^d$ gives $\pi_d\ge q^d/(2d)$ eventually. There are at least $.04r$ integers in the interval eventually and $i(r-i)\le r^2/4$, giving the lower bound $.04(1-2q^{-.40r})/r$. The probability of a forced prime dividing $B$ is zero if too long and otherwise its inverse norm. Given $P,B$, a common prime of two hits divides $X$. For any such prime of degree $\ge .40r$, the probability it divides $X'$ is at most $q^{-\min(.40r,u)}$. Counting the primes and all hit divisors by uniform subexponential divisor bounds proves
\[
 \mathbb E_{P,B,B'}\!\sum_{\substack{H,H'\in\mathcal T_r,\ H\mid X,\ H'\mid X'\\(H,H')=1}}
 R_r(H)R_r(H')=4\,\mathbb E W^2+O_q(q^{-\min(.40r,u)+o_q(n)})
 \gg_q r^{-2}.
\]
The same lower order holds for the $\mu,\mu$ slice with factor 1. This is an uncentered statement at one marked length, without $f_r^2$. For $f_r$ bounded away from zero that factor does not change the order. In particular termwise absolute majorization across such sectors fails badly even after the prime compensation. This gives **no lower bound on the full signed (22)** or the scalar. Signed cross terms can cancel this positive slice.

## 5. A repair for squarefree restrictions, and conditioning after extraction

The pointwise equality $\mu=M+R$ in BF includes nonsquarefree inputs. It would be false to keep $M$ and silently replace just $R$ by $\mu^2R$. However, in the *averaged signed applications* a separate estimate permits working with
\[
 M^\flat(H)=\mu(H)^2 M(H),\qquad R^\flat(H)=\mu(H)^2R(H),
 \qquad \mu=M^\flat+R^\flat
\]
pointwise. Here and below the subscript is the degree of the argument. The incidence of a repeated small prime need not itself be negligible.

**Uncentered claim.** BF (23) is valid with $M^\flat$ and the same $O_q(q^{-.00008n})$ bound for its full scalar. All BF hypotheses are retained, including a common subexponential envelope for the other weights, independent of the sampled $B$. The mask can even be any function of the gcd with absolute value at most 1 depending also on $P,B',H'$.

To prove this, insert $\sum_{J^2\mid H}\mu(J)$, first truncating to $\deg J\le .0001n$. A discarded incidence implies $J^2\mid X$ for some longer $J$. Under uniform degree-$n$ monics the probability is bounded by $\sum_{j>.0001n}q^{-j}$, counting $q^j$ possible $J$ and using $q^{-2j}$ only when $2j\le n$. The law of $X$ and all absolute weights, divisor sums and the partner at given $P,B,B'$ cost $q^{o_q(n)}$ uniformly. Thus the discarded expectation is $q^{-.0001n+o_q(n)}$. This argument is for the **large square divisors**, before expanding the gcd mask.

For the retained $J$, expand the gcd mask in divisors $D$ with coefficients bounded by $\tau(D)$. For $\deg D\le.0001n$ put $V=[D,J^2]$ of degree at most $.0003n$. The proof of BF (24) works with $V$ throughout. Indeed $2U_r+\deg V\le r-.5007n$, within (14), and the two telescoping sums still save $q^{-U_r+\deg V+o_q(n)}$ each. This gives $q^{-.0004n}$ in norm for each fixed $D,J$. The $O_q(q^{.0002n})$ choices leave slack. Freeze the indices in this order, moving the bounded partner-dependent gcd coefficients to the second factor in Cauchy. For larger $D$, fix $P,B',H'$. Only $D\mid H'$ can occur, with at most $\tau(H')$ choices. The first hit requires $D\mid X$ at conditional cost $\le q^{-\min(\deg D,u)}$, and all retained square incidences already divide $H$. This proves the claim. For the version with the opposite side carrying $M^\flat$, the mask may analogously use the other partner. For replacement of both sides it suffices that the mask depend on $P$ and the gcd.

In particular, in BF (22) use the same $D,p_0$ notation as there. For a prescribed $D,p_0$ of degree $c< u$ with $c<s$, the raw expectation at fixed $s$ with exact gcd $D$ and $P\equiv p_0\bmod D$ is **exactly** $q^{-3c}\mathcal J_s(w;D,p_0)$. The residue indicator may be placed in the partner weight on either application of (23). Thus for $c\le C\log_q n$ with $C$ fixed,
\[
 \mathcal J_s(\mu;D,p_0)=\mathcal J_s(R;D,p_0)+O_{q,f,C}(q^{-.00007n})
 =\mathcal J_s(R^\flat;D,p_0)+O_{q,f,C}(q^{-.00007n}).
\]
Apply the two one-sided estimates separately and pay $O(n^2 q^{3c})$. This strengthens the scope of the model comparison at BF line 244. The bound is on the *difference*. No smallness of either conditional correlation follows. In the squarefree version $D$ nonsquarefree gives zero on both sides, and on squarefree $D$ the residual factors $K,K'$ must also be prime to $D$ on support. These extra restrictions must not be imposed on the unrestricted $R$ calculation.

**Centered claim.** BF (25) likewise permits $R^\flat$ on both sides, still with every fixed inverse-power saving in A and $O_q(q^{-.00005n})$ in B. Start with $M^\flat$ extended to all inputs in (16). Discard $\deg J_0>.0001n$ in $\sum_{J_0^2\mid H}\mu(J_0)$ before the other expansions. On the hit use the preceding tail with the density $\le q^e\tau(X+\varepsilon)$, $q^e\le n^{60}$, on the center use uniform $H$. The other side's pointwise absolute sum is subexponential and the cost in the scalar remains $q^{-.0001n+o_q(n)}$. The retained square sum costs at most $\tau(H)$ for all the existing tails. For choice A the omitted selector on the hit is bounded by $\tau(X)^7\mathbf1_{\rm bad}(X)$, so replace moment 48 by 56 in BF line 84 and use the polynomial partner norm. For the small common divisor step the extra degree beyond $2U_t$ is at most
\[
 (.0002+.0001+.000001+.0001)n=.000401n<.0005n .
\]
The additional divisor index can be grouped inside the lcm coefficient since $J_0$ divides that lcm. The large common divisor proof is unchanged, with the extra divisor count absorbed. This proves the stated signed comparison for the high centered range. Apply any squarefree-modulus progression step to the original weight first. This proof does not say that a separated nonsquarefree contribution vanishes identically.

## 6. What a signed comparison would still require

For the uncentered formulation one may keep the full degree sum and define
\[
 F_s(P)=\mathbb E_B h_{\rm bal}(BP-1),\qquad
 c_s(P)=\sum_{r\in I_n} f_r q^{-r}\sum_{\deg H=r,\ (H,P)=1}R_r(H).
\]
The center is exponentially small uniformly, by the signed generating function for $\mu$ and the telescoping center of $M$ in BF (20). The weaker signed target $n^2\sum_s f_s\mathbb E_P\mu(P)(F_s-c_s)=o(1)$ suffices by BF (21). It is logically different from a mean of absolute conditional discrepancies against arbitrary other-side weights. A uniform $o(n^{-3})$ signed estimate on the inner mean at each $s$ suffices. Squaring before using the longer sign instead asks for $\sum_s\|F_s\|_2^2=o(n^{-5})$. Neither follows from (A). The full $R$ may have $i+j=r$ and $H$ itself cannot be treated as an observed short divisor in (A).

For the rough signed comparison in [frozen base (10a)](../notes/frozen-base.md) the required scalar is different again. For fixed small $\delta>0$, $z=\lceil\delta n\rceil$, $R_z$ excludes primes of degree below $z$, $r_m=\mathbb E_m R_z$, $u_m=\mathbb E_m\mu R_z$. In every fixed rational half-open rectangle in the smooth support one wants
\[
 n^2\sum_{j,k\ \mathrm{in\ rectangle}}
 \left[\mathbb E_n R_z(X)R_z(X+1)b_j(X)b_k(X+1)
 -S r_{n-j}r_{n-k}u_j u_k\right]=o_{q,\delta,\mathrm{rectangle}}(1),
\]
where $b_j$ is the degree-$j$ Möbius divisor sum and $S$ the singular series. This is sufficient along a sequence $\delta\downarrow0$, taking $n\to\infty$ first. The factorized comparison costs $O_q(\delta^{-2}/(\lfloor .5/\delta\rfloor!)^2)$ in the normalized limsup by the base. It is an unproved prediction for the two translated signs. If approximating the smooth filter by steps, take the mesh to zero for each fixed $\delta$ using the $O_q(z^{-4})$ block bound, before letting $\delta$ decrease. Conditioning on the partner can test an adaptive short piece with an elementary center, but it neither gives this comparison nor permits replacing the two actual signs by independent signs. Conversely a signed comparison need not control each conditional test. The polynomial savings in (A) are for the specified unsieved products and coprime mask, without importing extra rough flags on $A,B$ or removing either equation.
