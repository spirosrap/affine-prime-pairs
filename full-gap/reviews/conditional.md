> **Informal audit or independent derivation · no formal certification.** [Scope and assumptions](../README.md) · [Original hashes and edits](../SOURCES.tsv) · [Reproduction](../CHECKS.md). Line numbers and digest references refer to the original records.

# Independent audit of the corrected conditional-divisor proof

16 December 2026. The object of review is [conditional.md](../notes/conditional.md) (CD), SHA-256 `c97f3efa4d88a9a34fa9b8b6cbc1a143e0f9e021718970b6f7da88aeb5fb9e21`, identified by the 17-entry manifest `14bdea1ba5f37492111ce53166668c1c2571b85ed53444aa56b51ff8eaa2e0ba`. All line numbers refer to the saved copy.

**Verdict.** The single surviving representative in a short class repairs the false assertion in the archived proof. I obtain (26) with its displayed coefficient, (27)–(28) under the stated restrictions, the adaptive obstruction, and the exact compensation (30) with the indicated sign. Equation (31) agrees with my earlier proof. I found no step here that bounds the remaining long-factor correlation. None of (26)–(31) uses a new hypothesis on prime-pair cancellation.

## 1. Bilinear dispersion, CD lines 7–39

Let $q=729$, $V_t=\{x:\deg x<t\}$, $\mathcal M_t=T^t+V_t$, $|A|=q^{\deg A}$. In $V_0$ use zero, in $\mathcal M_0$ use 1. Uniform expectations have the indicated space's full cardinality as denominator. Take nonnegative integers $v<S,\ a\le S$. For each $A\in\mathcal M_a$ let $d,b,c,h$ be polynomials, $\Delta=bc-dh\in\mathbb F_q^\times$, and $|w_A|\le W$. They may depend on $A$, independently of the variables $U,L$. Write
\[
 \Phi=dUL+bU+cL+h,\qquad
 Y_A=|A|\mathbb E_{L\in\mathcal M_v}\mathbf1_{A\mid\Phi}
          -\mathbf1_{(dU+c,A)=1}.
\]
The claim (26) is
\[
 \left\|\sum_{A\in\mathcal M_a}q^{-a}w_A Y_A\right\|_{2,U\in\mathcal M_S}
 \le 2W(S+1)^6\left(q^{-\min(v,S-v)/2}+q^{a-(S+v)/2}\right).
\]
This is a weighted sum over the moduli. It does not assert a comparable unscaled error at any single modulus.

**Local map.** The identities $b(dU+c)-d(bU+h)=\Delta$ and $c(dL+b)-d(cL+h)=\Delta$ imply that nonunits of the corresponding slope have no solutions at the offending prime. Units give one class even over powers. Thus averaging over all $L\bmod A$ produces the subtracted indicator after multiplying by $|A|$. This proves $Y_A=0$ for $a\le v$, including equality and the trivial ring $A=1$. For $d=0$, $b,c$ are nonzero constants. If a prime divides $d$, it cannot divide $b$ or $c$. No invertibility of $d$ was used. On the unit domain the map $L\mapsto -(cL+h)/(dL+b)$ is injective modulo every $G\mid A$ because cross multiplication gives $\Delta(L-L')\equiv0\bmod G$. Only a unit determinant, not a field quotient, is needed. For instance dropping nondegeneracy and taking all coefficients zero would give an entirely different center.

**Transform and phase.** Put $\mathbf e(x)=\exp(2\pi i\,\operatorname{Tr}_{q/3}([T^{-1}]x)/3)$. Use negative characters in the normalized forward transform in $U\bmod A$. For a reduced fraction $N/G$ the coefficient before the monic translate is
\[
 \left(\mathbb E_{\mathcal M_v}-\mathbb E_{L\bmod A}\right)
 \mathbf1_{(dL+b,A)=1}
 \mathbf e\big(N(cL+h)\overline{dL+b}/G\big).
\]
The plus sign comes from the negative root and forward sign. The factor $q^{-a}$ of the forward transform cancels $|A|$ in the hit. No extra factor $\phi(A)^{-1}$ belongs here. In inversion put $U=T^S+p$, retaining both $\mathbf e(NT^S/G)$ and $\mathbf e(Np/G)$. The outer $q^{-a}$ weight in (26) remains. At $G=1$ there is one constant frequency and its coefficient can be nonzero. The trace pairing is perfect when testing against all scalars. In characteristic three the trace of 1 from this field is zero, so a test against 1 alone would be insufficient.

**Energy for $j=\deg G>v$.** For an image measure with point masses $m_z$ on residues mod $G$, summing squared absolute Fourier values over all $N\bmod G$ gives $q^j\sum_z m_z^2$. Its total mass here is at most one. The monic map has maximum mass $q^{-v}$ by degree and injectivity. The complete map has maximum mass $q^{-j}$ by lifting. Hence the difference restricted to primitive numerators has norm at most $q^{(j-v)/2}+1$, squared at most $4q^{j-v}$. There is no independence assumption between numerator bins.

**Energy for $j\le v$.** Keep the condition at primes of $G$. At remaining primes of $A$ not dividing $d$ a single class of $L$ is forbidden. Inclusion-exclusion uses squarefree $J$ with $(J,G)=1$, $l=\deg J$. The selected residue may be nonzero. These are exactly the following three ranges.

| Range | Bound for the selected term before its inclusion-exclusion sign |
|---|---|
| $l\le v-j$ | Exact equality of monic and complete vectors by joint residue uniformity, also at equality. |
| $v-j<l\le v$ | Monic norm $\le q^{-l}q^{(j-v+l)/2}\le q^{j-v}$ because the remaining monic has degree $v-l<j$ and the map is injective. |
| $l>v$ | There is at most one possible monic. Its mass $\le q^{-v}$ gives norm $\le q^{-v+j/2}\le q^{j-v}$ against all $q^j$ characters. |

In the latter two rows the complete vector has norm $\le q^{-l}$ by independent residue classes mod $J,G$ and image masses bounded by $q^{-l-j}$. This is at most $q^{j-v}$. Summing over at most $\tau(A)$ choices proves energy $\le4\tau(A)^2q^{2(j-v)}$. At $j=0$ the middle interval is empty. At $j=v$ only $l=0$ is automatically canceled. These include $v=0$.

**Bins.** Equality on the free part $p\in V_S$ is equality of the first $S$ negative digits, by the trace pairing. Fix one bin representative $N/G$ and another monic $G'$ of degree $j$. Necessarily $[T^{-1}]((N/G)G'w)=0$ for all $w\in V_{S-j}$ since $G'w\in V_S$ and the competing fraction gives a polynomial. The pairing $(x,y)\mapsto[T^{-1}]{}(xy/G)$ on residues is nondegenerate. A nonzero remainder of degree $h$ pairs nontrivially with $T^{j-1-h}$. Multiplication by primitive $N$ preserves rank. Varying the low coefficients of $G'$ thus has rank $\min(j,S-j)$. There is at most one numerator per denominator since $S\ge j$. Counting the $q^{a-j}$ multiples gives at most $q^{a-\min(j,S-j)}$ triples per bin. At $j=0$ simply count all moduli, and at $j=S$ there is no rank saving. Repeated factors cause no change.

**Summation.** First apply bin Cauchy and normalized Parseval at fixed $j$. The two outer weights $q^{-2a}$ and the row bound leave $q^{-a-\min(j,S-j)}$. Thus the cost is $W^2q^{-\min(j,S-j)}$ times energy summed over degree-$j$ divisors and averaged over $A$. The average divisor count at fixed degree is exactly one. In the small range $\mathbb E\tau(A)^3\le\binom{a+7}7\le(a+1)^7$ follows from $(h+1)^3\le\binom{h+7}7$ on prime powers. After taking roots, the exponent $j-v-\min(j,S-j)/2$ increases up to $j=v$ or earlier termination. For $j>v$ it is $-v/2$ through $S/2$, then $j-(S+v)/2$. The former small maximum is $\le-\min(v,S-v)/2$. Sum at most $S+1$ terms by triangle, with common factor $\le2W(S+1)^{9/2}$, within (26). This checks the constant and both signs in the exponents. At $2a=S+v$ the second term is one. The stated bound has no decay there or when $v=0$. A sharper summation appears in [the addendum](logarithmic-window.md).

## 2. The archived failure and its correction

The archived proof at line 37 set the monic part above $v$ to zero. That statement is false. The original [SD estimate](../notes/dispersion.md) tested the zero class $J\mid L$ on monics and was correct there. In CD the test is $J\mid dL+b$. The repair is the third row above.

* At $j=v=0$, $d=1,b=-1,c=0,h=-1,A=J=T-1$, the forbidden class of $L=1$ has monic mass 1, complete mass $1/q$. The archived shortcut predicts zero monic mass. The selected difference is $1-1/q$ before the negative inclusion-exclusion sign. The full constant coefficient here is $-(1-1/q)$, since the empty-set selected difference is zero. The supplied F3 kernel example uses $h=+1$ instead of $-1$. That flips the determinant from $1$ to $-1$ and changes the affine numerator. It does not change this denominator or the test. At $D=T,p_0=b_0=1,\varepsilon=1$ the extracted form instead has $d=T,b=c=1,h=0$ and $J=T+1$ for $L=1$.
* With those extracted coefficients and $v=1$, $J=T^2+1$, the monic $T$ contributes $q^{-1}$ instead of zero, complete mass $q^{-2}$. Over 729 the quadratic splits into distinct factors because $4\mid728$. It is squarefree, which suffices. Over 3 it is irreducible. The suite also uses the different affine denominator $L-T$, producing the same selected class. The condition $l>v$ determines at most one monic, without forcing existence.
* A new nonconstant-frequency check takes $G=T,\ J=T^2+1,\ A=GJ$ in the extracted form over 3, $j=v=1$. At $L=T$ the denominator is a unit at $G$, zero mod $J$. The monic selected mass is $1/3$ and the complete mass $1/9$. Squared energies over all three numerators are $1/3$ and $1/81$, respectively. The monic norm attains $q^{-v+j/2}$. See independent run. For example one can take $S=4$ so that $a=3\le S$. This is an algebraic test of the term in (26).

The failed and corrected drafts differ at line 37 in their common first 123 lines. The release preserves the corrected version.

## 3. Prescribed divisor, adaptive weights and boundary tests, lines 41–123

Take $.599n<r,s<.884n$ in either order, $u=n-s,a=n-r,\varepsilon=\pm1$, $D\in\mathcal M_k$, $0\le k\le u$, $a\le s-k$. Define
\[
 N_D(P)=\mathbb E_{B\in\mathcal M_u}\sum_{H\mid BP-\varepsilon,\ \deg H=r}\mathbf1_{D\mid H},
 \qquad p_m(P)=q^{-m}\#\{A\in\mathcal M_m:(A,P)=1\}.
\]
If $(P,D)>1$ there is no hit. Otherwise fix $P=p_0+DU$ with $p_0$ a unit representative. Every hit has $B=b_0+DL$, $b_0=\varepsilon/p_0\bmod D$. Use zero representatives at $D=1$. Conditional on $p_0$, $U$ is uniform in degree $S=s-k$. The $B$ class costs $q^{-k}$ independently, with $L$ uniform of degree $v=u-k$, including $L=1$ at equality. The quotient
\[
 (BP-\varepsilon)/D=DUL+b_0 U+p_0 L+(p_0 b_0-\varepsilon)/D
\]
has determinant $\varepsilon$. Each selected $H$ corresponds to exactly one divisor $A$ of this quotient of degree $a$, since $AH=BP-\varepsilon$. There is no $(A,D)=1$ condition. The complete class count for each $A$ is $\mathbf1_{(P,A)=1}/|A|$, even if some coefficients are nonunits. Apply (26) with weights 1, then average squared bounds with the actual class masses of $P$, including zeros on nonunits. This gives
\[
 \|N_D-q^{-k}\mathbf1_{(P,D)=1}p_a(P)\|_{2,P}
 \le 2q^{-k}(s+1)^6\left(q^{-\min(u-k,s-u)/2}+q^{a+k-n/2}\right). \tag{27}
\]
This is an estimate **per fixed divisor**, with its own probability factor. The distribution of $P$ within a class is used, so this is not a pointwise assertion at fixed $P$.

Now fix $\eta>0$ and $k\le\min(u,r-n/2)-\eta n$, $k\ge0$. The input $a\le s-k$ follows since $a+k\le n/2-\eta n<s$. Also $s-u>.198n$, $u-k\ge\eta n$. For any $\mathcal W$ independent of $B$ conditional on $P$, and coefficients $|b_D(P,\mathcal W)|\le W$, the absolute discrepancy is pointwise bounded by $W$ times the sum of the absolute per-$D$ discrepancies in (27). Apply Minkowski to the fixed indices, using $\#\mathcal M_k=q^k$, to obtain exactly (28). The common envelope $W=q^{o_q(n)}$ is absorbed for each fixed $\eta$ as $n\to\infty$. No choice after viewing the sampled $B$ is permitted. The sum of absolute discrepancies in this argument is taken **after averaging $B$** for each $D$. Inserting absolute values inside that average would change the theorem.

The degree-$r$ uniform center uses $p_{r-k}(P)$ by $H=DI$. Inclusion-exclusion on $P$ shows the cost of the substitution is at most $2W\tau(P)q^{-\min(a,r-k)}$, uniformly exponentially small for a subexponential cap in the stated box. Equality of the finite values is not required. At $(r,s)=(.68,.72)n$ the second exponent reaches zero at $k=.18n$. This is a limitation of the proof. At $k=u$ the first exponent is zero. Neither boundary is inside a fixed positive slack estimate.

**Adaptive negative tests.** For $u<k\le\min(r,s)$, set $b_D(P)$ to 1 only on units $P$ with no monic $B$ of degree $u$ in the inverse class. The hit vanishes. Before the latter exclusion the center is $p_a(P)p_k(P)$, of mean at least $1-2/(q-1)$ by the union bound on common primes. The deleted fraction in mean is at most $q^{u-k}$ by fixing $D,B$, using $k\le s$. Thus (29) holds for either center and in $L^2$, with lower bound $264263/265356$ at $q=729,k\ge u+1$. Both scaled length examples satisfy the box and have slack $m/2,3m$ respectively at the other boundary. The F729 enumeration has 530,712 unit quadratics at each of $P=T^4,T^6$. It correctly counts degree-one monic inverses, respectively 727 and 889. For $T^s=p+vT\bmod(T^2+iT+j)$ the test for $T+b$ is $p-iv+bv=0,\ bp-jv=1$. When $v=0$ it is impossible as $p\ne0$. The observations give centers $385829080/387420489$ and $385711144/387420489$ with zero weighted hits. Here $k=2>u=1$. Even the second case's positive other margin $1/2$ cannot repair this violated hypothesis.

At $k=u-m$ for fixed $m\ge0$ use the stated finite primorial condition on $P$. Conditional uniformity up to the remaining degree $s-d_0$ bounds the expected large-prime reciprocal sum by $\sum_{j>L}q^{-j}/j+s q^{-(s-d_0)}$. First fix $L$ sufficiently large for $m,q$, then let $n$ be large. With probability at least $q^{-d_0}/2$, the forced prime of degree $m+1$ and the bounded remaining sum give $1-q^{-m}/2<p_a(P)\le1-q^{-m-1}$, $p_k(P)>1/2$. The first inequality also works for $p_{r-k}$ eventually. The scaled center $q^m p_a(P)$ is between $q^m-1/2$ and $q^m-1/q$ while $q^uN_D(P)$ is integral. Summing the unit discrepancies gives at least $q^{-m-1}/2$ there. The ability to select each sign using $P,D$ is essential. The [logarithmic addendum](logarithmic-window.md) extends an adaptive obstruction to some growing $m$, and improves the sufficient margins separately. None of these adversarial weights represents the Möbius sign.

## 4. Exact compensation and independent arithmetic, lines 125–149

For $X=BP-\varepsilon,\ X'=B'P-\varepsilon$ take $P,B,B'$ independent uniform at the specified lengths. Fix $P,B',H'$ with $H'\mid X'$ and let $W(H)=\sum_{D\mid H,\deg D=k}b_D(P,B',H')$, $|b_D|\le\tau(D)$, $k\le r$. Denote by $T$ the average over $B$ of the $W$-weighted hits $H\mid X$ of degree $r$ coprime to $H'$. Write $C$ for $q^{-r}\sum_{H\in\mathcal M_r,(H,PH')=1}W(H)$.

First remove $D$ sharing any prime with $H'$. For each remaining $D$, putting $H=DH_1$ reduces coprimality to $(H_1,H')=1$. Expand it by $I\mid H'$ with $\mu(I)$, testing $I\mid H_1$. Thus $J=DI$ with $j=k+\deg I\le r$. All monic $I$ occur, with nonsquarefrees killed by $\mu(I)$. There is no condition of squarefreeness on $D,H,H'$ or $(H_1,D)=1$. Set $m_J=q^{-j}\mathbf1_{(P,J)=1}$, and use these same limits in each sum below. Direct counting gives
\[
 T=\sum b_D\mu(I)N_J,\qquad
 C=\sum b_D\mu(I)m_Jp_{r-j}(P)
 =q^{-k}p_{r-k}(PH')\sum_{(D,PH')=1,\ \deg D=k}b_D.
\]
The switch on $J$ has auxiliary center $C_{\rm sw}=\sum b_D\mu(I)m_Jp_a(P)$. Therefore
\[
 T-C=(T-C_{\rm sw})+
 \underbrace{\sum b_D\mu(I)m_J(p_a(P)-p_{r-j}(P))}_{C_{\rm sw}-C}. \tag{30}
\]
The sign is positive for switched minus uniform. This is an identity for all the indicated lengths, even if (27) is unavailable for some $J$. For truncated $I$ use matching ranges on both sides. The second expression for $C$ with $PH'$ uses the full $I$ sum. For large $I$ bound the original hit and center, without assuming $j\le u$.

For the [28 rows independently reproduced](../checks/research/partners.tsv) I used integer polynomial encoding, a complementary-divisor hit enumeration and a direct count of the monic $H=DC$ center via each remaining monic $C$. This is distinct from the supplied tuple implementation. The researcher's grid reused my earlier marked test, so the two executions are a cross-check of arithmetic on the same inputs. There are six and four unequal centers, respectively. The marks have lengths 1 and 2 and weight $(-1)^{\mathrm{num}(Y)+\mathrm{num}(P)+\mathrm{num}(B')+\mathrm{num}(H')}\mu(Z)$ on $D=YZ$.

| $n,s,r$ | $P,B',H'$ in constant-first code | $T$ | $C$ | $C_{\rm sw}$ | $T-C_{\rm sw}$ | $C_{\rm sw}-C$ | $T-C$ |
|---|---|---:|---:|---:|---:|---:|---:|
| 11,7,9 | 01000001, 01001, 1112011221 | $-1/81$ | $-64/2187$ | $-20/729$ | $11/729$ | $4/2187$ | $37/2187$ |
| 10,7,8 | 22000001, 0001, 220022011 | $1/27$ | $286/6561$ | $32/729$ | $-5/729$ | $2/6561$ | $-43/6561$ |

The [individual correction terms](../checks/late/correction-terms.tsv) check the sign independently. For the first example $D=2101,2021$ each have coefficient $-1$, the contributing $I$ are 1 and 21, and $p_a-p_{r-j}=5/9-16/27=-1/27$. The correction is $2(1/729-1/2187)=4/2187$. In the second example the six $I=1$ terms have signs $+,+,-,-,+,+$ in file order and magnitude $1/6561$ from $(8/9-215/243)/27$. The $I=11$ terms have zero density difference. The correction is $2/6561$. In both cases direct and switched **hits** agree exactly. In the second grid $k=u=3$ and the other threshold also has equality. Neither small grid tests the asymptotic saving asserted with logarithmic slack.

## 5. Averaged comparison, new linear-slack form and limitations

**Equation (31), lines 151–157.** This is the same estimate as (A) in my [earlier note](two-marks.md). It reuses that calculation, which is why the following check keeps track of the dependencies. With $\lambda=\log_q n$, $k\le\min(u,r-n/2)-1000\lambda$ and $k\ge0$, the estimate is
\[
 \mathbb E_{P,B'}\sum_{H'\mid X'}\tau(H')^2 |T-C|\ll_q n^{-41}.
\]
For $i=\deg I<\lceil720\lambda\rceil$, $i<720\lambda$ even at integer cutoff. Thus $j=k+i<\min(u,r-n/2)-280\lambda$ and $a+j<n/2-280\lambda<s$. The first term of (27) saves $n^{-140}$ and the second $n^{-280}$ before its prefactor. Replacing the switched center costs at most $q^{-j-.116n+o_q(n)}$ since $r-j\ge n/2$. The absolute partner weight at given $D,I$ after removing $\tau(D)$ is at most $\tau(X')^3$. The output distribution relative to uniform degree $n$ monics is $\tau_u(X'+\varepsilon)$ counting degree-$u$ divisors, with mean one. For $b\ge1$ integral, Hölder with exponents $(b+1)/b,b+1$, translation and the uniform divisor moment give
\[
 \mathbb E_{P,B'}\tau(X')^b\le \mathbb E_{\mathcal M_n}\tau^{b+1}
 \le (n+1)^{2^{b+1}-1}.
\]
So the partner norm is $\le(n+1)^{127/2}$. After Cauchy at fixed $D,I$, the factors $q^k(k+1)q^i$ cancel the $q^{-j}$ except for $k+1$. The total cost is $O_q((n+1)^{6+127/2}(k+1)\lceil720\lambda\rceil n^{-140})=O_q(n^{-68})$.

For $i\ge\lceil720\lambda\rceil$ the absolute hit summed over marks costs at most $\mathbb E_B\tau(X)^3\mathbf1_{I\mid X}$ per $I$. Conditional on $P,B'$, $\Pr_B(I\mid X)\le q^{-\min(i,u)}\le n^{-720}$. This holds even when there is at most one admissible monic, without asserting a complete density. Conditional Cauchy, then another Cauchy with $\tau(X')^4$ for the other side and the $I$ count, give $n^{-360}(n+1)^{(511+127)/2}=O(n^{-41})$. The center at fixed $I$ is bounded by $q^{-i}\tau(I)^2(r+1)^3$, from $H=IH_0$ and the uniform second divisor moment. The partner and $I$ costs are bounded by $\tau(X')^6$, so this part is $O(n^{-720+3+127})$. Equality of the $I$ cutoff belongs to this latter range. The proof needs no squarefree assumption on the sampled outputs. A $q^{o(n)}$ cost against $n^{-140}$ or the large-$I$ tail alone would have been invalid.

**Additional result for fixed linear slack.** Fix $\eta>0$, $k\le\min(u,r-n/2)-\eta n$ and $\gamma=\min(\eta,.198)/3$. With coefficients bounded by a common $q^{o_q(n)}$, the following stronger conclusion is available at this larger gap. The maximum may even use an arbitrary monic $H'$ of degree at most $n$, not necessarily a hit. Use the definitions of $T,C$ above for the chosen partner and coefficient vector. Then
\[
 \left\|\sup_{H',\, (b_D)} |T-C|\right\|_{2,P}
 \le q^{-\gamma n+o_q(n)}. \tag{32}
\]
Here the supremum is over the stated family at fixed $P$ before sampling $B$, and includes partner-dependent coefficients. To prove this, for $i<\gamma n$ replace the absolute value by the sum over *all* fixed $D,I$ of the absolute individual discrepancies times the common cap, after using (30). In this range the two gaps for $j=k+i$ are at least $2\gamma n$ and $s-u>.198n$. The center replacement costs $q^{-j-.116n+o_q(n)}$ and (27) costs $\le4(s+1)^6 q^{-j-\gamma n}$. Minkowski and $q^i q^k=q^j$ prove the bound for this part independently of the selected partner. For $i\ge\gamma n$ retain only $I\mid H'$. There are uniformly $q^{o_q(n)}$ such divisors. For each $I$, the conditional divisibility cost in $B$ is $\le q^{-\min(i,u)}\le q^{-\gamma n}$ and all hit weights, including the actual divisor counts, are uniformly subexponential. The uniform center costs $\le q^{-i+o_q(n)}$ by counting multiples. These bounds are pointwise for this latter part, so also hold after the supremum. This proves (32). The same comparison in (31) then has exponential saving for linear slack because $\sum_{H'\mid X'}\tau(H')^2\le\tau(X')^3=q^{o_q(n)}$ uniformly. The suprema concern *differences*, with no conclusion on the size of an arbitrary center. The bound is in $L^2(P)$.

**Scope.** A marked product $D=YZ$ of prescribed degrees $i_1,i_2$ fits only if their sum fits the chosen bound on $k$. With coefficients $\xi_Y(P,B',H')\mu(Z)$ where $|\xi_Y|\le1$ the full center factors into $q^{-k}p_{r-k}(PH')$ times the two independent sums over $Y,Z$ coprime to $PH'$. The $\mu(Z)$ sum is $q^{o_q(n)}$ by the coefficient of $(1-qx)\prod_{\pi\mid PH'}(1-x^{\deg\pi})^{-1}$. This saves $q^{-i_2+o_q(n)}$ in that center when $i_2$ is linear. Arbitrary dependence on both marks removes this particular inference. In BF's $R_r$ each mark has degree $>\lfloor(r-.501n)/2\rfloor$. At $(.68,.72)n$ their combined lengths begin at $2\lfloor.0895n\rfloor+2$ but (31) stops at $.18n-1000\lambda$. Products totaling $r$, including distinct prime pairs, remain. Removing the whole high weight, or imposing a second short test after learning the first sampled $B$, has no justification here.

## 6. Tower, probe and the open estimate

The tower arithmetic reproduces the five rows of the earlier base certificate. The root of $x^2+1$ encoded 45 realizes the subfield in the stated radix convention. Every marked irreducible has degree 2 or 4, prime to extension degree 3, and nonsquare constant. The even degrees give nonsquare root norm, so taking a square root doubles the extension degree, preserving irreducibility under $T\mapsto T^2$ and preserving the constant. Thus the substitutions $T\mapsto T^{2^h}$ give the infinite family in CD §5. The partners are identical across the compared first-side rows. Coprimality follows by disjoint irreducible supports. There is no universal pointwise parity function on the indicated short-divisor data. An averaged signed estimate need not reconstruct signs pointwise.

The C++ probe initializes the zero-hit contribution to $Z_k$ with the number of unit degree-$k$ divisors times the switched center and corrects it on present divisors only. Every present divisor is a unit against $P$. Its complementary hit table uses all pairs $H,A$ with product the output. The low model uses independent choices of the same prime twice only at exponent at least two. The common-divisor sieve computes the ordered pair sums with denominator $q^{s+2u}$. For the supplied grid, the largest degree 15 fits the 18 coefficient places of the encoding and the product tables use first operands of degree at most 11. The first raw coprime $\mu,\mu$ and $R,R$ entries are $-78,-84$ at denominator 6561, and the model-prime entry is $-81$. The intervening RMS examples for $n=14,15$ reproduce $.4423330315$ and $.4330522526$ at $k=3$, both with $u-k=1$. The elementary minimization $\min_c(x(c+1)^2+y(c-1)^2)=4xy/(x+y)$ for $x+y>0$ gives the reported ambiguity for a common predictor per $P$ on those two classes. It is a square-loss calculation without additional partner information. Neither the RMS examples nor that predictor result provide the limiting estimate.

The missing [BF (22)](../notes/balanced.md) sufficient target is $o(n^{-5})$ on the **sum in $s$** of the signed coprime correlations after exact gcd extraction, including every length cross term and the $q^{-3c}$ per fixed $D,p_0$. Even the full signed gcd-one high-factor estimate is unavailable. The weaker direct scalar against $\mu(P)$ before a norm is still open. CD's proposed next second moment must retain $B'-B=DW$ with $W\in V_{u-k}$, the common $P$, and all modulus compatibility conditions. The elementary comparison for short observed divisors supplies no independence for those two hits. Neither the proof nor the new bounds establish the claimed prime-pair asymptotic.
