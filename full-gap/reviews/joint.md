> **Informal audit or independent derivation · no formal certification.** [Scope and assumptions](../README.md) · [Original hashes and edits](../SOURCES.tsv) · [Reproduction](../CHECKS.md). Line numbers and digest references refer to the original records.

# Audit of the joint inverse second moment over F₇₂₉

16 December 2026. I use the captured [joint.md](../notes/joint.md) (JI), SHA-256 `ae14972857447e504f683b8df1b30ec48a8bc3e774260bf8595c78e013e9c662`, from the six-entry manifest `0bf4ce84b8f82f7f9a3d0e1e74ff13bb04410605a6a90ddac0f852c18193f318`. Provenance and tests and [further estimates](joint-extensions.md) are separate. The numbering (32)–(37) here is JI's, independent of the numbering in the previous auditor's notes.

**Conclusion.** I obtain JI (32)–(37), using the stated field Kloosterman bound. The mixed and centered terms can have different finite values. The error terms cover the differences. The prescribed-divisor result is a model estimate. Its particular application (37) genuinely bounds specified ordered Möbius components in the unsieved correlation. It does not control the full paired sign. Two qualifications concern the examples. The exhibited $r=.730n$ has zero smooth weight, and the reversed $.10n,.10n$ example is below the reversed high cutoff. Section 5 supplies a nonzero-weight application. No global assertion follows.

## 1. Normalization and exact inverse image, JI lines 5–36 and 72–106

Let $q=729$, $V_j$ the polynomials of degree $<j$, $\mathcal M_j=T^j+V_j$, $|I|=q^{\deg I}$ and $\kappa(I)=\phi(I)/|I|$. All divisors are monic. The probability measure on each stated space has total mass one, including the singletons $V_0=\{0\}$, $\mathcal M_0=\{1\}$. Take $n=s+u$, $s>u>0$, $0\le k\le u$, $a\ge0$, $u\le m_0=a+k\le s$, $v=u-k$, $D\in\mathcal M_k$, and independent uniform $P,B,B'$ of degrees $s,u,u$. Let $\varepsilon=\pm1$. The coefficients $w_A$ may be complex, $|w_A|\le1$, chosen for each $D$ independently of all three sampled variables. Define
\[
 h_A(P)=\mathbb E_B\mathbf1_{DA\mid BP-\varepsilon},\quad
 T_D=q^k\sum_{A\in\mathcal M_a}w_A h_A,\quad
 C_D=q^{-a}\sum_{A\in\mathcal M_a}w_A\mathbf1_{(P,DA)=1}.
\]
In particular the model hit is scaled up by $|D|$. For $w_A=1$ and $r=n-a$ it is $q^k N_D$ with $N_D$ of [CD (27)](../notes/conditional.md). Complementary divisibility is by the product $DA$, with no coprimality assumption on $D,A$.

For fixed $A,A'$ put
\[
 G=(A,A'),\quad \ell=\deg G,\quad M=[DA,DA']=D[A,A'],\quad m=k+2a-\ell .
\]
The common modulus is $DG$ by prime valuations, including all shared powers of $D$. Simultaneous hits require $P$ to be a unit modulo $M$ and $B'\equiv B\bmod DG$. The difference of independent degree-$u$ monics is uniform in $V_u$ and independent of $B$. The first constraint $D\mid B'-B$ costs $q^{-k}$, and conditional on it $B'=B+DW$ with $W$ uniform in $V_v$. Requiring $G\mid W$ then costs $q^{-\min(v,\ell)}$. Equivalently there are $q^{(v-\ell)_+}$ admissible differences for each $B$. These compatibility events alone are independent of $P$. Conditioning on the two final hits would change that assertion.

For each such $W$, generalized CRT gives a unique residue $J(W)$ mod $M$ equal to zero mod $DA$ and $DW$ mod $DA'$. Explicitly one can use $J=DAz$ with
$(A/G)z\equiv W/G\bmod A'/G$. This is well-defined even for $A'=G$ and is linear on the permitted space. Set $Z=B+J(W)$. Then $Z$ agrees with $B,B'$ at the two respective moduli, and $ZP\equiv\varepsilon\bmod M$ is equivalent to the two hits. The map from compatible $(B,B')$ is injective since equality modulo a degree-$m_0$ modulus of two degree-$u$ monics implies equality whenever $m_0\ge u$. At $m_0=u$ the leading terms cancel. Consequently $Z$ is uniform on an affine space of dimension
\[
 b=u+(v-\ell)_+,\qquad
 q^{2k}\mathbb E_P h_A(P)h_{A'}(P)=
 q^{k-\min(v,\ell)}\Pr_{P,Z}(ZP\equiv\varepsilon\bmod M). \tag{A}
\]
This derivation works for all $\ell$, including the diagonal. The condition $m_0\ge u$ gives $v\le a$ and $b\le m$. Below it the injection proof would fail. In fact for $m_0\le u$ uniformity of $B$ directly gives $T_D=C_D$.

Three distinct edges are important.

* For $\ell<v$, the dimension is $u+v-\ell$. The possibility $W=0$ is already included and cannot be counted again. Equal $B$ need not imply equal $A$.
* For $\ell=v$, only $W=0$ remains, but the same formula still holds, including $v=\ell=0$. The equality belongs to the main calculation.
* For $\ell>v$, again $W=0$, now with probability $q^{-v}$, not $q^{-\ell}$. The dimension is $u$. Every $A=A'$ has $\ell=a$, so it belongs here unless $a=v$. There can also be unequal $A,A'$ here. The conditional probability paid for $B'=B$ before the hit is $q^{-u}$ in the original samples. The diagonal is not an assertion that $A=A'$.

## 2. Affine inverse estimate and local powers, JI lines 38–70

For any nonconstant $M$ of degree $m=O(n)$, let $\mathcal L=z_0+L$ have dimension $b$ over $\mathbb F_q$ in the residue ring. Use $\mathbf e(x)=\exp(2\pi i\operatorname{Tr}_{q/3}([T^{-1}]x)/3)$. The pairing $(x,y)\mapsto\mathbf e(xy/M)$ is perfect. A nonzero remainder of degree $h$ pairs in its leading digit against $T^{m-1-h}$ and the scalar can be varied to give nonzero trace. The trace of 1 itself is zero. If $s\ge m$, each $Z$ gives exactly one residue of $P$ on units and no hits otherwise. Thus the normalized probability $|M|\Pr(ZP\equiv\varepsilon)$ equals $\Pr((Z,M)=1)$ exactly, also for $s=m$.

For $s<m$, do orthogonality in $P-\varepsilon\bar Z$ **only on units**. The annihilator of $V_s$ is $V_{m-s}$ by degrees and dimension. The normalized answer equals the unit mass plus
\[
 \sum_{0\ne W\in V_{m-s}}\mathbf e(WT^s/M)
 \mathbb E_{Z\in\mathcal L}\mathbf1_{(Z,M)=1}\mathbf e(-\varepsilon W\bar Z/M).
\]
The character of the monic translate is essential to the identity. Completing $\mathcal L$ gives the inner expectation exactly as
\[
 \frac{1}{|M|}\sum_{\alpha\in L^\perp}\mathbf e(-\alpha z_0/M)
 K_M(\alpha,-\varepsilon W),\qquad
 K_M(\alpha,\beta)=\sum_{x\bmod M}^{*}\mathbf e((\alpha x+\beta\bar x)/M).
\]
There are $q^{m-b}$ terms, so the maximum bound has multiplier $q^{-b}$, without a further division by the number of unit residues.

The external analytic input is the ordinary field bound for two nonzero coefficients and nontrivial additive character over an odd finite field. I checked [Winger, Theorem 5.1, p. 19](https://people-new.math.ethz.ch/~pink/Theses/2020-Bachelor-Moritz-Winger.pdf#page=19) directly at the cited statement. The bound there is $2\sqrt Q$ for a field of cardinality $Q$. The local residue field here has $Q=q^{\deg\pi}$, not necessarily 729. The rest can be proved as follows.

1. CRT turns the complete sum into local sums with primitive additive characters. The character at each prime power is nontrivial on its last nonzero ideal by perfectness of the global pairing and the CRT idempotent. The CRT scalars are units. For modulus $\pi^e$ remove the common valuation $c=\min(v_\pi(\alpha),v_\pi(\beta),e)$. At $c=e$ the trivial count is $\le Q^e$. Otherwise each unit mod $\pi^{e-c}$ has $Q^c$ unit lifts and the induced character is primitive. This produces the extra square root of the common norm in (34).
2. With exponent $d=e-c$ and at least one unit coefficient, $d=1$ is the field case. With exactly one nonzero coefficient the value is $-1$ by a permutation of the units and complete orthogonality.
3. For $d=2l$, $l\ge1$, write $x=y+\pi^l z$ over unit residues $y\bmod\pi^l$. Expansion of the inverse leaves the linear digit coefficient $\alpha-\beta/y^2$. Orthogonality forces it to vanish mod $\pi^l$, with total factor $Q^l$. There are no roots with just one unit coefficient. Otherwise the polynomial $\alpha y^2-\beta$ has at most two simple roots mod $\pi$, each with one lift at each stage since $2\alpha y$ is a unit.
4. For $d=2l+1\ge3$ first sum over the last $l$ digits, obtaining the same stationary condition and factor $Q^l$. At each root mod $\pi^l$ use $y+\pi^l z$ for the remaining digit. After factoring $\pi^{2l}$ from the variable terms the residue-field phase is
\[
 z(\alpha-\beta/y^2)/\pi^l+z^2\beta/y^3.
\]
The discarded cubic has valuation at least $3l\ge2l+1$, including $l=1$. The quadratic coefficient is a unit and the induced character is nontrivial. Squaring the digit sum and differencing makes every nonzero difference vanish by a nontrivial linear character in odd characteristic. Its norm is $\sqrt Q$.

Multiplication gives $|K_M|\le 2^{\omega(M)}|M|^{1/2}|(\alpha,\beta,M)|^{1/2}$. This includes $\alpha=0$ or $\beta=0$ and common powers. For nonzero $W$, the last gcd divides $(W,M)$. Any divisor $I\mid M$ dividing such $W$ has $\deg I<m-s$. Counting multiples gives
\[
 \sum_{W\ne0,\ \deg W<m-s}|(W,M)|^{1/2}
 \le q^{m-s}\sum_{I\mid M}|I|^{-1/2}.
\]
Thus the error in (33) is at most $\tau(M)^2 q^{3m/2-s-b}$ using $2^{\omega(M)}\le\tau(M)$. No character independence was assumed. For degree $\le Cn$, $\tau$ is bounded by $\exp(O_{q,C}(n/\log(2+n)))$. Split at $\lfloor(\log_q n)/2\rfloor$. The small primes cost $O_q(\sqrt n\log(n+2))$ in the logarithm, while the large-prime multiplicities sum to $O_{q,C}(n/\log(n+2))$. Fixed powers and polynomial counts are harmless on a linear gap. This bound alone would not pay for a merely logarithmic gap.

## 3. The three second-moment terms, JI lines 88–115

The common comparison is
\[
 L_D=q^{-2a}\sum_{A,A'}w_A\overline{w_{A'}}\kappa(D[A,A']).
\]
It is real and nonnegative by averaging the two unit tests on a common complete residue ring. For $\ell\le v$ the exponent from (33) is
\[
 \tfrac32(k+2a-\ell)-s-(u+v-\ell)
 =3a+\tfrac52 k-n-u-\tfrac12\ell=-\Delta_{\rm inv}-\ell/2.
\]
For each fixed $W$ in (A) the monic $B$ is uniform. Inclusion-exclusion on $B+J(W)$ gives unit density $\kappa(M)+O(\tau(M)q^{-u})$. A product of excluded primes of degree at most $u$ has its exact class probability, and above it there may still be one monic, at cost at most $q^{-u}$. This is the same short-class precaution as in CD. The pair coefficient in (A) after dividing (33) by $|M|$ is $q^{k-\ell-m}=q^{-2a}$. Its $q^{2a}$ partners exactly cancel the weight in the absolute error sum.

For $\ell>v$ count from the original average before estimating. The contribution in absolute value is bounded by
\[
 q^{2k-u}\mathbb E_{P,B}\mathbf1_{D\mid BP-\varepsilon}\tau(BP-\varepsilon)^2
 \le q^{k-u+o_q(n)}=q^{-v+o_q(n)}.
\]
The hit on $D$ costs at most $q^{-k}$ since $s\ge k$, and $BP-\varepsilon$ is monic of degree $n$. The omitted main term costs $\le\sum_{d>v}q^{-d}\ll_q q^{-v}$ by counting common monic divisors of $A,A'$. This proves (35). If $v=0$ it need not save anything.

The center square uses the unit probability of $P\bmod M$, differing from $\kappa(M)$ by at most $\tau(M)q^{-s}$. For the mixed term, at fixed $A,A'$ and $B$ unit modulo $DA$, $P$ has one prescribed class mod $DA$ of mass $q^{-m_0}$ since $m_0\le s$. This already excludes **all primes** of $DA$. Only primes of $A'$ outside $DA$ remain. The quotient monic of degree $s-m_0$ is uniform in the corresponding classes through that degree. Larger products can contain one representative. Thus the mixed factor is
\[
 q^{k-a-m_0}\left(\kappa(DA)\prod_{\pi\mid A',\,\pi\nmid DA}(1-|\pi|^{-1})
 +O\big(\tau(DA)q^{-u}+\tau(A')q^{-(s-m_0)}\big)\right).
\]
Here factors are bounded probabilities when comparing products. The multiplier is again $q^{-2a}$ and the product is $\kappa(M)$. This remains valid with arbitrary common powers. At $s=m_0$ the argument is correct with no saving in this last error. See [an alternative mixed estimate](joint-extensions.md) removing the loss.

Taking $\mathbb E|T_D|^2-2\operatorname{Re}\mathbb E T_D\overline{C_D}+\mathbb E|C_D|^2$ cancels the common main term. Since $u\ge v$ and $s>u$, the result is
\[
 \|T_D-C_D\|_2^2\ll_q q^{o_q(n)}
 \big(q^{-v}+q^{-(s-m_0)}+q^{-\Delta_{\rm inv}}\big).
\]
At fixed positive $\delta$ with all three margins $\ge\delta n$, the norm is $q^{-\delta n/2+o_q(n)}$, thus $O_{q,\delta}(q^{-\delta n/3})$ eventually. The constants are uniform in degree choices, orientation, $D$ and the allowed weights. The powers apply to the **scaled** model, and a squared saving must be square-rooted before summing norms.

For $w_A=1$, divide by $q^k$ and sum by Minkowski over all $q^k$ choices of $D$. This pays for coefficients of modulus at most one chosen on $D$ after seeing $P$ and other data independent of $B$ given $P$. It does not permit choosing the inner $A$-weights after seeing $P$ or the partner. The uniform monic center for the original divisor has $p_{r-k}(P)$ in place of $p_a(P)$, where $p_d$ is the unit proportion on degree-$d$ monics. Their difference costs at most $2\tau(P)q^{-\min(a,r-k)}$ after this sum. In CD's box $a>.116n$ and $r-k=n-m_0\ge u>.116n$. The finite difference must be retained when testing exact arithmetic.

## 4. What transfers to actual Möbius weights, JI lines 118–166

Now use the distinct [BF §5](../notes/balanced.md) ranges $r,s\in I_n=(.599n,.864n)\cap\mathbb Z$, in either order. Write $a=n-r$, $u=n-s$, $X=BP-\varepsilon$, $X'=B'P-\varepsilon$, $U_r=\lfloor(r-.501n)/2\rfloor$. Fix $i,j>U_r$ with $i+j\le r$, and use the ordered sum
\[
 R_{i,j}(H)=\sum_{YZ\mid H,\ \deg Y=i,\ \deg Z=j}\mu(Y)\mu(Z),\qquad m=a+i+j.
\]
In this section $m$ is the combined marked length, distinct from the lcm degree in (A). One fixes a subset of the positions of lengths $a,i,j$ based on lengths alone. Denote its degree sum by $k$. For some fixed $\delta>0$ require
\[
 u\le m,\quad u-k\ge\delta n,\quad s-m\ge\delta n,\quad
 \Delta_0=n+u-3m+k/2\ge\delta n. \tag{B}
\]
All four equalities in these inequalities are allowed. The high bounds on $i,j$ are strict, and $i+j=r$ is permitted in the definition, though then $m=n$ fails (B). The coefficient on the partner $H'\mid X'$ can depend arbitrarily on $P,B',H'$ under a common $q^{o_q(n)}$ envelope, independently of sampled $B$. This includes $\mu$, $M$, $R$, arbitrary restrictions of the ordered terms and polynomial sums of them with bounded degree weights. The fixed scalar mask $|\gamma|\le1$ uses the monic gcd $(H,H')$.

For $\xi=\min(\delta/10,.001)$ expand $\gamma((H,H'))=\sum_{W\mid H,H'}(\mu*\gamma)(W)$, $|(\mu*\gamma)(W)|\le\tau(W)$. For $\deg W>\xi n$, fix $P,B',H'$ first. Each $W\mid H'$ costs $\le q^{-\min(\deg W,u)}$ in the first hit, including the case of at most one class representative. Counting all incidences by divisors and the stated envelope gives $q^{-\xi n+o_q(n)}$. One cannot sum this crude estimate over all monics $W$ before restricting to divisors of the partner.

At fixed $\deg W\le\xi n$ write $X=AH$, $H=YZH_0$. The partition
\[
 I=(W,Y),\quad J=(W/I,Z),\quad K=W/(IJ)
\]
works at every valuation. In fact $I\mid Y$, $(Y/I,JK)=1$ is equivalent to the first gcd, then $J\mid Z$, $(Z/J,K)=1$ to the second, and $W\mid H$ now means $K\mid H_0$. No pairwise coprimality follows. For example $W=T^2$, $Y=T(T+1)$, $Z=T$, $H_0=T+1$ yield $I=J=T,K=1$ and $\mu(Y)\mu(Z)=-1$. Testing $(Y,JK)=1$ loses this term. This failure occurs even with nonzero signs. The finite enumeration finds 48 such failures in 729 cases for the combined wrong tests.

For each admissible allocation retain $AYZK\mid X$. It determines $H_0$ uniquely and must have $\deg K\le r-i-j$. Combining the selected positions into $D$ and the rest with $K$ into $A_1$ gives
\[
 \deg A_1=m-k+\deg K,\qquad m_0=m+\deg K,\qquad
 \Delta_{\rm inv}=\Delta_0-3\deg K.
\]
The lcm or gcd of these two factors is irrelevant to their product divisibility. Each coefficient is a sum over at most $\tau(DA_1)^2$ ordered three-factor decompositions of $DA_1/K$, hence uniformly subexponential. It is independent of the sampled variables. Homogeneity permits this cap in (32). The three margins are at least $\delta n,(\delta-\xi)n,(\delta-3\xi)n$. Undoing the scaling costs $q^{-k}$ per $D$ and there are $q^k$ choices. The error after summing those norms is $q^{-(\delta-3\xi)n/2+o_q(n)}$.

The center after ungrouping is
\[
 q^{-m-\deg K}\mathbf1_{(K,P)=1}
 \sum_{A\in\mathcal M_a,\ (A,P)=1}1
 \sum_{\substack{Y\in\mathcal M_i,\ I\mid Y,\ (Y/I,JK)=1\\(Y,P)=1}}\mu(Y)
 \sum_{\substack{Z\in\mathcal M_j,\ J\mid Z,\ (Z/J,K)=1\\(Z,P)=1}}\mu(Z).
\]
The $Y$ sum is zero for nonsquarefree $I$ or $(I,P)>1$. Otherwise remove $I$ and impose primes of $WP$ on the quotient. The corresponding exclusion for $Z/J$ is $JKP$ with the analogous two zero cases. For any monic $L$ of degree $O(n)$ the unrestricted signed coefficient with primes of $L$ removed is
\[
 [x^d]{}(1-qx)\prod_{\pi\mid L}(1-x^{\deg\pi})^{-1}=q^{o_q(n)}
 \quad\text{in absolute value},\quad 0\le d\le n.
\]
Indeed $\omega(L)=O_q(n/\log(2+n))$ by the degree split, and at most $\binom{d+\omega(L)}{\omega(L)}=q^{o_q(n)}$ exponent vectors occur. No cancellation is assumed between $Y$ and $Z$. Their separate unrestricted means suffice for this center, whereas a restriction to prime factors alone would remove this argument. Thus the center costs $\le q^{-i-j+o_q(n)}$ per allocation, actually with an extra $q^{-\deg K}$. There is no claim it equals a uniform degree-$r$ center at finite length.

The choices of $W$ cost $O_q(q^{\xi n})$ and their allocations are uniformly subexponential. The remaining partner bound may be applied after the conditional average over $B$, by Cauchy in $P$. Since $(\delta-3\xi)/2-\xi\ge\delta/4$ and $i+j>r-.501n>.098n$, the result is
\[
 \left|\mathbb E_{P,B,B'}\sum_{\deg H=r,\ H\mid X}\sum_{H'\mid X'}
 R_{i,j}(H)b_{H'}(P,B')\gamma((H,H'))\right|
 \ll_{q,\delta}q^{-\eta n},\qquad \eta=\min(\delta/100,.0001).
\]
The threshold for $n$ also depends on the common coefficient envelope. This verifies (37). It applies to exact coprimality and to other fixed gcd masks. It controls a whole ordered block at those lengths, with the actual two Möbius signs. It does not control the absolute sum over first-side hits. If removing on both sides, subtract on the first side against the full partner, then on the second against the already restricted first side. Polynomial length counts preserve savings with fixed slack. This order avoids counting an intersection twice.

## 5. Degree map and limitations

For the prescribed model $w_A=1$, put $a=n-r$ and consider growing lengths in CD's box. The range with fixed positive linear savings in the original JI test is specified by
\[
 \max(0,u-a)\le k\le
 \min\left(u-\delta n,\ s-a-\delta n,\ \tfrac25(n+u-3a-\delta n)\right).
\]
Below $u-a$ the conditional test is already exact with the switched center. CD (28) covers $k\le\min(u,n/2-a)-\delta n$. The unbuffered JI threshold exceeds the half-degree boundary only if $u>n/4+a/2$, from evaluating $\Delta_{\rm inv}$ at $k=n/2-a$. With all other margins respected this allows an extension in the $r>s$ direction. When $r\le s$, $u\le a<.401n$, which forces failure beyond that boundary. These comparisons are of sufficient estimates only.

For the signed block put $\mathcal K=\{0,a,i,j,a+i,a+j,i+j,m\}$ (a set allowing coincident values). At fixed $\delta$ condition (B) is precisely
\[
 u\le m\le s-\delta n,\qquad
 \mathcal K\cap[6m-2(n+u)+2\delta n,\ u-\delta n]\ne\varnothing .
\]
All lengths are integers, so take ceiling on the lower endpoint and floor on the upper. In the part $m\ge n/2$, necessary conditions are $m\le n/3+u/2-\delta n/2$ and $u\ge n/3+\delta n$. In the sorted case $r\le s$ one cannot take the position $A$ since $a\ge u$. Thus $k\le i+j=m-a\le m-u$ and $\Delta_0\le n+u/2-5m/2<0$ for $m\ge n/2$. In the other direction one must still exhibit an admissible subset. The region left by the original half-degree and JI methods includes $m\ge n/2$ with no such subset, and margins tending to zero require separate analysis. The [extensions](joint-extensions.md) improve some of these sufficient tests. As $i+j$ approaches $r$, $m$ approaches $n$ and even the continuous necessary inequality fails by a linear amount in both orientations.

**Examples.** Each row is in units of $h$ for $n=1000h$. The table uses the unbuffered open interval for $k$ when quoting positive savings. A fixed slack smaller than the minimum of the three margins in units of $n$ works.

| $r,s$ | $i,j$ | $m$ | $k$ giving positive margins | Interpretation |
|---|---|---:|---|---|
| 730,610 | 115,116 | 501 | 231,270,385,386 | $\Delta_0=2.5,22,79.5,80$ respectively. Correct arithmetic. |
| 730,610 | 118,118 | 506 | 270,388 | $\Delta_0=7,66$ respectively. |
| 731,610 | 116,135 | 520 | 385 only | Select $A,Y$. Margins $5,90,22.5$. Nonzero smooth weight. |
| 731,610 | 125,126 | 520 | none | Continuous interval $(340,390)$, missed by all whole subsets. |
| 680,720 | 100,100 | 520 | none | Even the relaxed maximum at $k=u$ is $-140$. |
| 720,680 | 100,100 | 480 | 280 | The two marks are below the reversed high cutoff. |

At $r=.73n$ both the transfer position and the named margins in JI are correct, but **$f(.73)=0$** for the actual BF filter. Those rows illustrate lengths only. The nearby nonzero example has $U_r=\lfloor115h\rfloor$, $i=116h>U_r$, $j=135h>U_r$, $a=269h$, $u=390h$, $k=385h$. It has $f_r=.001$ and $f_s=-.12$. One may take $r'=r$ in the square. Its sorted pair satisfies the earlier transfer tests including $g(.610,.731)>.02455$ by rational logarithm bounds. The unsieved estimate itself does not require or authorize a sort inside the moment. JI's reverse-order $.10n,.10n$ example has $U_r=\lfloor.1095n\rfloor$ and belongs to the low model there for large $n$. The half-degree calculation at $m=.48n$ is correct but cannot delete a reversed high block at those lengths, since no such block exists. In particular exchanging $r,s$ changes the averaging variables and the range of $R_r$.

**Open.** The BF (22) sufficient test still needs $o(n^{-5})$ on the sum over $s$ of the signed coprime correlations after exact gcd extraction, with all cross lengths and $q^{-3c}$ per fixed degree-$c$ gcd and unit residue class. The weaker unsquared signed pairing against $\mu(P)$ also remains open. A mask on the marked factors of the unsieved test cannot simply be transplanted into the sorted rough inverse projection. The estimates give no lower bound for the remaining signed sums and no full $P,P+1$ asymptotic.
