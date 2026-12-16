> **Informal audit or independent derivation · no formal certification.** [Scope and assumptions](../README.md) · [Original hashes and edits](../SOURCES.tsv) · [Reproduction](../CHECKS.md). Line numbers and digest references refer to the original records.

# A fixed-cutoff reduction by the rough part of the denominator

**Independent extension of the transfer audit, 16 December 2026.** Here $\delta$ is fixed while $n$ grows. This is a bound on a sum of projected terms with prescribed grouping. It uses the actual Möbius and roughness weights. It does not give the prime-pair asymptotic.

This note uses the [transfer review](transfer.md) and [original reduced-denominator estimate](reduced-denominator.md). The concurrent signed-denominator draft also averages a signed cofactor. The argument below keeps the original orientation and the exact rough weights. It controls the small-prime losses by counting the relevant rough factors. No claim of priority.

## 1. What can be retained

Use the notation of the [transfer](../notes/transfer.md), in particular $q=729$, $0<\delta\le10^{-9}$ fixed, $z=\lceil\delta n\rceil$, $\sigma=10^{-6}$, $K=\lfloor\sigma/(16\delta)\rfloor$, $E_\delta=K^{-K}$, $\eta=1/200000$, $j\le k$, $s=j/n$, $t=k/n$, $b=n-k$, $F_z=\mu R_z$. Here $\mathbb E_X$ averages over all monics of the stated degree, with no adjustment for support. First restrict the original degree pairs by transfer (T), including both signs as required. Thus
\[
 .6<s\le t<10500/12167,\qquad
 g(s,t)>-1/20000,\quad s>\rho t,\quad s+t<1.575 .
\]
Write $\gamma$ for an integer denominator degree, distinct from the entropy function $g$. Define the Ramanujan sum for squarefree $G$ by
\[
 c_G(Y)=\prod_{p\mid G}(|p|\mathbf1_{p\mid Y}-1)
       =\sum_{H\mid G}\mu(G/H)|H|\mathbf1_{H\mid Y}.
\]
For $C\in\mathcal M_j,B\in\mathcal M_b,Z\in\mathcal M_k$, set $Y=BZ-\varepsilon$ and
\[
 T_\gamma=\mathbb E_{C,B,Z} F_z(C) R_z(B)F_z(Z) R_z(Y)
 \mathbf1_{(B,C)=1}\sum_{\substack{G\mid C\\\deg G=\gamma}}c_G(Y).
 \tag{1}
\]
Only squarefree rough $C$ contribute. Then $D_{jk}(\varepsilon)=\sum_{\gamma=0}^j T_\gamma$ exactly. Indeed $\sum_{G\mid C}c_G(Y)=|C|\mathbf1_{C\mid Y}$, and $A=Y/C$ is monic, with $R_z(A)=R_z(Y)$ since $C$ is rough. The extra $(B,C)=1$ is forced when $C\mid Y$. The normalization uses $b+k=n$. This identity has **no external $(C,Z)=1$ restriction** on its projected terms.

Let $p_\delta=\lceil10\log(1/\delta)\rceil$. In (1) it suffices to retain only
\[
 \boxed{\quad 0\le j-\gamma<p_\delta z,\qquad
 \gamma>.6n,\quad \gamma>\rho k,\quad
 g(\gamma/n,t)>-1/20000 .\quad} \tag{2}
\]
The entropy test here is evaluated only above $.6n$. The omitted sum per original block is bounded by
\[
 O_q\!\left(E_\delta\delta^{-2}z^{-4}
  +q^{-\eta n}+\frac{(1+n/z)z^{-4}}{p_\delta!}\right)
 +q^{-z/2+o_q(n)}. \tag{3}
\]
All exponential tails in $z$ are used with $\delta$ fixed. After multiplying by $O_f(n^4)$, the new non-exponential costs in the limsup are $O_{q,f}(\delta^{-6}K^{-K}+\delta^{-5}/p_\delta!)$, tending to zero. The original smoothing and optional strip costs remain. In particular the large-denominator window has relative width at most $p_\delta(\delta+1/n)$, which tends to zero in the stated two-limit order. Its endpoint $\gamma=j$ remains. The small width is **not** a degree-pair density saving, since the endpoint occurs at every retained $(j,k)$.

## 2. Relation to the inverse Fourier expansion

These are projections by the part of the reduced denominator on primes of degree at least $z$. To see the precise relation, temporarily use the transfer weights $U$ in place of $R_z(A),R_z(B)$ only. In the inverse expansion fix $D\mid A,E\mid B$ from these weights with $(D,E)=1$. Keep $Q=DC$, $P=EZ$, $u=b-\deg E$ and the original sign even if $\deg Q>\deg P$. Take the Fourier expansion **on the residue ring** modulo $Q$ before restricting to monics. Orthogonality still holds, though digits on the restricted space may collide. Include $W=0$ at this stage.

For a fixed $G\mid C$ sum the full projected kernel over all reduced denominators $D_0G$, $D_0\mid D$. Formula (1) of the [earlier lemma](reduced-denominator.md) without the unit subtraction, followed by summing numerators, gives
\[
 \mathbb E_{B_0\in\mathcal M_u}\mathbf1_{(B_0,Q)=1}
       \sum_{D_0\mid D} c_{D_0G}(B_0P-\varepsilon)
 = |D|\mathbb E_{B_0}\mathbf1_{(EB_0,C)=1}
   \mathbf1_{D\mid EB_0Z-\varepsilon}c_G(EB_0Z-\varepsilon).
\]
The factor $B_0$ multiplying the additive argument is a unit on the left. The determinant congruence forces $(B_0,D)=1$ on the right, and $(E,C)=1$ is automatic. The factor $|D|$ cancels $1/|D|$ from the projection. The remaining $1/|E|$ converts the average over $B_0$ to an average over $B$ with $E\mid B$. Summing $\ell_D,\ell_E$ gives exactly (1) with $U(Y)U(B)$ instead of $R_z(Y)R_z(B)$. The requirement $(D,E)=1$ may then be dropped because $D\mid Y,E\mid B$ force it. The unrestricted total differs from the exact rough total by the transfer replacement error. The estimates below work directly on (1), so no termwise transfer of a total error through a projection is presumed.

For clarity, the old $W=0$ part of the same group is exactly
\[
 \mathbf1_{(P,D)=1}\frac{\phi(C)}{|C|}
       \frac{\mu(G)}{\phi(G)}c_G(P).
\]
This follows by summing the unit-indicator coefficients over $D_0\mid D$. The first indicator equals one on the indicated arithmetic support, but is essential for arbitrary inputs. For $G\ne1$ its mean absolute size over $Z$ is at most $2^{\omega(G)}/\phi(G)$ since $E$ is a unit modulo $G$ and $k\ge\deg G$. Hence all nontrivial rough groups of this old zero term cost $q^{-z+o_q(n)}$ even with the absolute divisor masses. The group $G=1$ must be accounted for separately if working only with nonzero $W$. Formula (1) already recombines the whole packet. It also follows directly by a Ramanujan expansion of the exact determinant, so it does not require a bound on any individual $W$.

## 3. Proof for low rough denominator degrees

Take any subset of the degrees failing one of the last three tests in (2). Expand $c_G$ using $H\mid G$. Put $p=\deg H$. We have $p\le\gamma\le j\le k$. For fixed $C,G,H$ we estimate
\[
 |H|\ \mathbb E_{B,Z}
  \mathbf1_{H\mid Y}\mathbf1_{(B,C)=1}
  R_z(B) R_z(Y) F_z(Z). \tag{4}
\]
All bounds in this section include the $|H|$ shown. A smaller divisor $H$ satisfies the corresponding upper test, with the following convention. If $p\le.6n$ use the crude progression bound. Otherwise on $.6\le x\le s$, the derivative of $g(x,t)$ in $x$ is
$\log(x/(x-1+t))+\log(27(1-x^2)/(4x^2))>0$.
Thus the entropy test propagates down to $p$ in this interval. The unbalanced condition $p\le\rho k$ propagates without restriction.

**If $p\le\rho k$**, keep $B$ rough and coprime to $C$. For each $B$, $Z$ occupies a single unit class modulo $H$. This costs $q^{-p}$ exactly, leaving $k-p\ge(1-\rho)k>.1n$ free coefficients. On that space the forbidden residues for $Z$ and $BZ-\varepsilon$ are distinct at every prime below $z$, with invertible slopes. The two-band calculation of the transfer (two variables, all bands) therefore bounds the cost of replacing their two flags by $U$ by $O_q(E_\delta z^{-2})$. Averaging rough $B$ adds $O_q(1/z)$. Expand $D\mid Y,J\mid Z$ and the power convolution on $J$ from the transfer. For $d=\deg D,v=\deg J,l=\deg R$ this leaves a Möbius sum of length parameter $N=k-v-l$ modulo $HD$ of degree $m=p+d$, in a unit class. Here $(H,DJ)=1$ since $H$ is rough, and any collision of $D$ with $BJ$ kills the term. Counting costs $q^{-k+p+d+v}$. For $N\ge m$ the mean costs $q^{-k+v+o_q(n)}$ and the error at most
\[
 q^{o_q(n)}27^{2\sigma n}\binom{k+m}{k-m}27^{-(k-p)}
\]
if using the enlarged binomial before comparing $m$ with $p$. For small $p$ the monotonicity in $m$ used at large $p$ need not hold. A uniform way to finish is to use $y=(1-\rho)/(2\rho)$ directly. The bound is
\[
 q^{o_q(n)}27^{v}(1+y)^{k+m}(27y)^{-(k-m)}
 \le q^{o_q(n)} [27^2 y(1+y)]^{\sigma n}
 \big[(1+y)^{1+\rho}(27y)^{-(1-\rho)}\big]^k .
\]
Indeed the exact power before the binomial is $27^{-(k-m)+v-l}$. Since $y(1+y)<1$ this is within the transfer slack. For $N<m$ use $q^{-k+p+2\sigma n+o_q(n)}$. At $m=0,1$ the nonprincipal error vanishes for positive output degree, and $N=0$ uses the direct bound. Thus (4) is $O_q(E_\delta z^{-3})$ plus an exponentially small term with strict slack over $\eta$.

**For the progression test**, one can also handle small $k-p$, including $p=k$. First drop $(B,C)=1$ in (4) with absolute error at most $\omega(C)q^{-z}$, because for each $B$ the normalized count $|H|\Pr_Z(H\mid Y)$ is at most 1 and every prime of $C$ has degree at least $z$. Write $A'=Y/H$ on the congruence. Then $R_z(A')=R_z(Y)$. If $p\le\rho k$ use the preceding argument, so assume $p>\rho k$. In this case $p>.495n$, $p-b>.095n$ and $n-p>.136n$.

For the replacement step only, sum the **absolute errors over $H$** before estimating. For any fixed $p$, the average $q^{-p}\sum_H$ of the error in (4) over rough $H$ is bounded by $O_q(E_\delta z^{-4}+q^{-n/100})$. Indeed it is the four-variable determinant $BZ-A'H=\varepsilon$ with $H$ rough, the other three flags replaced, signs bounded by 1, and normalization $q^{-n}$. The proof of the transfer replacement uses only the complementary lengths $n-p,b>.136n$ and the solution length $p-b>2\sigma n$. No individual-$H$ sieve claim at $p=k$ is needed. Writing $C=H(G/H)(C/G)$, dropping mutual coprimality in the absolute majorant and summing the other two rough factors costs $O_q((1+n/z)^2)$ across the remaining lengths. Indeed the two lengths determine $p$ and each has normalized rough mass $r_i\ll_q1/z$ for $i\ge z$, $r_0=1$, $r_i=0$ for $0<i<z$.

After the replacement, the signed progression proof is pointwise in $H$. Expand $D\mid Y,E\mid B,J\mid Z$ and use the same power convolution, giving $m=p+d$, $N=n-e-v-l$, $i=k-v-l$, $N-i=b-e$, and count multiplier $q^{-n+p+d+e+v}$. The class modulo $HD$ is a unit. If $p>.6n$, the transfer proof of (P) applies verbatim with $p$ in place of $j$. If $p\le.6n$, use $2^m$ and $x=1/3$ to majorize the error by
\[
 q^{o_q(n)}27^{e+v}2^m(1+x)^{n+m}(27x)^{-(n-m)}
 \le q^{o_q(n)}(27^2\cdot24)^{\sigma n}X^n,
\]
where $X=2^{.6}(1+x)^{1.6}(27x)^{-.4}$ and $\log X<-.00271$. The mean and $N<m$ cases are bounded as in the transfer. These margins all exceed $\eta\log q$.

For the conditional unbalanced replacement, the total number of nested pairs $H\mid G\mid C$ for squarefree $C$ is $3^{\omega(C)}$. Its normalized rough mean is $O_q(\delta^{-2}z^{-1})$. Indeed let $a_j$ be this mean over squarefree rough inputs with denominator $q^j$. Marking a prime with its degree gives $ja_j\le3\sum_{i\le j-z}a_i\le 3\prod_{z\le\deg P\le j}(1+3/|P|)\ll_q(j/z)^3$. For exponential errors the uniform $q^{o_q(n)}$ bound on the number of terms suffices. This proves the first two costs and the harmless $z$-exponential tail in (3) on the low groups.

## 4. Proof for a large missing rough factor

For the remaining $\gamma$ let $l=j-\gamma$. In (1) factor $C=GJ$, keeping $G$ rough and squarefree. Conditional on $G,B,Z$, the inner average over $J\in\mathcal M_l$ is
\[
 \mathbb E_J F_z(J)\mathbf1_{(J,GB)=1}
   =u_l+O_q(nq^{-z}),\qquad u_l=\mathbb E_J F_z(J).
\]
This follows by the union bound, since only primes of degree $\ge z$ in $GB$ matter. It uses the fact that the condition $R_z(Y)$ is independent of $J$. All other factors include $\mu(G)$, $(B,G)=1$ and $c_G(Y)$. Crucially the average over $J$ is taken **before** absolute values.

Here is a bound paying for the remaining rough factors even at $k=\gamma$. Uniformly for $.6n<\gamma\le j$, the absolute average over $G,B,Z$ with roughness of $G,B,Z,Y$ and weight $|c_G(Y)|$ is
\[
 \ll_q (1+n/z)z^{-4}. \tag{5}
\]
To prove it use $|c_G(Y)|\le\sum_{H\mid G}|H|\mathbf1_{H\mid Y}$. Write $G=HV$ and relax coprimality. For $p=\deg H\le n/2$ the $Z$ class when possible has length $k-p>.1n$ and the two small-prime roots for $Z,Y$ are distinct since $B,H$ are rough. The two-flag sieve gives $O_q(z^{-2})$ after the factor $|H|$. Rough $B$ costs $O_q(z^{-1})$ and $\sum_{p\le n/2}r_p r_{\gamma-p}\ll_q(1+n/z)/z$ since $\gamma-p>.1n$. For $p>n/2$, recombine $H,B,Z$ as the determinant $BZ-A'H=\varepsilon$, now with all four factors rough. The normalization is $q^{-n}$ because $q^{-p}|H|=1$. The complementary lengths $n-p,b$ exceed $.136n$ and $p-b>.1n$, so the transfer's general sieve bound gives $O_q(z^{-4})$. Summing $r_{\gamma-p}$ costs $O_q(1+n/z)$. This proves (5). The one-variable bound used here follows, for $i\ge z$, from $i r_i\le\sum_{v\le i-z}r_v\ll_q i/z$ by logarithmic differentiation of the rough Euler product and the product bound over degrees $z$ to $i$.

For $l\ge z\ge2$, the checkpoint factorial estimate is
\[
 |u_l|\le\frac{1}{l\,\lfloor(l-z)/(z-1)\rfloor!}+O_q(q^{-z/2}).
\]
For $az\le l<(a+1)z$, $a\ge1$, the sum of the main bounds on that interval is at most $1/a!$. Thus $\sum_{p_\delta z\le l\le j}|u_l|\ll_q 1/p_\delta!+nq^{-z/2}$. Combining with (5) proves the remaining terms in (3). There is no estimate here for cancellation at $l=0$, where $u_0=1$. In fact $0<l<z$ contributes zero exactly. The number of retained $\gamma$ cannot be used to bound the endpoint away.

## 5. Interpretation and diagnostics

The earlier [arbitrary-weight result](reduced-denominator.md) removes individual total denominator degrees below $n/2$ with a margin, after ordering the enlarged lengths. This argument controls the sum in a different grouping, in the original $j\le k$ orientation. All small-prime divisors of the modulus must be summed for each rough part. It does not license subtracting the two deletions independently from the same packet. The smaller window in (2) is a reduction in the description of the outstanding terms, not a bound on them. In particular $G=C$ at $(j,k)=(.68,.72)n$ survives with no missing-factor saving.

[Exact projector checks](../checks/early/transfer-v1/project_checks.py) and output compare the two group identities over $\mathbb F_3$, including nonunits, both signs and order reversal. The first diagnostic run exposed the missing $\mathbf1_{(P,D)=1}$ in the zero-mode test when testing unrestricted nonunits. It is included above and in the final test. Of 2,592 projected cases, 448 were nonzero even though $(C,Z)\ne1$. The checks use enlarged auxiliary degrees and do not establish any asymptotic. The derivation uses the frozen transfer inputs and the inverse snapshot.
