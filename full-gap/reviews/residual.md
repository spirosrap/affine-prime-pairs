> **Informal audit or independent derivation · no formal certification.** [Scope and assumptions](../README.md) · [Original hashes and edits](../SOURCES.tsv) · [Reproduction](../CHECKS.md). Line numbers and digest references refer to the original records.

# Further reduction of the signed correlation and a prime-sector test

**Independent addendum, 16 December 2026.** This uses the high-degree function after the [signed progression step](centered.md). The conclusions are removals with controlled errors, and a limitation of a further absolute-value argument. The surviving correlation is open.

## 1. Average over the original complementary monic

Use $q=729$, $\mathcal M_i$ the monics of degree $i$, $|D|=q^{\deg D}$, $n=s+u$, $.599n<r\le s<.884n$, $\varepsilon=\pm1$. Take the varying-cutoff regimes and the grouped coefficients of the previous note. Retain fixed $g\le r$, with centered divisors $H$ of degree $t$ satisfying $\rho s<t\le g$, $\rho=16501/20000$. We assume $n$ sufficiently large that $u>70\log_q n$. If the range is empty there is no contribution. For $P\in\mathcal M_s$, $B\in\mathcal M_u$ define $Y=BP-\varepsilon$ and
\[
 a_H(B)=\sum_{\substack{E\mid B\\\deg E<60\log_q n}}w_{H,E},\qquad
 D_H(B,P)=a_H(B)\left(\mathbf1_{H\mid Y}-q^{-t}\mathbf1_{(P,H)=1}\right).
\]
Here $w_{H,E}$ is exactly (1) of the progression note, including its normalized cofactor count and the $\mu(E)$ sign. All $H$ are squarefree on support. Then
\[
 V_H(P)=\mathbb E_B D_H(B,P),\qquad
 \|L_{\rm high}\|_2^2=\mathbb E_{P,B,B'}\sum_{H,H'}D_H(B,P)\overline{D_{H'}(B',P)} .
\]
Indeed $E\mid B$ costs $1/|E|$ and the quotient is uniform on the required monics. The center has exactly the same $E$ cost. $B,B'$ are independent given $P$. No absolute values have been introduced in this identity.

## 2. A deletion valid even with a mask on the centered divisors

Set $b_*=\lceil70\log_q n\rceil$, $Y'=B'P-\varepsilon$. In the last expression one can require simultaneously
* $\deg(B-B')\ge u-b_*$, taking $\deg0=-\infty$,
* every two different **positions** in $(P,B,B',Y,Y')$ to have gcd degree $< b_*$.

The excluded terms cost $O_q(n^{-18})$ in squared norm, **even** if the summands have already been restricted to any subset of $H,H'$ (in particular $\deg\gcd(H,H')<\lceil36\log_q n\rceil$). The latter mask comes from the absolute estimate on the fully averaged $V_H$ in the [preceding proof](centered.md). Apply that estimate first, then use the stronger absolute error below for the new exceptional events. No restriction of a previous complete-norm comparison on the original $G,G'$ is used.

To prove the probability estimate, the difference of two uniform monics is uniform in $V_u$. Thus the first exception costs $q^{-b_*}$. The pairs $P,Y$ and $B,Y$ have gcd 1, and likewise for $Y'$. Two independent monics of any lengths have a common divisor of degree $c$ with probability at most $q^{-c}$, by counting the $q^c$ possible divisors. For $B,Y'$ use independence of $B$ from $P,B'$ and note that for each fixed monic divisor of degree $c\le u$, $B'P\equiv\varepsilon$ costs at most $q^{-c}$ conditionally on $P$. Likewise for $B',Y$. Finally a common divisor of $Y,Y'$ divides $B-B'$ since it is prime to $P$. Outside $B=B'$ its degree is $<u$. Given $P$, divisibility of both by a fixed divisor of degree $c\le u$ costs at most $q^{-2c}$ by independent classes. Summing over divisors and degrees gives total exceptional probability $O_q(q^{-b_*})$.

For the weighted estimate, use $|w_{H,E}|\le\tau(E)/|E|$ and sum over **all** monics of degree below $60\log_q n$ to get $|a_H(B)|\ll_q(1+\log n)^2$. Therefore
\[
 A(P,B)=\sum_H |D_H(B,P)|\ll_q (1+\log n)^2(\tau(Y)+n+1).
\]
As in the [logarithmic gcd proof](logarithmic-gcd.md), the product law for $BP$ has density $\tau_u(Y+\varepsilon)$ on uniform $Y$. Hölder gives $\mathbb E_{P,B}\tau(Y)^4\le\binom{n+31}{31}$. On an arbitrary event of probability $p$,
\[
 \mathbb E \mathbf1_{\rm event} A(P,B)A(P,B')
 \le p^{1/2}(\mathbb E A(P,B)^4)^{1/2}
 \ll_q p^{1/2}(1+\log n)^4(n+1)^{31/2}.
\]
For the exceptions above this is $O_q(n^{-19.5}(1+\log n)^4)=O_q(n^{-18})$. In particular these masks can be imposed before the $O(n^7)$ outer costs and square roots. The strict small-gcd inequalities allow small common factors. They do not impose exact coprimality.

What remains includes separated complementary monics with both divisibility hits, the two mixed terms, and the product of centers. For hits $Y=AH,Y'=A'H'$ the exact constraint is
\[
 B'AH-BA'H'=\varepsilon(B-B').
\]
Eliminating $P$ in this equation alone may lose polynomial divisibility. One must still require $B\mid AH+\varepsilon$ and $B'\mid A'H'+\varepsilon$ (either forces the other by the displayed equation). The new typicality conditions do not supply any equidistribution for the two hits.

## 3. A second obstruction, now after numerator summation

Consider $g=r$, $d=e=0$ in the original degree grouping, $r>\rho s$, $2r>n$, and $n$ large. On irreducible $H$ of degree $r$, the full-size term of the new centered kernel has $J=L=E=1$, $w_{H,1}=\mu(H)=-1$ for the actual zero-small-part weight. All $B$ are units modulo $H$. Write $I_H(P)$ for the event $\varepsilon\bar P\bmod H\in\mathcal M_u$ on units, false on nonunits. Then
\[
 V_H(P)=-q^{-r}\left(q^{r-u}\mathbf1_{I_H(P)}-\mathbf1_{H\nmid P}\right).
\]
For $H\ne H'$ prime, these denominators are coprime. For each $H$, $\Pr_P(I_H)=q^{u-r}$ exactly by uniformity modulo $H$ and $\Pr_P(H\mid P)=q^{-r}$. Thus the pointwise absolute product majorant satisfies
\[
 \sum_{H\ne H'\in\mathcal P_r}\mathbb E_P|V_H(P)V_{H'}(P)|
 \ \ge\ q^{-2r}\pi_r(\pi_r-1)(1-2q^{u-r}-2q^{-r})
 \ \gg_q r^{-2}.
\]
The lower estimate uses just simultaneous nonhits on units. This rules out bounding the remaining squared-norm target by taking absolute values **inside the $P$ average** for each pair, even after summing all primitive numerators. It does not control the sum of absolute covariances after the $P$ average. It gives no lower bound on the signed norm or the signed scalar.

A precise interpretation of the isolated centered prime sector is possible. Let
\[
 W(P)=\mathbb E_B\mathbf1_{\{BP-\varepsilon\ \mathrm{has\ a\ degree}\ r\ \mathrm{prime\ factor}\}},
 \qquad \lambda=\pi_r q^{-r}.
\]
There is at most one such factor by $2r>n$, and $\mathbb E_P W=\lambda$. Since $s<2r$,
\[
 \sum_{H\in\mathcal P_r}V_H(P)=-(W(P)-\lambda)-q^{-r}\#\{H\in\mathcal P_r:H\mid P\}.
\]
Consequently this sector's squared norm equals $\operatorname{Var}_P W+O(q^{-r})$. Its equal-prime contribution is $O_q(q^{-u}/r)$ by the individual second moments. For the coprime prime pairs the missing cancellation is therefore a variance problem to exponential accuracy in this regime. The prime component alone is not the complete Möbius norm. Composite terms and correlations between components have not been controlled by this calculation.

## Scope

The numerical targets in the preceding note are sufficient, not necessary. The bounds here remove thin exceptional sets and explain why signs still matter after regrouping. They leave the scalar conjecture unresolved. The only dependencies are the explicitly stated coefficient bound/identity and elementary divisor counts in the linked proofs. No external theorem is used for these additional estimates.
