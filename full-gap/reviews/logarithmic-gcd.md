> **Informal audit or independent derivation · no formal certification.** [Scope and assumptions](../README.md) · [Original hashes and edits](../SOURCES.tsv) · [Reproduction](../CHECKS.md). Line numbers and digest references refer to the original records.

# Logarithmic gcd cutoff for the signed Fourier correlation

**Independent addendum, 16 December 2026.** By summing the reduced numerators before taking absolute values one can lower the cutoff for the degree of the common divisor from about $2g-n$ to $50\log_q n$. This argument also handles $g=r$. It does not bound the residual small-gcd signed sum by $o(1)$ at the required normalization.

## Exact statement

Use $q=729$, $\mathcal M_i$ the monics of degree $i$ over $\mathbb F_q$, $|D|=q^{\deg D}$ and monic divisors throughout. Let $1\le u<r\le s,\ n=s+u$, $\varepsilon=\pm1$, $0\le g\le r$. Take $|\alpha_Q|\le1$ supported on squarefree $Q\in\mathcal M_r$. For squarefree $G\in\mathcal M_g$, put
\[
 c_G(X)=\prod_{\pi\mid G}(|\pi|\mathbf1_{\pi\mid X}-1)
       =\sum_{H\mid G}\mu(G/H)|H|\mathbf1_{H\mid X}.
\]
For $P\in\mathcal M_s$ define
\[
 U_G(P)=q^{-r}\sum_{\substack{Q\in\mathcal M_r\\G\mid Q}}\alpha_Q
 \left(\mathbb E_{B\in\mathcal M_u}
    \mathbf1_{(B,Q)=1}\,c_G(BP-\varepsilon)
 -\frac{\phi(Q)}{|Q|}\frac{\mu(G)}{\phi(G)}c_G(P)\right).
 \tag{1}
\]
Expectations use the full monic denominator. This is the whole contribution at **one reduced denominator** of the nonzero inverse packet in the [signed second-moment problem](signed-remainder.md). Indeed summing primitive $A\bmod G$ with the monic phase gives $c_G(P-\varepsilon\bar B)=c_G(BP-\varepsilon)$ when $B$ is a unit. The second term subtracts the original zero mode. Explicitly this follows by multiplying formula (1) of the [residue transform](reduced-denominator.md) by $\mathbf e(AP/G)$ and summing $A$. It retains $\mathbf e(AT^s/G)$ when $P=T^s+p$. Do not require $(P,Q)=1$ after this projection.

The squared norm is $\mathcal N_g=\mathbb E_P|\sum_G U_G(P)|^2$. For every integer $0\le c\le g$ the following **absolute bound after the numerator sums** holds:
\[
 \boxed{\quad
 \sum_{\substack{G,G'\ \mathrm{squarefree},\ \deg G=\deg G'=g\\
                 \deg\gcd(G,G')=c}}
       \mathbb E_P|U_G(P)U_{G'}(P)|
 \ \le\ 2q^{-c}+2(c+1)q^{-\min(c,u)}\binom{n+31}{31}.
 \quad} \tag{2}
\]
It includes coincident fractions and coincident denominators. It does not apply to arbitrary subsets of numerator pairs in a bin.

## Proof

Fix $D\in\mathcal M_c$ and let $F_D(P)=\sum_{G:D\mid G,\deg G=g}|U_G(P)|$ with squarefree $G$. By positivity the left side of (2) is bounded by $\sum_{D\in\mathcal M_c}\mathbb E_P F_D(P)^2$. The same bound applies to pairs whose gcd has any divisor of degree $c$, whether or not that divisor is their full gcd.

Write $X=BP-\varepsilon\in\mathcal M_n$ and $\tau$ for the divisor count. The subtracted part inside (1) has modulus at most 1 since $|c_G(P)|\le\phi(G)$. Each $G$ has $q^{r-g}$ multiples $Q$. For a fixed $X$,
\[
 q^{-g}\sum_{G:D\mid G,\ \deg G=g}|c_G(X)|
 \le \sum_{H\mid X}\frac{|H|}{|[D,H]|}
 =q^{-c}\sum_{H\mid X}|(D,H)|
 \le q^{-c}\tau(X)|(D,X)|.
\]
The left sum is over squarefrees. The lcm count may be zero if its degree exceeds $g$, which only helps. This proves
\[
 F_D(P)\le q^{-c}\left(1+\mathbb E_B \tau(X)|(D,X)|\right).
\]
For fixed $P$, a divisor $J\mid D$ can divide $X$ only if $(J,P)=1$. If possible it fixes one unit class of $B$ modulo $J$. Thus
\[
 \mathbb E_B |(D,X)|\le\sum_{J\mid D}|J|\Pr_B(J\mid X)
 \le\tau(D)\max(1,q^{c-u}).
\]
Here the probability equals $|J|^{-1}$ when $\deg J\le u$ and the class exists, and is at most $q^{-u}$ otherwise. Weighted Cauchy gives
\[
 F_D(P)^2\le2q^{-2c}\left(
  1+\tau(D)\max(1,q^{c-u})\mathbb E_B\tau(X)^2|(D,X)|\right).
\]
Now sum over $D$ **before** bounding the other gcd. For fixed $X$ the needed inequality is
\[
 \sum_{D\in\mathcal M_c}\tau(D)|(D,X)|
 \le \sum_{\substack{J\mid X\\\deg J\le c}} |J|\sum_{\substack{D\in\mathcal M_c\\J\mid D}}\tau(D)
 \le q^c(c+1)\sum_{J\mid X}\tau(J)
 \le q^c(c+1)\tau(X)^2 .
\]
Indeed $\tau(JD')\le\tau(J)\tau(D')$, $\mathbb E_{\mathcal M_i}\tau=i+1$, and each divisor of $X$ has at most $\tau(X)$ divisors. Consequently the total is at most
\[
 2q^{-c}+2(c+1)q^{-\min(c,u)}\mathbb E_{B,P}\tau(BP-\varepsilon)^4 .
\]
The law of $BP$ is not uniform. Denote by $\tau_u$ the number of degree-$u$ monic divisors. Exact factorization counting and Hölder give
\[
 \mathbb E_{B,P}\tau(BP-\varepsilon)^4
 =\mathbb E_{X\in\mathcal M_n}\tau(X)^4\tau_u(X+\varepsilon)
 \le\mathbb E_{\mathcal M_n}\tau(X)^5
 \le\binom{n+31}{31}.
\]
In the first inequality use translation invariance of the full monic mean, $\tau_u\le\tau$, and exponents $5/4,5$. For the last, $(e+1)^5\le\binom{e+31}{31}$ for every local exponent $e$. The consecutive-ratio test reduces to $(1+x)^5\le1+31x$ for $0\le x\le1$, which follows by the binomial theorem. The ordered 32-fold divisor function has the displayed mean by counting compositions of $n$ into 32 nonnegative parts. This proves (2).

## Consequences and precise open sum

Take the [signed snapshot](signed.md) dual retention, A or B, so $u>.116n$ and the retained $g$ satisfy $g=r-o(n)$. For $c_0=\lceil50\log_q n\rceil$, the total contribution in squared norm from $c\ge c_0$ is bounded in absolute value by
\[
 O\big((n+1)^{33}q^{-\min(c_0,u)}\big)=O_q(n^{-17})
\]
for sufficiently large $n$. This includes the equality cutoff. The bound uses at most $n+1$ lengths, without needing a geometric improvement. The diagonal $G=G'$ is included for large $n$. For the remaining correlation define the real sum
\[
 \mathcal C_g=
 \sum_{\substack{G,G'\ \mathrm{squarefree},\ \deg G=\deg G'=g\\
                  \deg\gcd(G,G')<c_0}}
 \mathbb E_P U_G(P)\overline{U_{G'}(P)}.
 \tag{3}
\]
Then $\mathcal N_g=\mathcal C_g+O_q(n^{-17})$. The pair mask depends only on $G,G'$, so Parseval identifies precisely the same correlation as in the earlier note with the smaller cutoff, including the monic phases. Absolute values are taken in (2) **after summing all primitive numerators at each denominator**. This is consistent with the [exponential lower bound](fourier-bin.md) for taking absolute values before those sums.

A uniform upper bound $\mathcal C_g\ll_q n^{-16}$ for the actual grouped coefficients would still suffice, by square roots and $O(n^7)$ exterior costs. This bound is open. The moment argument above by itself gives only a polynomial majorant at $c=0$. At the sample $g=r=.68n,s=.72n$, the cutoff shrinks from $.36n+O(\log n)$ to $O(\log n)$, while coprime pairs of different denominators remain. There is no diagonal-density shortcut for those pairs. The weaker required scalar assertion remains $\mathcal V_n=o(1)$.

This proof was developed after freezing the earlier review, and is independent of the other worker's complementary-divisor dispersion estimates. It uses only the exact Fourier projection, elementary counts, Cauchy and Hölder. The accompanying test over $\mathbb F_3$ checks identities and overcounts on small degrees only.
