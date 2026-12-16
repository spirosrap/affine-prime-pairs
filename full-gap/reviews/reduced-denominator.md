> **Informal audit or independent derivation · no formal certification.** [Scope and assumptions](../README.md) · [Original hashes and edits](../SOURCES.tsv) · [Reproduction](../CHECKS.md). Line numbers and digest references refer to the original records.

# Reduced denominators in the inverse-class sum at q = 729

**Independent lemma, fixed version 1, 16 December 2026 UTC.** This note is self-contained. The proof uses finite Fourier analysis and counting. It concerns the entire sum of **nonzero** inverse modes with the monic projection weights. No asymptotic for prime pairs is claimed.

**Result.** For a fixed degree group, project separately onto fractions of reduced denominator degree $g$. After averaging over moduli the multiplicity loss is governed by $\min(g,s-g)$ in place of $\min(g,s-r)$. All $g\le n/2-\eta n$ for fixed $\eta>0$ can be removed with exponential saving, including $s=r$. With the polynomial costs of the original reduction, even $g\le n/2-(6+\epsilon)\log_q n$ can be removed with error $o(1)$ for each $\epsilon>0$. The argument does not save at $g=n/2$. The constant dual coefficient after zero-mode subtraction is generally nonzero.

## 1. Exact scope and normalizations

Work over $\mathbb F_q[T]$, $q=729$, with monic divisors, $|Q|=q^{\deg Q}$, $\mathcal M_i=T^i+V_i$, $V_i=\{\deg<i\}$. Write $\mathbf e(x)=\exp(2\pi i\,\mathrm{Tr}_{q/3}([T^{-1}]x)/3)$. The pairing against $V_s$ detects precisely the first $s$ negative Laurent coefficients. Scalar multiples of each monomial are essential since $\mathrm{Tr}_{729/3}(1)=0$.

Let $0<u<r\le s$, $n=s+u$, $m=r-u$, $\varepsilon=\pm1$. The exponential and global error claims below use $.599n<r\le s<.884n$, hence $u>.116n$ and $s-u>.198n$. In the continuation, fix $j,k$ in $(.599n,.864n)$ and sieve degrees $0\le d,e\le n/50$. Set $r=\min(j+d,k+e)$ and $s=\max(j+d,k+e)$. Group $DC,EZ$ by these lengths with $D,E$ squarefree on primes of degree $<z$, $C,Z$ squarefree on primes of degree $\ge z$, $z=\lceil\delta n\rceil$, $0<\delta\le10^{-5}$ fixed. The split on either side is unique. The coefficients including sieve weights and signs have modulus at most one. The inverse reciprocity identity changes $\varepsilon$ on exchanging the variables, as the residue of $W/(PQ)$ at $T^{-1}$ is zero for $W\in V_m$. The normalization $q^{-j-k-d-e}=q^{-r-s}$ includes the sieve divisor weights in the denominator.

More generally take any $|\alpha_Q|,|\beta_P|\le1$ with $\alpha$ supported on squarefree monics of degree $r$ and $\beta$ on degree $s$ monics. Consider
\[
 \mathcal T^*=q^{-r-s}\sum_{Q\in\mathcal M_r,P\in\mathcal M_s}
 \alpha_Q\beta_P K_Q^*(P),\qquad
 K_Q^*(P)=\mathbf1_{(P,Q)=1}
 \sum_{0\ne W\in V_m}\mathbf e\left(\frac{\varepsilon W\bar P}{Q}-
 \frac{[T^{m-1}]W}{T}\right).
\]
Inverses are taken on units only. By orthogonality the kernel is
\[
 K_Q^*(P)=\mathbf1_{(P,Q)=1}\left(q^m\mathbf1_{\varepsilon\bar P\bmod Q\ \in\mathcal M_u}-1\right).
\]
Indeed the annihilator of $V_m$ modulo $Q$ is $V_u$, and $T^u$ produces the scalar in the phase. The subtraction removes exactly $W=0$.

## 2. Fourier coefficient and constant term

Use the Fourier expansion in $P$ with positive phase $\mathbf e(AP/G)$ at reduced fractions $A/G$, $G\mid Q$, $g=\deg G$, $A\in V_g$, $(A,G)=1$. Use $0/1$ for the constant. The coefficient is
\[
 c_Q(A/G)= q^{-u}\sum_{\substack{B\in\mathcal M_u\\(B,Q)=1}}
 \mathbf e(-\varepsilon A\bar B/G)
 -\frac{\phi(Q)}{|Q|}\frac{\mu(G)}{\phi(G)}. \tag{1}
\]
This follows by averaging over the $|Q|$ residues. The substitution $P=\varepsilon\bar B$ gives the first term. For the subtracted unit indicator, reduction onto units modulo $G$ has fibers $\phi(Q)/\phi(G)$ and the complete additive unit sum is $\mu(G)$ by the nontrivial local characters and CRT. The translate from $P=T^s+p$, $p\in V_s$, contributes the phase $\mathbf e(AT^s/G)$, which must stay in the signed sum even when frequencies on $V_s$ coincide.

For $G=1$ inclusion-exclusion gives exactly
\[
 c_Q(0)=\sum_{\substack{J\mid Q\\\deg J\le u}}\frac{\mu(J)}{|J|}
       -\frac{\phi(Q)}{|Q|}
       =-\sum_{\substack{J\mid Q\\\deg J>u}}\frac{\mu(J)}{|J|}.
\]
For irreducible $Q$ of degree $r>u$ this is **$q^{-r}$**, of positive sign. Only the leading terms cancel. In general $|c_Q(0)|\le\tau(Q)q^{-u-1}$, with $\tau(Q)$ the divisor count. This edge case is harmless. It would invalidate an exact vanishing assertion.

## 3. Energy per divisor

Let $E_Q(G)=\sum_{A\bmod G}^{*}|c_Q(A/G)|^2$ over reduced numerators. Then
\[
 E_Q(G)\le
 \begin{cases}
 4\tau(Q)^2 q^{2(g-u)}, & g\le u,\\
 4q^{g-u}, & g>u .
 \end{cases} \tag{2}
\]
For $g>u$, extend the first term of (1) to all numerators. Parseval and injectivity of eligible $B$ modulo $G$ give energy at most $q^{g-u}$. The second term has energy at most 1. Use the triangle inequality in $\ell^2$.

For $g\le u$, expand the exclusion of primes in $Q/G$ by $J\mid Q/G$, $l=\deg J$. Squarefreeness gives $(J,G)=1$. The subtracted coefficient is the sum of $\mu(J)q^{-l}\mu(G)q^{-g}$ over those $J$. For $l\le u-g$, the corresponding $B=JB'$ are uniform via $B'\in\mathcal M_{u-l}$ modulo $G$ before imposing the unit condition, so their contribution cancels exactly. For $u-g<l\le u$, the $\ell^2$ norm of the first contribution is at most $q^{-l}q^{(g-u+l)/2}\le q^{g-u}$ by the preceding injectivity calculation. For $l>u$ it is zero. In both short cases the subtracted vector has norm at most $q^{-l}q^{-g/2}\le q^{g-u}$. Summing norms and squaring proves (2). Uniformly here $\tau(Q)=q^{o_q(n)}$ by squarefreeness and splitting primes at $\lfloor(\log_q n)/2\rfloor$.

## 4. Count collisions at the reduced degree

Let $\mathcal T_g^*$ denote the part of $\mathcal T^*$ from degree $g$ **before** adding the different denominators in each Fourier bin. For fixed $g$, the number of triples $(Q',G',A')$ with the same first $s$ digits as $A/G$ is at most
\[
 q^{r-\min(g,s-g)}. \tag{3}
\]
In fact, multiply the coincident fractions by $G'v$ for $v\in V_{s-g}$. Their $T^{-1}$ coefficients still agree since $\deg(G'v)<s$. Thus $[T^{-1}]{}(A/G)G'v=0$ for all such $v$. These are affine linear conditions on the $g$ free coefficients of the monic $G'$. Their rank is $\min(g,s-g)$ because $A$ is a unit, the pairing modulo monic $G$ is perfect and the image of $V_{s-g}$ modulo $G$ has that dimension. For each $G'$ at most one $A'$ works since $g\le s$. Finally there are $q^{r-g}$ monic multiples $Q'$ of degree $r$ per $G'$. The same count holds trivially at $g=0$. This is the improvement over imposing constraints only on the ambient degree-$r$ modulus.

Cauchy in $p=P-T^s$, Parseval, then Cauchy within each bin using (3) give
\[
 |\mathcal T_g^*|^2
 \le q^{-\min(g,s-g)}q^{-r}
 \sum_{Q\ {\rm supported}}\ \sum_{\substack{G\mid Q\\\deg G=g}} E_Q(G). \tag{4}
\]
The average count of degree-$g$ divisors is **at most 1** with denominator $q^r$, by counting all factorizations $Q=GJ$. Consequently
\[
 |\mathcal T_g^*|^2\le
 \begin{cases}
 q^{2(g-u)-\min(g,s-g)+o_q(n)}, & g\le u,\\
 4q^{g-u-\min(g,s-g)}, & g>u .
 \end{cases} \tag{5}
\]
For $g\le u$, the worst exponent without the $o(n)$ is $-\min(u,s-u)$. For $u<g\le s/2$ the exponent is $-u$. For $g>u$ and $g>s/2$ the **norm** is at most $2q^{g-n/2}$. For any real cutoff $b\le n/2$ the sum of the norms for $g\le b$ is therefore
\[
 \ll_q q^{-.058n+o_q(n)}+q^{\lfloor b\rfloor-n/2}.
\]
The last sum is geometric. There are $O(n^2)$ marked degree pairs, $O(n^2)$ sieve degree pairs and an exterior $n^2$ with bounded smooth weights. This proves both cutoffs stated above, even with equal lengths. At $g=r$ the squared exponent is $2r-n>.198n$. There is no saving there. For $(r,s)=(.68,.72)n$ the previous threshold $u+(s-r)=.32n$ rises to just below $.50n$, leaving the full $.68n$ denominator.

This is a decomposition by the **dual variable of $P$**. It uses all $W\ne0$ simultaneously. Do not subtract another set of $W$ without accounting for the intersection. The proof gives no cancellation for arbitrary truncations of the original $W$ sum at the same denominator cutoff.

## 5. Exact inputs and finite diagnostics

The frozen text this improves is [the continuation through §5](../notes/inverse-averages.md), lines 155–227, SHA-256 `2429d700d17dd08d1f0883365e92a51584cd9d6f6a930b7c9afeed2059a405be`. Its [checkpoint](../notes/frozen-base.md) has SHA-256 `1e3061752abe2a8d83f1203ed3cb853f387b9109429ffa279004fc3fed7039c7`. See the full input manifest and this note's manifest.

[checks.py](../checks/early/reduced-denominator-lemma/checks.py) records exact finite diagnostics. The code compares direct transforms with (1) using integer coefficients in the third cyclotomic ring for both signs over $\mathbb F_3$ at $(r,s,u)=(3,3,1),(3,4,1),(3,4,2),(4,4,2),(4,5,2)$. It checks (2), (3), the prime constant and prime energy. A separate $\mathbb F_{729}$ computation checks trace detection only. Small lengths probe algebra, including lengths outside the asymptotic regime. They neither validate the growing-parameter estimates nor establish a prime-pair limit. The proof is in sections 1–4 above.
