> **Informal audit or independent derivation · no formal certification.** [Scope and assumptions](../README.md) · [Original hashes and edits](../SOURCES.tsv) · [Reproduction](../CHECKS.md). Line numbers and digest references refer to the original records.

# The cost of discarding phases inside Fourier bins

**Independent proof, frozen v1, 16 December 2026.** This is a limitation of a specific absolute-value estimate. It gives no lower bound on the signed average or the prime-pair discrepancy. It needs no geometric theorem. The proof is self-contained apart from elementary finite-field polynomial arithmetic.

## 1. Statement and normalization

Let $q=729$, $R=\mathbb F_q[T]$, $\mathcal M_i$ the monic polynomials of degree $i$, $V_i$ the polynomials of degree below $i$ including zero, and $\mathcal P_i$ the monic irreducibles of degree $i$. All divisors are monic. Take integers
\[
 1\le u<r\le s,\qquad r\ge 2u,\qquad n=s+u,\qquad m=r-u.
\]
The exponentially growing conclusion uses $2r-n$ bounded below by a positive multiple of $n$. Write $|X|=q^{\deg X}$, $\varepsilon=\pm1$, and $\mathbf e(x)=\exp(2\pi i\,\mathrm{Tr}_{q/3}([T^{-1}]x)/3)$. The bar denotes inversion modulo $Q$ on units. For squarefree $Q\in\mathcal M_r$ and $P\in\mathcal M_s$ the sum of the **nonzero** inverse modes with monic projection weights is
\[
 K_Q^*(P)=\mathbf1_{(Q,P)=1}
 \sum_{0\ne W\in V_m}\mathbf e\left(\varepsilon W\bar P/Q-([T^{m-1}]W)/T\right)
 =\mathbf1_{(Q,P)=1}\left(q^m\mathbf1_{\varepsilon\bar P\bmod Q\in\mathcal M_u}-1\right).
\]
For the equality, the annihilator of $V_m$ under the residue pairing mod $Q$ is $V_u$. The pairing is perfect by testing the leading term against the complementary monomial times all field scalars. The scalar shift is the contribution of $T^u$. The $-1$ removes $W=0$.

Let $|\alpha_Q|,|\beta_P|\le1$, with $\alpha$ zero on nonsquarefree $Q$ and $|\alpha_Q|=1$ on every $Q\in\mathcal P_r$. This includes the unsieved Möbius weights and the $d=e=0$ group with $\alpha=\mu R_z$ whenever $z\le r$, where $R_z$ excludes factors of degree $<z$. The full signed normalization is
\[
 q^{-r-s}\sum_{Q\in\mathcal M_r,P\in\mathcal M_s}\alpha_Q\beta_P K_Q^*(P).
\]
We study only the Fourier projection at full reduced denominator, i.e. fractions $A/Q$ with $A\in V_r,(A,Q)=1$. Its normalized coefficient before the monic translate is
\[
 c_Q(A/Q)=q^{-r}\sum_{x\in V_r}K_Q^*(x)\mathbf e(-Ax/Q)
\]
using the same residue kernel on $x$. For $\xi(A/Q)=([T^{-i}]{}(A/Q))_{1\le i\le s}\in\mathbb F_q^s$, the expansion at $P=T^s+p$ contributes
$\mathbf e(AT^s/Q)c_Q(A/Q)$ to the bin $\xi(A/Q)$ on $p\in V_s$. This phase is part of the signed coefficient. Distinct fractions can have the same first $s$ digits.

Cauchy against $\beta$ and normalized Parseval bound the absolute signed contribution of this projection by $\|\beta\|_{2,\mathrm{av}}$ times
\[
 \left(\sum_\xi
 \left|q^{-r}\sum_{Q,A:\,\xi(A/Q)=\xi}^{\rm full}
    \alpha_Q\mathbf e(AT^s/Q)c_Q(A/Q)\right|^2\right)^{1/2},
 \qquad
 \|\beta\|_{2,\mathrm{av}}^2=q^{-s}\sum_{P\in\mathcal M_s}|\beta_P|^2.
\]
Discarding phases **inside** these bins by the triangle inequality changes the second factor to the absolute majorant $\mathcal B$ given by
\[
 \mathcal B^2=\sum_{\xi\in\mathbb F_q^s}
 \left(q^{-r}\sum_{Q,A:\,\xi(A/Q)=\xi}^{\rm full}
              |\alpha_Qc_Q(A/Q)|\right)^2. \tag{1}
\]
There is no extra $q^{-s}$ in this sum over frequencies. Define $\mathcal B_{\rm pr}$ by keeping only degree-$r$ primes $Q$ in (1), and $D_q(u)=\max_{\deg F\le4u,F\ne0}\tau(F)$ with $\tau$ the monic divisor count.

**Proposition.** Under the stated hypotheses,
\[
 \boxed{\quad \mathcal B^2\ \ge\ \mathcal B_{\rm pr}^2\
 \ge\frac{q^{2r-n}}{512\,r^3\,((q-1)D_q(u)+3)}
 =q^{2r-n-o_q(n)}\quad} \tag{2}
\]
where the last expression describes exponential order of the displayed lower bound. At $r=.68n,s=.72n$, for $25\mid n$, this is $q^{.36n-o_q(n)}$ on the squared scale or $q^{.18n-o_q(n)}$ on the norm scale. If $\beta=\mu$ or $\mu R_z$ with $z\le s$, the factor $\|\beta\|_{2,\mathrm{av}}^2$ is at least $1/(2s)$. Thus even the actual long-side norm in this argument cannot provide the missing exponential saving.

## 2. Exact prime energy

Fix $Q\in\mathcal P_r$. For $A\ne0$ the complete additive sum over units of $R/Q$ is $-1$. Every monic $B$ of degree $u$ is a unit. Therefore
\[
 c_Q(A/Q)=v_Q(A)+q^{-r},\qquad
 v_Q(A)=q^{-u}\sum_{B\in\mathcal M_u}\mathbf e(-\varepsilon A\bar B/Q).
\]
At $A=0$ the true constant is $q^{-r}$. The kernel has $q^u$ values $q^m-1$, $q^r-1-q^u$ values $-1$, and a zero at the nonunit. Parseval gives
\[
 \sum_{A\in V_r\setminus\{0\}}|c_Q(A/Q)|^2
  =q^{r-u}-1-q^{-r}-q^{-2r}\ge\tfrac12 q^{r-u}.
\]
Let $S_i$ denote the sum of $|c_Q(A/Q)|^i$ over all such primes and nonzero $A$. From $\sum_{d\mid r} d\#\mathcal P_d=q^r$, the proper-divisor contribution is at most $\sum_{d\le r/2}q^d\le q^r/2$ here. Thus
\[
 S_2\ge q^{2r-u}/(4r). \tag{3}
\]

## 3. Upper fourth moment without any cancellation hypothesis

Extend $v_Q$ to $A=0$ by its defining sum. Orthogonality gives
\[
 \sum_{Q\in\mathcal P_r}\sum_{A\in V_r}|v_Q(A)|^4
  =q^{r-4u}\#\{(Q,B_1,\ldots,B_4):\
       B_1^{-1}+B_2^{-1}=B_3^{-1}+B_4^{-1}\pmod Q\},
\]
with all $B_i\in\mathcal M_u$. The complete fourth moment includes the zero numerator, which is why the size condition $r\ge2u$ is useful.

* If the equality already holds in $\mathbb F_q(T)$, fix $B_1,B_2$ and write their reciprocal sum as $a/b$. One may take $a=B_1+B_2\ne0$ because the characteristic is odd and both are monic, and $b=B_1B_2$. Then $(aB_3-b)(aB_4-b)=b^2$. The first factor is a monic divisor up to a nonzero scalar. It fixes the second and hence both $B_3,B_4$ uniquely if they exist. This permits at most $(q-1)D_q(u)q^{2u}$ quadruples, each allowing at most $q^r$ primes.
* Otherwise clearing denominators gives a nonzero polynomial of degree at most $3u$. It has at most $\lfloor3u/r\rfloor\le 2$ distinct prime divisors of degree $r$. This bound is deliberately loose. There are at most $q^{4u}$ quadruples.

Using $|x+y|^4\le8(|x|^4+|y|^4)$ and at most $q^{2r}$ terms in the correction $q^{-r}$ gives
\[
 S_4\le8\big((q-1)D_q(u)q^{2r-2u}+2q^r+q^{-2r}\big)
 \le8((q-1)D_q(u)+3)q^{2r-2u}. \tag{4}
\]
The last inequality uses $r\ge2u$. To check subexponentiality including repeated factors, split the primes of any $F$ of degree at most $4u$ at $\lfloor(\log_q(2+n))/2\rfloor$. There are $O_q(\sqrt n)$ possible small primes, with at most $4n+1$ choices each for a divisor exponent. The total multiplicity of the larger primes is $O_q(n/\log(2+n))$, giving at most $2^{O_q(n/\log(2+n))}$ choices there. Hence $D_q(u)=q^{o_q(n)}$.

## 4. Bin count and interpretation

Hölder gives $S_1^2\ge S_2^3/S_4$. There are at most $q^s$ bins, so Cauchy in the lower-bound direction gives
\[
 \mathcal B_{\rm pr}^2\ge q^{-2r-s}S_1^2
 \ge q^{-2r-s}\frac{(q^{2r-u}/(4r))^3}{8((q-1)D_q(u)+3)q^{2r-2u}} .
\]
This is (2) because $s+u=n$. Adding more moduli to the absolute majorant only increases it. Even Cauchy using the exact number of entries in each bin gives an upper estimate at least as large as (1), since $(\sum |x_i|)^2\le \#\{i\}\sum|x_i|^2$.

For $s<2r$ the usual multiplicity and energy upper bound has squared exponential order $q^{2r-n}$ here. In detail, fixing one full fraction, all denominators of length $r$ in its bin satisfy $s-r$ independent scalar conditions by testing against $Q' V_{s-r}$, and each denominator gives at most one numerator. Thus multiplicity is at most $q^{2r-s}$. Per squarefree $Q$ the full reduced energy is at most $q^{r-u}+1$ by the residue kernel and Parseval. Substitution in (1) gives $\mathcal B^2\le q^{r-s}(q^{r-u}+1)$. In particular on the example patch the exponential order of this method is sharp. Both $r>2u$ and $2r>n$ hold strictly on an open neighborhood of $(.68,.72)n$ inside the transfer remainder.

This argument concerns **the absolute majorant** after Cauchy and Fourier expansion at the full denominator. It does not constrain cancellation inside a bin, against $\beta$, between degree groups or between different denominators. Nor does it give a lower bound on any signed $\mathcal T$, on the true prime-pair error, or on an individual inverse frequency. It is compatible with the full asymptotic.

## Provenance and checks

This proof addresses the [inverse expansion](../notes/inverse-averages.md), SHA-256 `2429d700d17dd08d1f0883365e92a51584cd9d6f6a930b7c9afeed2059a405be`, and [signed continuation](../notes/signed-denominators.md), SHA-256 `4f2fa3455d49a68f004437e4043e9443b20e3f2e58a74c945f04b01c9e9d1991`. The separate [reduced-denominator proof](reduced-denominator.md) has SHA-256 `0d9709c78df44a6575a5625ff80fe62a6e2c0df9e526d415c9aeae46518c8ea0`. The manifest covers the frozen files here. Finite tests over the prime field check identities only. They do not establish the lower bound for growing parameters.
