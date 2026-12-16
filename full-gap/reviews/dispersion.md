> **Informal audit or independent derivation · no formal certification.** [Scope and assumptions](../README.md) · [Original hashes and edits](../SOURCES.tsv) · [Reproduction](../CHECKS.md). Line numbers and digest references refer to the original records.

# Review of the centered-divisor snapshot and auxiliary estimates

**16 December 2026. Verdict.** I obtain the centered identity, the stated complete-norm estimates and their compatibility comparison, with the stated support restrictions. The estimates in (6) and (7) have much narrower scope than (12). Neither proves the required signed cancellation. The [separate progression argument](centered.md) discards more terms for the actual paired scalar. It cannot be substituted into the complete-norm comparison.

Both scripts, rerun with Python 3.9.6 and bytecode disabled from the confirmed copy, matched the expected output byte for byte. The center run has 3,078 phased reconstructions, 1,160 failures on dropping the translate phase, 45 repeated-modulus tests and 18 conditional CRT cases. The switch run has 45 overlapping $A,J$ hits per sign and 7,827 overflow patterns. These are finite algebra or combinatorial checks. The arguments for growing $n$ follow below.

## 1. Norm and phase

Use $\mathcal M_i=T^i+V_i$ over $\mathbb F_{729}$, all divisors monic, $|D|=q^{\deg D}$, and normalized means. For $1\le u<r\le s$, $n=s+u$, use squarefree $Q$ of degree $r$, $P=T^s+p$, and $\varepsilon=\pm1$. The lifted coefficient of the nonzero inverse packet at a full reduced numerator is
\[
 q^{-u}\sum_{B\in\mathcal M_u,(B,Q)=1}\mathbf e(-\varepsilon A\bar B/Q)-\mu(Q)q^{-r}.
\]
This is the residue transform before multiplying by $\mathbf e(AT^s/Q)$. The full phase is necessary in the equality for the norm. Testing against the entire coefficient field is necessary since $\mathrm{Tr}_{729/3}(1)=0$. The kernel is extended by zero off units before Fourier expansion. The full projection at one denominator may be nonzero on nonunits. Reinserting $(P,Q)=1$ in an individual projection is invalid. For irreducible $Q$ the nonzero-numerator correction has positive sign and the dual constant is $q^{-r}$. The normalized Parseval identity uses counting measure on bins and a $q^{-r}$ on the sum over $Q$, with no further $q^{-s}$ outside the squared bin sum.

The absolute-bin lower bound reviewed in §1 of the snapshot is consistent with the [standalone obstruction](fourier-bin.md). It requires prime saturation and $r\ge2u$. The norm with signed bin entries can be much smaller. In particular (6) and that lower bound concern different quantities. At $2r=n$ the displayed absolute lower bound has no positive exponential rate.

## 2. Repeated auxiliary moduli in (2)

For integer $0\le v<s$, $0\le t\le s$, each degree-$t$ monic $D$ may have repeated factors and has its own unit $b_D$. Put $Y_D(P)=|D|\mathbb E_{F\in\mathcal M_v}\mathbf1_{FP\equiv b_D\bmod D}-\mathbf1_{(P,D)=1}$. Uniformity gives $Y_D=0$ at $t\le v$, including equality. For $t>v$ the proposed estimate holds for all weights independent of $P,F$, with $|w_D|\le W$:
\[
 \left\|\sum_D\frac{w_D}{|D|}Y_D\right\|_2
 \le 2W(s+1)^6\left(q^{-\min(v,s-v)/2}+q^{t-(s+v)/2}\right).
\]
The sum uses **all** moduli of that degree with weights permitted to vanish. This is not a uniform single-modulus square-root estimate after removing $1/|D|$.

* Multiplication by $b_D$ and inversion permute units. Reduction of units from $D$ to $G\mid D$ is surjective with constant fiber size even at unequal powers, by local lifting and CRT. For primitive $A$ the complete additive sum over units of $G$ is $\mu(G)$ by divisor inversion. Thus the subtracted coefficient is $\phi(D)\mu(G)/(|D|\phi(G))$. Repeated $G$ can make this zero.
* For $g=\deg G>v$ the eligible $F$ inject modulo $G$, giving squared energy $\le4q^{g-v}$. For $g\le v$ first impose the units of $G$ and expand **only primes of $D$ outside $G$**. Using all divisors of $D/G$ as though coprime to $G$ would be wrong. Each selected $J$ of length $l\le v-g$ cancels exactly against the corresponding unit mean by uniformity. At $v-g<l\le v$, the hit vector has norm at most $q^{-l}q^{(g-v+l)/2}\le q^{g-v}$ by injectivity. Above $v$ only the subtracted vector remains. It has norm $\le q^{-l}$, so energy is at most $4\tau(D)^2q^{2(g-v)}$. This includes $g=v$ and $g=0$.
* The bin multiplicity at a fixed $g$ is bounded by $q^{t-\min(g,s-g)}$ by imposing the tests $[T^{-1}]{}(A/G)G'w=0$, $w\in V_{s-g}$, then counting multiples. This uses the perfect additive pairing, not that $G$ is squarefree. For small $g$ the average of the energy over $D$ after summing divisors loses at most $\mathbb E\tau(D)^3\le\binom{t+7}7\le(t+1)^7$. For large $g$ the mean number of divisors of degree $g$ is exactly 1. Taking roots gives exponents $g-v-\min(g,s-g)/2$ for $g\le v$, and $(g-v-\min(g,s-g))/2$ for $g>v$. Maximizing the first at $g=v$, splitting the second at $s/2$, and summing at most $s+1$ lengths proves the stated bound. Even the small-degree factor is at most $2W(s+1)^{9/2}$. The stated 2 and power 6 suffice. At $v=0$ the first term need not decay. At $2t=s+v$ the second term equals one. A fixed one-degree gap below that boundary does not by itself pay polynomial costs.
* For the alternate CRT calculation the lcm must have degree at most $s$. Conditioning on the common residue modulo the gcd makes the two lifts independent, including at equality by the unique monic lift. If the gcd degree $l\le v$, each conditional mean is at most $2\tau(D)q^{l-v}$ in modulus after the low outside exclusions cancel. Their product is bounded by $4\tau(D_1)\tau(D_2)q^{l-v}$. For $l>v$ use the supremum of one positive hit and the first absolute moment of the other conditional mean, bounded by 2. The average norm of the gcd is at most $1+\min(\deg D_1,\deg D_2)$ by summing common divisors. This verifies the separate range $2t\le s$, without extrapolating independence beyond it.

## 3. Complementary switch and positive estimates

Assume $.599n<r\le s<.884n$, $u=n-s,a=n-r$. Then $u>.116n$, $s-u>.198n$. For $2\le z\le10^{-9}n$, $K=\lfloor10^{-6} n/(16z)\rfloor\ge62$. With $X=BP-\varepsilon$, the term $J\mid Q$ for $Q\mid X,\deg Q=r$ switches to $AJ\mid X$, $A=X/Q$. A common factor of $A,J$ is permitted. Group by $D=AJ$ of length $t\le a+10^{-6}n<.401001n$. The coefficient is bounded by $\tau(D)=q^{o_q(n)}$, independent of $P,B$. Equation (2) applies including repeated factors with $v=u$. Its raw savings exceed $.058n$ and $.098n$ in the two terms, so $.04n$ remains after all stated losses.

The resulting main term is
\[
 \left(q^{-a}\sum_{A\in\mathcal M_a}\mathbf1_{(A,P)=1}\right)
 \sum_{(J,P)=1}\ell_J/|J|.
\]
The first factor differs from $\phi(P)/|P|$ by $\le q^{-a}\tau(P)$. The second is the short upper sieve with all primes of $P$ disabled. Its relative error is $O_q(K^{-K})$ by the band proof with uniformly smaller local masses. Multiplication leaves the product over all primes below $z$ times the product over primes of $P$ of degree at least $z$. Apply the same calculation to the excess weight $T$ and use the pointwise squeeze $0\le U-R_z\le T$. This yields (3) in $L^2$ with error $O_q(K^{-K}/z+q^{-.04n})$. An exact low primorial expansion removes the first error when its degree fits the cutoff. This step needs the short weights independent of the averaging variables.

For (4), take $h=n/4$. The number of prime factors above $h/2$ is bounded by 8. If the rest of the eligible distinct primes overflow $h$, the maximal fitting prefix has weight in $(h/2,h]$. Complement pairing gives at least half its subsets degree at least $h/4$. A next degree $y\in(Y_i/2,Y_i]$ leaves fewer than $2n/Y_i$ factors, so the additional weight $2^{1+2n/Y_i}$ covers the omitted choices. Any nonzero extra term requires a squarefree product of primes up to $Y_i$ of degree at least $n/16$, forcing $Y_i\to\infty$ uniformly. Thus the maximum weight is subexponential even after summing bands. Tilting by $\exp(32d/Y_i)$ costs at most a fixed factor in the product since $\sum_{d\le Y_i}(e^{32d/Y_i}-1)/d\le e^{32}-1$. The compulsory degree saves $e^{-2n/Y_i}$, beating $\exp((2\log2)n/Y_i)$. The harmonic sum of the majorant is therefore $O_q(1+n/z)$. Apply (2) at lengths through $n/4$, with the uniform main contribution bounded by this harmonic sum. This proves the norm estimate for the **average over $B$**, not for each $BP-\varepsilon$.

## 4. Actual coefficient coverage

At $g=r$ the term from the subtracted unit kernel is at most $q^{-r}\tau(P)$ pointwise by counting multiples of divisors of $P$. In (5) every primitive numerator must first be summed with its monic phase.

| Support on the shorter modulus | Bound on the norm | Limitation |
|---|---|---|
| Primes alone | $O_q(1/n)$ | For each prime all degree-$u$ monics are units. Use (3) at auxiliary $z=\lfloor10^{-9}n\rfloor$ and the constant $\pi_r q^{-r}\le1/r$. This cannot bound a sum also containing composite moduli by monotonicity. |
| Rough squarefree moduli with $|\alpha|\le R_z$ | $O_q((1+n/z)/z)$ | The $H=Q$ term is bounded by (3). For $H$ proper the quotient has positive length with rough mean at most $1/z$, leaving (4). Directly covers the zero-small-part group on the shorter side. |
| Any bounded squarefree-supported coefficients | $O_q(n)$ | Applies to each fixed $g$ after summing all its multiples, by the same divisor argument, with no summation over $g$. |

For the middle row the recurrence $l\rho_l\le\sum_{i\le l-z}\rho_i$ gives $\rho_0=1$, $\rho_i=0$ for $0<i<z$, and $\rho_l\le1/z$ for $l\ge z$ by induction. At $z=\lceil n^{4/5}\rceil$ the norm is $O_q(n^{-3/5})$. With the longer-side zero-small-part weight the extra $z^{-1/2}$ gives only $O_q(n^{-1})$ for that scalar group. The original degree pair and weight costs can be $O(n^4)$. At $z\asymp\log_q\log n$ the rough norm bound need not decay. Small degrees on the shorter side other than zero violate the exact rough support for (7). The positive estimates alone do not give the required signed estimate.

## 5. Centering, summation order and comparison

My [independent derivation](centered.md) gives the same (9)–(10), with factors $q^{-(r-t)}$ and $1/|E|$ and no extra normalization on the hit. The identity uses all reduced numerators and $Q=HJL$ squarefree. Expand the remaining unit condition by $E\mid JL$ after the hit forces coprimality with $H$. The complete-residue comparison keeps the negative term for $e>u$. The outer weights remain independent of $P,F$. For the actual weights $\mu(J)$ squares away, leaving $\mu(H)\mu(L)\mu(E)$ times the small-part selector but still with the squarefreeness and incidence restrictions. Dropping those restrictions would change the coefficient.

For $e\ge60\log_q n$, the moment of the squarefree-divisor count follows by using the smallest half of the distinct prime factors and divisibility through $n/2<s$. This gives $O_q(n^8)$ in norm for each $E,t$ and $O_q(n^{9-60}\log n)$ in total. For $e<60\log_q n$, $v=u-e$ has $\min(v,s-v)>.11n$ eventually. At $t\le n/2-100\log_q n$, $t-(s+v)/2\le-70\log_q n$. The factor $(s+1)^6$, $O(n)$ lengths and convergent weight series cost $O_q(n^{7-70})$. Both cutoff equalities are covered by the discarded ranges. Hence (12) holds for the complete function in $L^2$, uniformly for actual and general bounded squarefree-supported shorter coefficients. Since the original norm is $O_q(n)$, the squared norm changes by $O_q(n^{-49})$.

The [logarithmic gcd bound](logarithmic-gcd.md) concerns the original **reduced denominators $G$** after recombination of the primitive numerators. It gives the $O_q(n^{-17})$ loss in squared norm for gcd degree at least $\lceil50\log_q n\rceil$. Thus (13) is valid by comparing both expressions to the full norm. It does not authorize centering with the old pair mask imposed inside the divisor sums. The index $G$ was summed out in forming $w_{H,E}$.

By contrast, the [signed progression estimate](centered.md) uses $\beta(P)=\mu(P)\chi(P_{<})$ **before** the final Cauchy inequality. It removes $t\le\rho s$, $\rho=.82505$, in the paired scalar for both varying cutoffs. For retained original pairs $s>.608n$ so $\rho s>.5016304n$. The underlying short convolution has uniform progression slack greater than $7.67\cdot10^{-6}$ in base $q$. The long convolution tail is controlled separately in mean square. It gives no estimate of that strength on the unpaired $L^2$ norm. A new mask on the centered divisors $H$ is proved independently there, giving a squared error $O_q(n^{-18})$ from gcd degrees $\ge\lceil36\log_q n\rceil$ **for the new high-part norm**.

**Open.** In the snapshot's original norm route, $O_q(n^{-16})$ on the remaining real signed correlation suffices by $O(n^7)$ costs. In choice B alone the actual $O_q(\log n)$ ranges for both selected small degrees and the retained denominator lengths reduce this to an upper bound $o_q(n^{-8}(\log n)^{-6})$ by $O_{q,f}(n^4(\log n)^3)$ costs. These rates remain unproved. The same targets would suffice on the separate high-part correlation. At $g=r$, $H=Q$, $E=1$ remains when $r>\rho s$. For example the degree pair $.68n,.72n$ with no small part lies there. Even distinct coprime denominators survive. The exact signed scalar might admit cancellation not visible to a complete second moment. In the finite tests the coprime part $-8/2187$ at $(r,s,u)=(2,3,1)$ and sign $-1$ illustrates why the off-diagonal itself should not be asserted nonnegative.

No counterexample to the asymptotic or to the stated restricted norm bounds was found. The proof dependencies for the connection to prime pairs, and the distinct limits for each reduction, remain those of the [signed budget review](signed.md).
