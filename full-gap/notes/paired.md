> **Research draft · UNVERIFIED.** [Scope and assumptions](../README.md) · [Original hashes and edits](../SOURCES.tsv) · [Reproduction](../CHECKS.md). Line numbers and digest references refer to the original records.

# Paired rough sums with longer divisor cutoffs

16 December 2026. New derivation for review, independent of the proposed additive-twist geometry. I work before a Fourier projection or a Cauchy inequality on the remaining two signs. The estimates here concern the original **paired scalar**. Their conclusions cannot be substituted into a complete norm. I give proofs using the stated progression and finite-field inputs. I have no bound for the final signed remainder.

## Definitions and claims

Fix $q=729$ and $n\to\infty$ through the integers. Work with monics in $\mathbb F_q[T]$, $\mathcal M_i=T^i+V_i$ where $V_i$ consists of polynomials of degree below $i$. Use $|D|=q^{\deg D}$, $\tau$ the ordinary divisor count, $\kappa(D)=\phi(D)/|D|$, and $R_z$ the indicator of no prime factor of degree $<z$. Put
\[
 \sigma=10^{-6},\qquad z=\lceil n^{4/5}\rceil,\quad
 K=\lfloor\sigma n^{1/5}/16\rfloor,\qquad E=K^{-K}.
\]
All estimates apply for sufficiently large $n$ with $K\ge62$ and $(4K+6)z<\sigma n$. Fix any integers $.599n<r,s<.864n$ in either order, $a=n-r,\ b=n-s$, and $\varepsilon=\pm1$. Set
\[
 [h,l]=q^{-n}\!\!\!\!\!\sum_{\substack{BZ-AC=\varepsilon\\
 A\in\mathcal M_a,\ C\in\mathcal M_r,\ B\in\mathcal M_b,\ Z\in\mathcal M_s}}
 R_z(A)R_z(C)R_z(B)R_z(Z)\ h(C)l(Z).
\]
Thus $[\mu,\mu]$ is the original rough determinant block with both signs. For integers $U,V\ge .04n$, set
\[
 M_U(C)=-\sum_{Y_1Y_2\mid C,\ \deg Y_1,\deg Y_2\le U}\mu(Y_1)\mu(Y_2),\qquad
 L_U(C)=\sum_{Y_1Y_2\mid C,\ \deg Y_1,\deg Y_2>U}\mu(Y_1)\mu(Y_2).
\]
Marks are ordered and their product must divide the input, including powers. For $\deg C>U$, $\mu(C)=M_U(C)+L_U(C)$ exactly. The unrestricted sum is $\mu*\mu*1=\mu$, and the sum with only one of the two marks restricted to degree $\le U$ vanishes by $\mu*1$. Analogous definitions apply to $Z,V$.

For each fixed $N_0>0$ the following errors are $O_{q,N_0}(n^{-N_0})$ uniformly in the displayed ranges and signs.

1. Put $l=a+2U,\ m=b+2V$. If $l\le .600000n$ then
\[
 [\mu,\mu]=[L_U,\mu]+O_{q,N_0}(n^{-N_0}). \tag{38}
\]
In fact any fixed pair of mark lengths with sum $d$ satisfying $a+d\le .600000n$ can be used on the removed side, with arbitrary coefficients of modulus at most 1 depending on $A,Y_1,Y_2$ alone. The corresponding marked sum with $\mu(Z)$ is negligible. The swapped statement holds for $m\le .600000n$.

2. If $l,m\le .600000n$ and **at least one** of
\[
 l+m\le(1-5\sigma)n,\qquad
 2U+\tfrac32m\le(1-10\sigma)n,\qquad
 2V+\tfrac32l\le(1-10\sigma)n \tag{39}
\]
holds, then
\[
 [\mu,\mu]=[L_U,L_V]+O_{q,N_0}(n^{-N_0}). \tag{40}
\]
This second deduction requires the signed cross term $[M_U,M_V]$. It would be invalid just to apply (38) twice.

## Replacement errors with marks

Use the upper divisibility polynomial $\mathscr U$ of [transfer §1](transfer.md) with coefficients $\ell_D$. These have modulus at most one and are supported on squarefree products of primes of degree $<z$ with $\deg D<\sigma n$. There $0\le R_z\le\mathscr U\le \tau$, all values are integers, and for a uniform monic of any degree at least $\sigma n$ the mean excess is $O_q(E/z)$. This last assertion uses exact averages of each term in the band upper and excess expansions, whose degrees are less than $\sigma n$.

Here is the argument allowing fixed powers of divisor multiplicities. Sample $X\in\mathcal M_n$ uniformly. The probability of even one divisor of $X$ or $X+\varepsilon$ of degree at least $\sigma n$ on which $\mathscr U\ne R_z$ is $O_q(nE/z)$. Indeed for each such degree the expected number on one side equals the uniform bad proportion at that degree by exact divisibility, and one can bound the indicator by the excess. Also the probability of a square of a prime of degree $\ge z$ dividing either polynomial is $O_q(q^{-z})$ by the prime count. The number of ordered factorizations into four positions per side is at most $\tau(X)^3\tau(X+\varepsilon)^3$. At most four replaced flags per side cost another power at most four per side. Cauchy on the exceptional set and then on the two marginals bounds the normalized absolute error by
\[
 O_q\left(\binom{n+2^{28}-1}{2^{28}-1}^{1/2}
           (nE/z+q^{-z})^{1/2}\right). \tag{41}
\]
Indeed $\mathbb E\tau(X)^h\le\binom{n+2^h-1}{2^h-1}$ for integer $h\ge1$ by coefficient comparison with the ordered $2^h$-fold divisor function, or by encoding an $h$-tuple of divisors at each prime by the nested subsets of coordinates attaining each multiplicity level. Both marginals are uniform. We only replace flags on free factors of linear length. This estimate applies per fixed length tuple, so polynomial costs are harmless. In (41) a uniform $q^{o(n)}$ loss in place of the displayed polynomial would not be justified with this choice of $z$.

## One side against the genuine opposite sign

Write $C=Y_1Y_2 C_0$ with total mark degree $d$ and retain the roughness of $A,Y_1,Y_2$. Drop all terms with nonsquarefree $A Y_1Y_2$ using (41). Replace the rough flags on $C_0,B,Z$ by $\mathscr U$ using (41) since $r-d\ge.4n$, $b>.136n$ and $s>.599n$. Expand with $G\mid C_0,\ F\mid B,\ I\mid Z$, of degrees $g,f,i<\sigma n$. The modulus $Q=A Y_1Y_2 G$ is squarefree by the separation at $z$ and has degree $t=a+d+g$. Require $(Q,FI)=1$ since the gap is a unit. There is no condition $(F,I)=1$. Use
\[
 \mu(I Z_1)=\mu(I)\sum_{\substack{W\mid Z_1\\\operatorname{rad}W\mid I}}\mu(Z_1/W)
\]
for squarefree $I$. For each $I$ there are $q^{o_q(n)}$ possible $W$ up to degree $s-i$, uniformly by stars and bars since $\omega(I)=o_q(n)$. Put $w=\deg W$, $Z=IW Z'$, $B=FB'$, $N=n-f-i-w$, $j=s-i-w$. The product $B'Z'$ is a monic of degree $N$ in class $\varepsilon(FIW)^{-1}\bmod Q$, with weight $b_j=\sum_{\deg H=j,\ H\mid\,\cdot}\mu(H)$. The quotient $C_0/G$ is automatically monic of degree $n-t$. All other fixed weights have modulus at most one.

For $N\ge t$ the progression input is [Sawin, Theorem 1.7](https://arxiv.org/pdf/2102.09730v2#page=5) as evaluated in transfer (1), squarefree modulus of degree at least two, unit class, $0\le j\le N$. The unit average costs $q^{N-j-t+o_q(n)}$ and the error costs
\[
 O_q\left((n+1)^2\binom{t}{b-f}\binom{N+t}{N-t}q^{(N-t)/2}\right).
\]
Include the normalization and counts $q^{t+f+i-n}$, and the subexponential choices for $W$. The main bound becomes $q^{-s+i+o_q(n)}$. For the error bound $\binom{N+t}{N-t}\le\binom{n+t}{n-t}$ at fixed $t$ and extract the latter coefficient at $1/3$. This gives at most
\[
 q^{(f+i)/2+o_q(n)}\,2^t(4/3)^{n+t}9^{-(n-t)}.
\]
The base-$729$ exponent divided by $n$ before $o_q(1)$ is at most $-.0004096$ at $t/n=.600001,\ (f+i)/(2n)=\sigma$, increasing in $t$. If $N<t$ allow one monic, including when the class representative itself has degree $N$. The resulting bound is $q^{-n+t+f+i+o_q(n)}$. Thus the progression part is $O_q(q^{-.0004n})$ eventually, including polynomial length sums. This proves (38).

## Both short models

Expand $C=Y_1Y_2 C_0$, $Z=W_1W_2 Z_0$, writing $d=\deg(Y_1Y_2)$ and $e=\deg(W_1W_2)$. Keep the rough flags on all marks. Replace the flags on $A,C_0,B,Z_0$ using (41), since the complementary lengths exceed $.136n$ and $r-d,s-e\ge.4n$. Expand with $F\mid A,G\mid C_0,I\mid B,J\mid Z_0$ and respective lengths $f,g,i,j<\sigma n$. Denote the four quotients by $A_1,C_1,B_1,Z_1$. For fixed marks, sieve divisors and $B_1\in\mathcal M_{b-i}$ put
\[
 Q=B_1 I W_1 W_2 J,\quad t=b+e+j,\quad H=FGY_1Y_2,\quad
 x=a-f,\quad y=r-d-g .
\]
There is no contribution unless $(H,Q)=1$. Otherwise the remaining count is exactly
\[
 \#\{A_1\in\mathcal M_x,\ C_1\in\mathcal M_y:
 A_1 C_1=-\varepsilon\bar H\bmod Q\}.
\]
The monic $Z_1$ of degree $s-e-j$ is determined by the quotient. No exclusion inside $Q$ or inside $H$ is warranted. Under the first or second test of (39) this count is
\[
 q^{x+y-t}\left(\kappa(Q)+O_q(q^{-\sigma n})\right). \tag{42}
\]
For the third test use the interchanged argument with opposite shift.

If $y\ge t$ the exact bracket before approximation is $p_x(Q)=q^{-x}\#\{A_1\in\mathcal M_x:(A_1,Q)=1\}$. The difference from $\kappa(Q)$ is $O(\tau(Q)q^{-x})$ by inclusion-exclusion, and likewise for $x\ge t$. The first test ensures $y\ge t$. For $x,y<t$ use [joint-inverses (33)–(34)](joint.md) with $Z$ there equal to $A_1$ and $P$ there equal to $C_1$. The target $\lambda=-\varepsilon\bar H$ may be **any unit** modulo $Q$. Indeed in the proof the nonzero terms are exactly
\[
 \sum_{0\ne N\in V_{t-y}}\mathbf e(NT^y/Q)
   \mathbb E_{A_1}\mathbf1_{(A_1,Q)=1}
        \mathbf e(-N\lambda\overline{A_1}/Q)
\]
with the trace character on the $T^{-1}$ digit. The completion in $A_1$ also uses its monic coset. Since $(N\lambda,Q)=(N,Q)$, (34) and its divisor sum give the same error $q^{3t/2-x-y+o_q(n)}$, for prime powers as well. The zero term is $p_x(Q)$. By the second test,
\[
 3t/2-x-y=\tfrac32(b+e)+d-n+\tfrac32 j+f+g\le-6.5\sigma n.
\]
This proves (42) including the correction of its finite unit proportions. The finite-field input in (34) is the [Weil Kloosterman bound](https://people-new.math.ethz.ch/~pink/Theses/2020-Bachelor-Moritz-Winger.pdf#page=19).

After averaging in $B_1$ the count factor is
\[
 q^{-n}q^{b-i}q^{x+y-t}=q^{-d-e-f-g-i-j}.
\]
It gives precisely harmonic weights on the marks and sieve divisors. Thus the uniform errors sum at most polynomially times their stated rates. For the main term **first** retain
\[
 \kappa(Q)\mathbf1_{(H,Q)=1}.
\]
Replacing this by $\kappa(B_1 I J)\mathbf1_{(FG,B_1 I J)=1}$ has total cost $O_q(\mathrm{poly}(n)q^{-z})$. Indeed removing primes of $W_1W_2$ from the density changes it by $\le n q^{-z}$ since these marks are rough. No prime of $FG$ can divide a $W$ mark and none of $IJ$ can divide a $Y$ mark. A shared prime of a $Y$ mark with $B_1$ or a $W$ mark costs at most $\sum_{\deg p\ge z}|p|^{-2}=O_q(q^{-z})$ for each pair, by dropping weights in the independent monic averages at fixed lengths. These arguments require the **whole** mark averages. The reduced expression is independent of all marks and mark lengths.

The leading harmonic mark factors are now $P_z(U)^2 P_z(V)^2$ where
\[
 P_z(U)=\sum_{d'=0}^U\mathbb E_{Y\in\mathcal M_{d'}}(\mu R_z)(Y)
 =[X^U]\prod_{\deg p<z}(1-(X/q)^{\deg p})^{-1}
 \ll_q z\exp(-U/z).
\]
The equality follows by cancelling $1-X$ against the prefix sum. Bound the positive generating function at $\exp(1/z)$ by taking logs. The first-power contribution is at most $\sum_{h<z}\exp(h/z)/h\le\log z+O(1)$, the higher powers cost $O_q(1)$. The four remaining sieve sums cost at most $(n+1)^4$ even in absolute value. This is smaller than every fixed negative power after multiplying by the four prefix bounds. In particular the claim concerns the signed cross term **after** summing lengths. It does not say its main term vanishes for fixed mark lengths. Combining $[L_U,L_V]=[\mu,\mu]-[M_U,\mu]-[\mu,M_V]+[M_U,M_V]$ proves (40).

## Remaining estimate and tests

Take $f(t)=(t-.73)w(t)$ with the fixed smooth cutoff of [base §4](frozen-base.md), supported on $[.599,.864]$ and $w=1$ on $[.6,.863]$. Sort $r\le s$ and write $x=r/n,\ y=s/n$. Retain
\[
 .6<x\le y<10500/12167,\quad x>.82505y,\quad x+y<1.575,\quad
 H(x,1-y)+H(1+x,1-x)-(1-x)\log27>-1/20000,
\]
where $H(t,u)=t\log t-u\log u-(t-u)\log(t-u)$. Use both signs of the shift for $r<s$ and only $+1$ for $r=s$. For each retained pair choose any integer cutoffs as in (39)–(40) with $l,m\le .6n$. Choices always exist, e.g. floor the two values giving $l=m=.4999n$. With $\Delta_n=n^2q^{-n}N_n-\prod_p(1-(|p|-1)^{-2})$ for the original all-monic prime-pair count,
\[
 \Delta_n=n^2\sum_{\rm retained} f(x) f(y)[L_U,L_V]+O_{q,f}(n^{-1/5}). \tag{43}
\]
This implication uses the earlier working proofs of base (6)–(7), transfer (T), and the [varying-cutoff budget](audit-and-budget.md) **before** strip or Fourier deletions. Specifically base (7) costs $O_{q,f}(n^{-1/5})$ at $\delta=n^{-1/5}$, transfer costs $O_{q,f}(n^{4/5}E+n^4q^{-n/200000})$, and (40) can use $N_0=10$ before the $O_f(n^4)$ multiplier. There is no fixed-$\delta$ error asserted to vanish by itself. For this implication $n\ge10^{45}$ just to enter the prescribed $\delta$ range. Equation (43) applies to all degrees eventually. It does not restrict the polynomials to a composition family.

At $(x,y)=(.68,.72)$, take $l=m=.527n$ up to downward rounding. This means $U=\lfloor.1035n\rfloor,\ V=\lfloor.1235n\rfloor$. The second inequality has margin $.00249n$. The earlier unpaired balanced cutoffs were $.0895n,.1095n$ up to rounding. Another choice is $l=.6n,\ m=.479n$ giving $U=.14n,\ V=.0995n$ before rounding. Taking both to $.6n$ fails all three tests. Already $(\deg Y_1,\deg Y_2,\deg W_1,\deg W_2)=(.16,.17,.18,.19)n$ fits the surviving convolution. An improvement of the cross term alone cannot eliminate all lengths in (43). Proving that the weighted signed sum including $n^2$ tends to zero is precisely what is missing here. The strongest profit would come from handling both long signs directly or controlling their correlation by a new mean estimate.


The exact output checks (42)'s inverse expansion over $\mathbb F_3$ through degree three for all units, including 1,206 cases with repeated moduli. Omitting the monic phase fails 1,911 times. At $Q=T^2,\ x=y=1,\lambda=2$ the normalized hit is 2, the unshifted-frequency reconstruction is 0. In 828 cases with $y\ge t$ the finite fraction differs from $\kappa(Q)$. The program also tests the prefix identity and the full expansion into four signed terms at both shifts. For instance $(n,a,b,U,V,z,\varepsilon)=(8,2,2,1,1,2,1)$ has unnormalized totals $-12,6,-12,18,12$ for $\mu\mu,M\mu,\mu M,MM,LL$ in that order. These deliberately small algebra tests do not verify a decay rate. The next discriminating calculation is to average the nonzero spectrum in (42) with the mark variables retained, or to eliminate a part of the long convolution by making the *other* factorization supply a free variable.
