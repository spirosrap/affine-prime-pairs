> **Informal audit or independent derivation · no formal certification.** [Scope and assumptions](../README.md) · [Original hashes and edits](../SOURCES.tsv) · [Reproduction](../CHECKS.md). Line numbers and digest references refer to the original records.

# Independent review of strict-slack transfer v1

16 December 2026. **Verdict.** I get (T) and its stated two-limit reduction, accepting the two cited progression and character theorems. I found no fatal error. The individual estimate is not a little-oh in $n$ at fixed $\delta$. Tests (P), (U), (L) act on the original rough degree pair. A separate [projection argument](projection.md) uses the same estimates inside the inverse expansion. Neither result controls the remaining signed sum.

## Evidence and dependencies


The non-elementary inputs are [Sawin, Definition 1.6 and Theorem 1.7](https://arxiv.org/pdf/2102.09730v2#page=5) for a squarefree modulus and a unit progression, and [Sawin–Shusterman, Theorem 2.1](https://arxiv.org/pdf/1808.04001v2#page=8) for a nonprincipal character on a translate of the polynomials below the length cutoff, squarefree modulus. I checked their statements, not their proofs. No inverse-frequency bound is required for (T). See also [the base audit](smooth-and-inverse.md).

## Exact claim under review

Use $q=729$, $0<\delta\le10^{-9}$ fixed, $\sigma=10^{-6}$, $z=\lceil\delta n\rceil$, $K=\lfloor\sigma/(16\delta)\rfloor$, $E_\delta=K^{-K}$ and $\eta=1/200000$. Let $.599<s=j/n\le t=k/n<.864$, $a=n-j,b=n-k,h=k-j,L=j+k-n$. The normalized count $D_{jk}(\varepsilon)$ weights the monic solutions $BZ-AC=\varepsilon$, $\varepsilon=\pm1$, by $q^{-n}\mu(C)\mu(Z)$ times roughness of all four factors. The degrees of $A,B,C,Z$ are $a,b,j,k$. Roughness excludes exactly the primes of degree $<z$. Set $\rho=16501/20000,\ d_0=23/40$ and
\[
 H(x,y)=x\log x-y\log y-(x-y)\log(x-y),\qquad
 g(s,t)=H(s,1-t)+H(1+s,1-s)-(1-s)\log27 .
\]
For all sufficiently large $n$ depending on $q,\delta$, the result is
\[
 |D_{jk}(\varepsilon)|\ll_q E_\delta z^{-4}+q^{-\eta n}
\]
if **any** of $g(s,t)\le-1/20000$, $j\le\rho k$, $j+k\ge(1+d_0)n$ holds. All three include equality. The complementary unrestricted bound is $O_q(z^{-4})$.

## 1. Short weights and replacement, lines 37–66

1. Each band $[z/2^{i+1},z/2^i)$ has total reciprocal mass at most 2 by the elementary prime bound. For integer $s_i>0$, the even partial sum at $m_i=2(K+i)$ equals $\binom{s_i-1}{m_i}$ and is bounded by $\binom{s_i}{m_i+1}$. At zero it is 1. Telescoping the product gives $0\le U-R_z\le T$. The divisor uniquely fixes every selected subset, including the excess band of $T$. Thus coefficients have modulus at most 1. Repetitions are irrelevant to distinct-prime flags.
2. $K\ge62$ and $z\le2\delta n$ for $n\ge1/\delta$. Hence $(4K+6)z\le(.5+.012)\sigma n<\sigma n$. Both the functions and their absolute divisor expansions are $q^{o_q(n)}$ uniformly. In one band even the larger error with mass 4 is summable. Indeed $4^{2K}/(2K)!\le(6/K)^{2K}\le K^{-K}$ and the next-factor ratio is at most $4/125$. The band survival lower bound uses $\log(1-x)\ge-x/(1-x)$ and local $x\le 2/q$ in the original two-flag model. Dividing each error by a fixed positive band survival and multiplying costs $\exp(O_q(\sum_i\mathrm{error}_i))$, not a constant raised to the number of bands.
3. The single-side estimates $\mathbb E U\ll z^{-1},\mathbb E T\ll E_\delta z^{-1}$ transfer term by term since every divisor fits the input degree. With $K_z$ inserted, divisors $J$ above $n/20$ cost at most $q^{-n/40+o_q(n)}\prod_P(1+2|P|^{-1/2}/(|P|-2))=O_q(q^{-n/50})$. Below that threshold the union degree is at most $(.05+\sigma)n<.136n$. Restore the positive tail only in the independent model, after taking expectations of nonnegative functions. The local normalization is $1+2r^2/(1-2r)$ and the new probability is $r/(1-2r+2r^2)$ for $r=|P|^{-1}$. The change $O(r^2)$ has finite total, so survival stays comparable and band masses are at most 3.
4. For coprime $A,B$, solving the congruence for $C$ leaves $q^L$ solutions. At $P\nmid AB$ the two roots are distinct since $\varepsilon$ is a unit. At $P\mid AB$ one affine form is fixed nonzero and the other is free. Products of two short weights transfer since $2\sigma n<L$. Dropping the joint disjointness restriction for an absolute upper bound on omitted subsets costs at most $2e^2\sum_{v>m_i}2^v/v!$ per band. The excess factor on one side costs at most $e^2 2^{m_i+1}/(m_i+1)!$. These produce $z^{-2}K_z(A)K_z(B)$, with the additional $E_\delta$ for an excess, by comparison with $\prod_{\deg P<z}(1-2r_P)$. The latter is comparable to $z^{-2}$ by the prime count. No independence of untruncated divisibility on a short space is needed.
5. Each error term uses one $T$ and at most three $U$'s. Apply the conditional bound first, then drop coprimality only on nonnegative majorants. The normalization is exact since $a+b+L=n$. This gives $O_q(E_\delta z^{-4}+q^{-n/100})$ for any subset of replacements. In particular the absolute error may be placed outside the claimed outer absolute values. It has no factor growing with $n$ multiplying $E_\delta z^{-4}$.

## 2. Progression and inverse switches, lines 68–111

For a unit class mod squarefree $M$ of degree $m\ge2$, $N\ge m$, the marked progression error is at most a $q$-dependent multiple of
\[
 (n+1)^2\binom m{N-i}\binom{N+m}{N-m}\,q^{(N-m)/2}.
\]
This follows from the two binomials of base (2), since the shift in the lower index costs at most $2n$. Its unit mean is $O(q^{N-i-m+o_q(n)})$ by the inverse zeta series. Use the singleton bound if $N<m$. The actual moduli here have degree at least $j$.

**(P).** Retain $C$ rough and squarefree. Expand $D\mid A,E\mid B,J\mid Z$. The small-prime products are prime to $C$, and $(D,EJ)=1$ is necessary. One must allow $(E,J)>1$. Removing $J$ from the Möbius sign uses
\[
 \mu(JX)=\mu(J)\sum_{R\mid X,\ \operatorname{rad}R\mid J}\mu(X/R).
\]
For each shared prime the local sum is $1-1=0$. The exponents in $R$ are unrestricted. The number of $R$ of degree at most $n$ is at most $\binom{n+\omega(J)}{\omega(J)}=q^{o_q(n)}$. Write $d,e,v,l$ for the degrees of $D,E,J,R$, drop $v+l>k$, and let $Y=(B/E)(Z/(JR))$. Then
\[
 Y\equiv\varepsilon(EJR)^{-1}\pmod{DC},\quad
 m=j+d,\ N=n-e-v-l,\ i=k-v-l,\ N-i=b-e.
\]
Each marked factorization has a unique monic $A$ of degree $a$ divisible by $D$. The count factor $q^{j+d+e+v-n}$ times the unit mean is $q^{-k+v+o_q(n)}$. The remaining power is $q^{(-n+j+d+e+v-l)/2}$.

Lowering $b$ once costs $b/(j-b+1)<401/198<3$, and raising the top index once costs at most $1+b/(j-b+1)<4$. Subsequent ratios do not increase. The other binomial increases in $N$ for fixed $m$ and, at $N=n$, has consecutive ratio $(n+m+1)(n-m)/((2m+2)(2m+1))<1$ for $m\ge.599n$ (bound the numerator by $(1+1/n)^2 n^2-m^2$ for large $n$). Thus $3^e4^d27^{d+e+v}$ suffices, giving $e^{ng(s,t)}(12\cdot27^3)^{\sigma n}q^{o_q(n)}$. When $N<m$, the cost is at most $q^{-a+3\sigma n+o_q(n)}$. For $s\le.6$ the larger entropy bound using $s\log2$ increases up to $.6$, where it is below $-.00271$.

**(U).** Retain rough $B,C$, which must be coprime. Expand $D\mid A,J\mid Z$ with $(D,BJ)=1$. The unit is $\varepsilon(BJR)^{-1}\bmod DC$. The same convolution now leaves a full Möbius sum with $N=k-v-l$, $m=j+d$. Its available length $h-d-v-l$ can be negative. With $q^{-h+d+v}$ counting and normalizing, the mean costs $q^{-k+v+o_q(n)}$ and the error is bounded by
\[
 q^{o_q(n)}27^{2\sigma n}\binom{k+j}{k-j}27^{-h}.
\]
For $N<m$ use $q^{-h+2\sigma n+o_q(n)}$ since $h\ge(1-\rho)k>.1n$. At equality $N=m$ the progression estimate still applies. With $y=(1-\rho)/(2\rho)$ the binomial bound $(1+y)^{k+j}y^{-(k-j)}$ times $27^{-h}$ increases in $j$ since $27y(1+y)>1$. Its endpoint base at $j=\rho k$ is below one and $k\ge j/\rho>.6n$. These steps also permit the outer absolute values on $B,C$ in (U) and $C$ in (P).

## 3. Large length and derivative hypotheses, lines 114–136

Keep $A,B$ rough, $(A,B)=1$, and use $J\mid C,I'\mid Z$ with $(J,I')=1$. Thus $(AJ,BI')=1$ though neither $A$ nor $B$ needs to be squarefree. The equation $BI'Z'-AJC'=\varepsilon$ gives primitive forms with slopes $BI',AJ$, degrees of outputs $j-v,k-w_0$ and length $L'=L-v-w_0\ge(d_0-2\sigma)n$. The normalization $q^{a+b+v+w_0+L'-n}=1$ leaves only polynomial summation over lengths. Removing the squarefree divisors from the two signs adds $(C',J)=(Z',I')=1$. These are local exclusions, not new character moduli.

The difference of rational offsets is $\pm1/(AJBI')$. A zero derivative forces the denominator to be a cube. Splitting $x=c+Tv$ replaces the difference by its quotient by $T$. Its derivative is then nonzero, also if $T$ divided the old denominator. Primitivity makes any extracted gcd exactly $T$ or 1. A forced $T$ requires a second $T$ to be excluded in the quotient, and a contradictory earlier exclusion simply kills that branch. The total degree budget for the two derivative numerators stays at most $2n+O(1)$.

On a derivative fiber of length $l=L'+O(1)$, put $h_0=\lceil l/3\rceil$. A shared radical $J_0$ divides the fixed nonzero difference of the cross-multiplied numerators. Its classes on the cube variable cost at most $q^{\min(h_0,\deg J_0)}$ against a derivative fraction at most $q^{-\min(\lfloor l/3\rfloor,\deg J_0)}$. This loses at most $q$ per radical. Extra exclusions use primes in $JI'T$, uniformly $o_q(n)$ of them. If there is no private odd prime outside this set, the squarefree kernel of the first numerator has $q^{o_q(n)}$ choices. For each kernel and scalar, any two square roots satisfy $P^{2e-1}\mid(Y-Y_0)(Y+Y_0)$ at $P^e$ exactly dividing the slope. One factor must carry $P^e$. The resulting $q^{o_q(n)}$ residue classes and degree bound on $Y$ leave at most $q^{l/2+o_q(n)}$ derivatives out of $q^{l-h_0}$.

Otherwise inclusion-exclusion leaves a private nonprincipal prime on every nonzero term, since shared primes and the listed exclusions cannot consume that prime. After conditioning and substitution, apply the translated character theorem only for positive length at most the squarefree modulus degree. Use completeness above it and the singleton bound at length zero or smaller. For $\xi=d_0/(6-d_0)$, $27\xi>1$, so the normalized cost is
\[
 q^{o_q(n)}\big((1+\xi)^{2n}(27\xi)^{-L'/3}+q^{-L'/6}\big).
\]
In particular the loss $(27\xi)^{2\sigma n/3}$ is sufficient, even on $L=d_0 n$. The conditional proof allows the outer absolute values on $A,B$.

## 4. Slack, tests and limits

The following are rigorous lower bounds on **natural-log** slack per $n$ after reserving $\eta\log729$. The checks use rational intervals for logarithms. In (P) there is also the integer certificate $(12\cdot27^3)729^5<(7/6)^{300}<e^{50}$.

| Test | Slack expression | Lower bound |
|---|---|---:|
| P | $1/20000-\sigma\log(12\cdot27^3)-\eta\log729$ | $0.000004669214$ |
| U | $-.6\log((1+y)^{1+\rho}(27y)^{-(1-\rho)})-(\eta+\sigma)\log729$ | $0.000014411871$ |
| L | $-2\log(1+\xi)+(d_0-2\sigma)\log(27\xi)/3-\eta\log729$ | $0.000007999014$ |

The remaining L exponent $(d_0-2\sigma)/6$ exceeds $\eta$. Each positive margin absorbs the uniform subexponential and polynomial factors, with no effective small-$n$ assertion. The U and L equality examples $(j,k,n)=(16501,20000,25000)$ and $(31,32,40)$ respectively fall under just the indicated test. The P bound is non-strict by its positive margin without needing to decide whether exact entropy equality occurs on the integer grid.

After the fixed smooth product and the absolute tail estimate, apply (T) on rough blocks. There are $O(n^2)$ ordered pairs weighted by $O_f(n^2)$, so the total error is
\[
 O_{q,f}(\delta+\delta^{-4}K^{-K}+n^4q^{-\eta n}).
\]
Swapping products negates the determinant, so keep both signs in their correct orders. What remains has $g(s,t)>-1/20000$, $s>\rho t$, $s+t<1.575$, $.6<s\le t<10500/12167$. The exact diagonal and a strip $t-s\le\tau$ cost $O_{q,f}((\tau+1/n)\delta^{-4})$. Taking $\tau=\delta^6$ works. Fix $\delta$ first, take the limsup in $n$, then let $\delta$ decrease to zero. There is no saving by merely taking $n\to\infty$ in the replacement error relative to $n^{-4}$. The point $(.68,.72)$ lies strictly inside the remainder, even after the thin strip. The point $(.7,.7)$ survives the three tests but is itself in the deleted strip.

[Independent tests](../checks/early/transfer-v1/cross_checks.py) reproduce the strict margins and compare direct sums to the P, U and L formulas for both signs in small $\mathbb F_3$ examples. In one term $n=6,j=k=4,z=2,D=1,E=J=T+1$ the normalized factor $q^{-n}$ is omitted and the signed sums are $4,-4$ for $+1,-1$. This refutes inserting a blanket $(E,J)=1$ into the algebra. The enlarged auxiliary lengths here are outside the asymptotic theorem. Results include $N<m,N=m,N>m$ and repeated inputs. The worker rerun matched the supplied output, and the frozen base tests matched the earlier rerun. These are consistency checks only.
