# q = 729: ambient Fourier bands for the two-Möbius long-divisor branch

19 December 2026 · AI-assisted working calculation, not independently reviewed or formalized. No novelty claim. This does not prove the gap-one asymptotic.

## Scope and normalization

Use the two-Möbius branch of [Lichtman, Proposition 2, equation (5)](https://hexagonmath.org/pdf/2612.01398v1#page=4) with shift one. Let monic B,C,Q,Z have degrees b,j,k,ℓ, with b+j=k+ℓ=n. Here b was about 0.32n, k about 0.26n, and j−k about 0.42n. The branch weight j(n−k) is constant across a fixed cell and can be restored after the estimate. The determinant condition QZ−BC=1 itself imposes coprimality of the slopes, so the individual product distributions below may start with unrestricted monics. No other branch is estimated here.

For X=BC, Y=QZ, expand the indicator Y−X=1 over the additive characters of polynomials of degree less than n (apply a functional to Y−X−1). The weighted count divided by q^n is thus the sum over these characters of the normalized four-variable averages. On a monic denominator R of degree m, group the primitive additive characters modulo R before taking absolute values. Their kernel is

$$
K_R(x,y)=\sum_{\psi\ {\rm primitive}\bmod R}\psi(y-x-1)
=\sum_{D\mid R}\mu(R/D)|D|\,\mathbf 1_{y-x\equiv1\bmod D}.
$$

Distinct primitive characters in the bands here restrict to distinct functionals: the lcm of two denominators has degree at most 2m≤n, and reduction from polynomials of degree less than n is onto. A “band” here means precisely the subset of ambient characters represented this way, not a partition of the whole dual into denominators of degree ≤ n/2.

## Divisibility splits and the operator estimate

For the BC side, fix E=gcd(B,R), F=gcd(C,R), with x=deg E, y=deg F and a=deg gcd(EF,R). Then B=E B₀ and C=F C₀. C contributes only if F is squarefree and C₀ is a unit modulo R; on this stratum μ(C)=μ(F)μ(C₀). The product residues lie on the image of the unit group modulo R/gcd(EF,R), of size φ(R/gcd(EF,R)). The same statements apply on the QZ side.

The matrix K_R on the full additive residue group is a translated Fourier projection multiplied by |R| (orthogonality on the primitive modes). Restricting rows and columns to the two product supports cannot increase its operator norm on counting ℓ². On each support, multiplicative Parseval converts its counting ℓ² norm into the squared sum of multiplicative coefficients divided by the support size. Up to q^{o(n)}, this charges q^a to each side's squared energy after Cauchy–Schwarz over moduli. This formulation includes prime powers and the zero residue (unit group of the modulus 1 is trivial).

Write r for the degree of the conductor S of the lifted multiplicative character. Then r≤m−a. The exact gcd conditions give the following factors for this side:
- A prefactor q^{a−2x−2y} in the energy.
- B₀ has degree b−x and is coprime to R/E. Its character series for a nonprincipal character is an L-polynomial of degree at most m−x−1. From the primitive L-polynomial and the additional Euler factors, a coefficient can use primitive degree i≤min(r,b−x); its squared normalized bound has exponent at most −2(b−x)+i+2 log_q binom(r,i)+o(n).
- C₀ has degree j−y. Its μ-weighted character series is the reciprocal primitive L-series times the inverse Euler factors for primes of R not dividing S. The [function-field inverse-root bound](https://msp.org/ant/2016/10-2/ant-v10-n2-p04-s.pdf#page=23) bounds each inverse root by √q. The direct normalized bound on the primitive reciprocal coefficient in degree N is q^(−N/2) binom(N+r,r).
- When averaged over moduli and characters with conductor degree r>0, the squared normalized C₀ sum is at most q^{m−r+o(n)}(1+q^{2r−(j−y)}). To see the bookkeeping, expand the inverse Euler factors over monic H supported on the extra primes. For h=deg H, t=deg rad H, Cauchy costs q^{o(n)} terms per modulus. There are q^{t+o(n)} candidates H for a given h,t, and at most q^{m−r−t} moduli extending a given S and the coprime rad H. The primitive multiplicative large sieve in degree N=j−y−h has constant at most O(q^N+q^{2r}): expand primitive multiplicative characters using Gauss sums into primitive additive characters, which are distinct on coefficients through length max(N,2r); then apply additive orthogonality. Thus the Euler expansion costs no extra exponential factor. The number of divisors and smooth multipliers of degree O(n) supported on any one modulus of degree O(n) is q^{o(n)} uniformly for fixed q: split the primes at a degree proportional to log_q n, count small primes individually, and distribute the remaining total degree among O(n/log n) large primes.

## A uniform degree box for this band

Set H(u,v)=((u+v)ln(u+v)−u ln u−v ln v)/ln q, and J(u,v)=H(v,u−v). The expressions below use degrees divided by n. In each of three ranges, the per-side squared energy, including the modulus count, is bounded by q^{nE+o(n)}:

| Range | Upper bound for E on the BC side |
| --- | --- |
| 0 < r ≤ 0.25 | m+r−1+2r log_q 2+2H(j,r) |
| r ≥ 0.25 and 2r ≤ j−y | m−b−r+2r log_q 2 |
| r ≥ 0.25 and 2r ≥ j−y | 2m−1+2J(m,b) |

For the first row, use the direct C₀ coefficient bound, at most q^{m+r} pairs (R, character), and x+i≤b, a≤x+y. The second row uses the averaged bound with no q^{2r−(j−y)} loss and the same two inequalities. For the last row, use the averaged bound with that loss, bound the B₀ polynomial coefficient by q^{−(b−x)/2} binom(m−x,b−x), and use r≤m, a≤x+y, and binom(m−x,b−x)≤binom(m,b). The principal term is separate: the reciprocal series is (1−qz) times the inverse Euler factors of R, giving normalized coefficient q^{−(j−y)+o(n)} and total energy exponent at most 2m−2j. Repeat on the QZ side with (b,j) replaced by (k,ℓ).

For 0.255≤b,k≤0.335 and 0.335≤m≤0.45, the first three upper bounds are at most −0.0772, −0.00242 and −0.00657 respectively (rounded toward zero). These extrema use m=0.45, b=0.255, and r=0.25 where applicable; monotonicity follows directly from H and J on these ranges. The principal bound is negative as well. Thus the absolute aggregate over this band is exponentially small, including integer rounding at the example cell. At the original b≈0.32n, k≈0.26n cell, this also joins the preceding low-denominator calculation: through m≤0.26n both short-factor averages force divisibility; through m≤0.32n one side forces divisibility and the summed primitive kernel reduces the other side to unit-residue Möbius sums. The same three energy bounds above cover 0.32≤m≤0.335 for this original cell (m≥max(b,k)).

## Not proved here

There is no estimate here for the remaining ambient frequencies, for all other degree cells, or for the other long-divisor branch. In particular, 0.45 is a denominator-degree cutoff in a specific calculation, not a proportion of the proof. The next useful check is to map the entire long-divisor degree range to these inequalities and isolate the parts that cannot be covered without new cancellation. Independent review of the working estimates is welcome.
