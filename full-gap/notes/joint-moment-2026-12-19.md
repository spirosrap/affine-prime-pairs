# Joint averaging for the q = 729 two-Möbius branch

19 December 2026 · AI-assisted working estimate. No independent review, Lean formalization, or novelty claim. This is not a proof of the full asymptotic.

## Result and scope

Use the variables and normalization in the [ambient Fourier band note](ambient-fourier-bands-2026-12-19.md). In the two-Möbius long-divisor branch, write the monic degrees as b+j=k+ℓ=n. The signed Fourier modes represented by denominators of degree at most 0.45n contribute exponentially little after division by q^n, uniformly when both b/n and k/n are in [0.14,0.50]. This includes composite denominators, imprimitive multiplicative characters, and nonunit residues. The polynomial branch weight and the number of cells do not absorb a fixed exponential saving.

The change is to average the product of the short unweighted sum and the long Möbius sum. Estimating the former pointwise cost too much near conductor degree 0.306n in the (b,k)=(0.19n,0.31n) test cell. In particular, the small saving at that single cell is not what establishes the uniform range below.

## Joint moment

For one side, fix E=gcd(B,R), F=gcd(C,R). Write x=deg E, y=deg F, a=deg gcd(EF,R), m=deg R, and r=deg S where S is the primitive multiplicative conductor. Thus a≤x+y and r≤m−a. For the second side replace (b,j) by (k,ℓ). As in the previous note, the translated Fourier projection costs q^a in the squared energy on this side, and extracting the exact gcds gives q^(−2x−2y). The number of degree choices and of divisors of a fixed R is subexponential.

For primitive χ modulo S, put
$$
U_i(\chi)=q^{-i}\sum_{B_1\in M_i}\chi(B_1),\qquad
V_N(\chi)=q^{-N}\sum_{C_1\in M_N}\mu(C_1)\chi(C_1).
$$

The polynomial coefficient on the B side is a sum over squarefree Euler factors outside S, with factors of magnitude at most one. A term using primitive coefficient i≤b−x carries the factor q^{i−(b−x)}. There are q^{o(n)} such choices per R, so we may maximize over i and retain this normalization. The reciprocal coefficient on the C side is expanded over a monic H supported on primes outside S that divide R, with h=deg H and N=j−y−h. This carries q^{-h}. If t=deg rad H, the number of H at fixed h,t is at most q^{t+o(n)}, and the number of R extending S and the coprime rad H is at most q^{m−r−t}. Cauchy in the Euler expansions costs q^{o(n)} per modulus. The product estimate may therefore be made on the primitive characters with a total multiplicity cost q^{m−r+o(n)}, summing polynomially many length parameters. This count does not require the Euler factors for the two sides to be independent.

Here and below sums over primitive characters also sum over their monic conductors of the indicated degree. The square of U_i is a character sum of a sequence supported on degree 2i. Its coefficients count factorizations into two degree-i monics, and the squared coefficient norm is at most q^{2i+o(n)} before normalization, by the polynomial divisor bound. Applying the same primitive large sieve as in the preceding note gives
$$
\sum_{\deg S=r}\sum_{\chi\bmod S}^{*}|U_i(\chi)|^4
\ll q^{\max(0,2r-2i)+o(n)}.
$$
The mean square of V_N is at most q^{max(0,2r−N)+o(n)}. Combining this with the pointwise squared bound q^{-N} binom(N+r,r)^2 bounds its fourth moment. Cauchy–Schwarz on the common primitive family now gives
$$
\sum_{\deg S=r}\sum_{\chi\bmod S}^{*}|U_i(\chi)V_N(\chi)|^2
\ll q^{\max(0,r-i)+(-N+\max(0,2r-N))/2+o(n)}
     \binom{N+r}{r}.
$$

## Exponents and verification

For the rest of this section degrees in the formulas are divided by n, and E denotes a base-q exponent per n for the squared energy. Define
$$
\mathcal H(u,v)=\big((u+v)\log(u+v)-u\log u-v\log v\big)/\log q,\qquad j=1-b.
$$
After restoring the prefactors above, the exponent before simplification is at most
$$
m-r+a-2x-2y-2(b-x-i)-2h+\max(0,r-i)
 +\frac{-N+\max(0,2r-N)}{2}+\mathcal H(N,r).
$$
Increasing h cannot worsen this expression: the two terms involving −N cost at most h in total, the entropy term decreases, and q^{-2h} has already been charged. Set h=0. Use a≤x+y, i≤b−x and max(i,r)≤max(b,r). Replacing N=j−y by j costs at most y, which is paid by the remaining −y. This yields the joint bound
$$
E_{\rm joint}
\le m-r+\max(0,r-b)+\tfrac12[-j+2\mathcal H(j,r)+\max(0,2r-j)].
$$
Combine it with the direct and separate averaged bounds from the earlier note:
$$
\begin{aligned}
E_{\rm direct}&=m+r-1+2r\log_q2+2\mathcal H(j,r),\\
E_{\rm middle}&=m-b-r+2r\log_q2 \quad (2r\le j-y),\\
E_{\rm high}&=m+r-1+2\mathcal H(b,m-b)\quad (2r\ge j-y).
\end{aligned}
$$
The last line retains the conductor degree r rather than bounding it by m. It is used only for b<m; if m≤b, the B-side nonprincipal L-polynomial has degree less than the requested coefficient and the nonprincipal terms vanish. The principal exponent is at most 2m−2j, uniformly negative in this range.

The following short Python check uses endpoint upper bounds throughout each interval, not function values at sampled midpoints. At m=0.45, it gives a maximum upper bound of approximately −0.00109 on b in [0.14,0.50]. The three bounds used in the minimum and the high-conductor branch feasibility are monotone in m on m≥b; for smaller m<b use the principal-only argument. Therefore it suffices to check the upper endpoint in m. A safe numerical margin is −0.0010, before uniform o(1) terms. This endpoint calculation uses floating point and is not a formal numerical certificate.

```python
from math import log
q = 729
m = 0.45
L = log(q)
lg2 = log(2) / L

def zlog(z):
    return z * log(z) if z > 0 else 0.0

def H(u, v):
    return (zlog(u + v) - zlog(u) - zlog(v)) / L

worst = -0.1  # principal terms: 2m - 2j <= -0.1
for p in range(280, 900):
    b0, b1 = p / 2000, (p + 1) / 2000
    j0, j1 = 1 - b1, 1 - b0
    peak = min(b1, max(b0, m / 2))
    high_entropy = H(peak, m - peak)
    for h in range(1800):
        l, u = h / 4000, (h + 1) / 4000
        direct = m + u - 1 + 2*u*lg2 + 2*H(j1, u)
        joint = m - l + max(0, u-b0) + (
            -j0 + 2*H(j1, u) + max(0, 2*u-j0)
        ) / 2
        mid = m-b0-l+2*l*lg2 if 2*l <= j1 else float("-inf")
        high = m+u-1+2*high_entropy if 2*u >= j0-m else float("-inf")
        worst = max(worst, min(direct, joint, max(mid, high)))
print(worst)
assert worst < -0.0010
```

## What is still missing

The count still needs a bound for higher or otherwise unrepresented Fourier modes, the remaining short-factor cells, and the other divisor contributions. For example, at b=k=0.10n the same envelope does not certify the full 0.45n band. A positive upper-bound exponent is a limitation of this estimate, not evidence that the actual signed sum is large.
