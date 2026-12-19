# q = 729: diagnostic for the first two-tail term

19 December 2026 · AI-assisted working note. Not independently reviewed or formalized in Lean. No claim that this closes the higher-frequency band.

## Scope

Keep the fixed shift one and the two-Möbius long-divisor branch with weight j(n−k). This note concerns only the ordinary, irreducible denominators of degree m≈0.49n, the unit, s=1 reduced-ratio term in which both short degrees attain their caps, and the first degree d=1 in its coprimality inversion. Here s is the number of free coefficients in the common multiplier, and d is the degree of the monic common divisor introduced by inversion. Put N=n+1. The [published 0.45n band estimate](joint-moment-2026-12-19.md) is unchanged. The complete mixed-frequency, one-cap, composite/nonunit, and growing-s and growing-d pieces are not addressed here.

## Exact regroupings and the first boundary

Writing L₀=QZ−BC−1, the sum of primitive additive kernels over degree-m denominators equals q^m(d_m(L₀)−d_{m−1}(L₀)), where d_i counts monic divisors of degree i (put d_i(0)=q^i for this identity). Indeed a reduced witness of degree r<m occurs q^{m−r} times in degree m and q^{m−1−r} times in degree m−1; the extra factor q cancels it. For nonzero outputs of degree 2m−1, divisor reciprocity makes the adjacent difference exactly zero. On other degrees the reflected indices and their q^m weights do not generally match. At m≈0.49n, the exact L₀=0 term in this kernel is O(q^{2m−n}) times the normalized cell sum; keep it separate.

In a fixed cell the short L-polynomial index and the long reciprocal index do not form a coefficient convolution. In the sum over degree cells, reflecting the short index by the functional equation gives n+d−j and j for an odd character, with the q^{-j} dependence canceled. The weight j makes the completed convolution a coefficient of −zL′/L, not zero. The even-character version uses the completed polynomial L/(1−z) and its two adjacent reflected coefficients. Both are bounded by the inverse-root estimate.

At d=0 the both-cap term has no omitted upper tail. At d=1 the first omitted long degree is N=n+1. Each linear monic polynomial H in the Möbius inversion is a unit modulo the irreducible denominator, so it twists the complete Gauss matrix by diagonal factors. The endpoint and root-number factors likewise split by character. The primitive multiplicative large sieve gives squared mass O(q^m) for the normalized first tail, summed over denominators and characters, because N>2m. The corresponding completed squared mass is q^{3m−n+o(n)}, before polynomial degree weights. Using the remaining 1/φ(D) in the Gauss-matrix pairing gives q^{m−n/2+o(n)} for a single tail, but only O(1) for two tails before the N² weight. The latter does not imply decay.

## The two tails as one centered signed correlation

For D irreducible of degree m, set
$$
M_D(x)=q^{-N}\sum_{\substack{F\ {\rm monic},\ \deg F=N\\ F\equiv x\bmod D}}\mu(F)
\quad (x\ne0),\qquad M_D(0)=0.
$$
Let c_λ=1_{λ=1}−1/q for λ∈F_q^× and put Ṁ_D(x)=Σ_λ c_λ M_D(λx). This weights the scalar-invariant component by 1/q and leaves the other components unchanged. In the both-cap scalar sum, the Gauss factors times the top short L-coefficients are the denominator Gauss sums, with precisely this 1/q multiplier for characters trivial on constants. Undoing the multiplicative transform, the linear H sum imposes the additive constraint that the T^{-1} coefficient of w/D is zero, leaving the phase ψ_D(Tw). Orthogonality gives the two-tail term, with the convention L₀=QZ−BC−1, as
$$
-N^2q^m\sum_{\deg D=m,\ D\ {\rm irreducible}}\ \sum_{a\in F_q}\
\sum_{x\bmod D}\widetilde M_D(x)\widetilde M_D(x+T-a).
$$
A small-field check of the Fourier-to-residue identity agreed exactly. No assertion about the size of this signed term follows from that check.

Expand the scalar weights and put κ=η/λ. The condition on actual monic F,G is that D divides
$$
H=G-\kappa F-\eta(T-a).
$$
The D-dependent unit exclusions cancel in the signed sum: if D divides one of F,G, the congruence fixes a nonzero class for the other. The sum of μ over the excluded multiples is minus the coefficient of z^{N−m} in (1−qz)/(1−z^m), which is zero for m+1<N−m<2m. There is no double exclusion. Thus we may use the unrestricted prime-divisor weight w_m(H) counting distinct degree-m primes, with w_m(0)=π_q(m) for centering.

The constant π_q(m)q^{-m} cancels by the exact monic Möbius sum in degree N>1, for each scalar pair. Removing H=0 before centering leaves its compensating constant term; charge these exact shifts separately at O_q(N²q^{2m−N}/m). For H≠0 define
$$
S(\kappa,\eta,a)=
\mathbb E_{F,G\in M_N}\mu(F)\mu(G)\mathbf1_{H\ne0}
\bigl(w_m(H)-\pi_q(m)q^{-m}\bigr).
$$
The expectation is q^{-2N} times the sum. Affine substitution T↦ρT+b and monic renormalization preserve μ, degree-m primes and exact hits. They send (η,a) to (ηρ^{1−N},(a−b)/ρ). Thus a is immaterial after averaging D, and η is constant on a coset J of K=(F_q^×)^{N−1}. The scalar coefficient of S(κ,J,0) is exactly
$$
W_{\kappa,J}=\mathbf1_{\kappa=1}\mathbf1_{1\in J}
-\frac{\mathbf1_{\kappa\in J}+\mathbf1_{1\in J}}q+\frac{|K|}{q^2}.
$$
This includes K={1} when n≡0 mod 728. The actual target before restoring N² is
$$
q^{m+1}\sum_{\kappa\in F_q^\times}\sum_{J\in F_q^\times/K}
 W_{\kappa,J} S(\kappa,J,0)=o(n^{-2}).
$$
Neither the sign contrast nor the coset symmetry supplies an asymptotic bound by itself. Splitting w_m into one- and two-prime incidences does not resolve it either: the two-prime outputs have a quotient of degree at most N−2m, but counting them without the Möbius signs still allows O_q(q^m/m²) before N².

## A rejected stronger shortcut

Set g(x)=μ(T^N+x) on deg x<N, with normalized additive transform. For each leading coefficient A, CRT gives the centered prime-divisor weight exactly the variance π_q(m)q^{-m}(1−q^{-m}) because 2m≤N. Global Cauchy–Schwarz and Parseval would therefore suffice with Σ_ξ|ĝ(ξ)|⁴=o(q^{-2m}n^{-3}). But [Bienvenu–Lê, Theorem 11](https://home.olemiss.edu/~leth/papers/quadratic%20moebius.pdf#page=13) and Parseval only give O_{q,ε}(q^{-(1/2−2ε)N}) by this route, versus the needed scale q^{-0.98n}n^{-3}. The diagnostic is strictly stronger than needed: the weight only samples primitive additive frequencies of prime denominator degree m, and the actual target retains the shift phase and the coset contrast. That restricted, signed target remains unproved.
