> **Informal audit or independent derivation · no formal certification.** [Scope and assumptions](../README.md) · [Original hashes and edits](../SOURCES.tsv) · [Reproduction](../CHECKS.md). Line numbers and digest references refer to the original records.

# Where cancellation is needed inside the remaining signed bins

**Independent refinement for the signed second moment.** This concerns the Cauchy route, not an assumption needed by every possible proof. Use the notation of the [bin obstruction](fourier-bin.md), now permitting any $0<u<r\le s$, $s+u=n$, $.599n<r\le s<.884n$, and bounded separated coefficients, with $\alpha$ supported on squarefrees. For a fixed reduced degree $u<g\le r$ let $i=(Q,G,A)$ range over $Q\in\mathcal M_r$ on the support, $G\mid Q$ of degree $g$, $A\in V_g$ coprime to $G$. Define
\[
 x_i=\alpha_Q\,\mathbf e(AT^s/G)c_Q(A/G),\qquad
 \xi_i=\text{first }s\text{ negative Laurent digits of } A/G,
\]
where $c_Q$ is (1) in the [reduced-denominator note](reduced-denominator.md), with $W=0$ subtracted. The actual squared norm controlling the signed piece by Cauchy is
\[
 \mathcal N_g=q^{-2r}\sum_{i,i':\,\xi_i=\xi_{i'}}x_i\overline{x_{i'}}.
\]
The scalar contribution is at most $\|\beta\|_{2,\mathrm{av}}\sqrt{\mathcal N_g}$. Equation (2) of the bin obstruction concerns an absolute majorant only.

## 1. Diagonal and large common factors can be discarded in this norm

The terms with equal fractions, including different $Q$ containing the same $G$, have total absolute cost at most $4q^{-u}$. Indeed each fraction has at most $q^{r-g}$ choices of $Q$, and
\[
 \sum_i|x_i|^2\le4q^r q^{g-u}.
\]
The latter follows from injectivity on input length $u<g$, Fourier energy per divisor, and $q^r$ choices of $G,Q/G$. Apply $2|xy|\le|x|^2+|y|^2$.

For distinct fractions, put $D=(G,G')$. Bin equality forces
\[
 0\ne AG'-A'G,\qquad \deg(AG'-A'G)<2g-s.
\]
Thus $\deg D<2g-s$ strictly. For a fixed divisor $D\mid G$ of degree $c<2g-s$, write $G'=DU$ with $U$ monic of degree $g-c$. The test $[T^{-1}]{}(A/G)G'v=0$ for $v\in V_{s-g}$ has rank $s-g$ on the free part of $U$, because $A$ is a unit modulo $G/D$ and $g-c>s-g$. There are at most $q^{2g-s-c}$ choices of $G'$, at most one $A'$ each, and $q^{r-g}$ possible $Q'$ each. At $c=2g-s$ no distinct fraction qualifies, even though the rank count alone would allow one choice.

For any integer $c_0\ge0$, the absolute cost in $\mathcal N_g$ of the distinct-fraction pairs with $\deg D\ge c_0$ is at most
\[
 4(g+1)q^{2g-n-c_0}. \tag{1}
\]
Indeed the row count is at most $\tau(G)q^{r-g+2g-s-c_0}$, or zero for an empty range. Symmetry and the elementary product inequality reduce the cost to this row count times $|x_i|^2$, summed and normalized. Average $\tau(G)$ over the monic factorizations $Q=GJ$ before taking any maximum. Its mean is $g+1$, giving (1) with no divisor-count subexponential. The estimate does not require the signs.

## 2. An explicit open estimate

For example take the [signed continuation](../notes/signed-denominators.md) choice B and retain $r-g<80\log_q n$. In these groups $g>u$ for large $n$. Set
\[
 c_0=\max(0,\lceil 2g-n+20\log_q n\rceil).
\]
The two discarded parts cost at most $4q^{-u}+4(g+1)n^{-20}$ in squared norm. This covers equality at the chosen cutoff. After square roots, even $O(n^7)$ total exterior and degree costs are harmless. What is left in this sufficient approach is the real, possibly negative, off-diagonal sum
\[
 q^{-2r}\!\!\sum_{\substack{\xi_i=\xi_{i'},\ A/G\ne A'/G'\\
                  \deg(G,G')<c_0}}
 \alpha_Q\overline{\alpha_{Q'}}\,
 \mathbf e\big(T^s(A/G-A'/G')\big)
 c_Q(A/G)\overline{c_{Q'}(A'/G')}. \tag{2}
\]
Here $\deg(G,G')$ means degree of the monic gcd. A uniform upper bound $O_q(n^{-16})$ on (2) for the indicated groups would suffice, since the norm would be $O_q(n^{-8})$ and the total cost $O_q(n^{-1})$. This is a target, not an estimate obtained here. Only an upper bound is needed, and weaker averages or direct cancellation against $\beta$ may also suffice. There is no claim that the prime-pair asymptotic implies this target.

At $(r,s,g)=(.68,.72,.68)n$ the distinct pairs require gcd degree $<.64n$ by the digit condition alone. The new estimate leaves only gcd degrees $<\lceil.36n+20\log_q n\rceil$ in (2). The [absolute majorant lower bound](fourier-bin.md) and the negligible absolute cost just proved locate the exponential loss in the remaining small-gcd pairs. This does not show that the signed off-diagonal is large.

These statements use one decomposition at a time. No joint truncation with the simultaneous $\gcd(W,Q),\gcd(W,P)$ partition is used.
