# Two checks on the gap-one remainder at $q=729$

**Working note, 17 December 2026.** These are AI-assisted exploratory calculations, not independently verified or formalized here. No novelty or priority is claimed. The full asymptotic over $\mathbb F_{729}$ remains open. This note does not alter the separate $q=6561$ draft.

## Setup

Average over monic $F$ of degree $n$ in $\mathbb F_{729}[T]$. Use the [CRT reference and deleted-cell estimates](frozen-base.md#1-exact-reference-coefficients) as inputs. Put $K=\lfloor0.60n\rfloor$, $I=\lfloor0.95n\rfloor$, and
$$
A_F(u)=\prod_{P\mid F}(1-u^{\deg P}),\qquad
V(F)=\sum_{K<a\le I}(a-K)[u^a]A_F(u),
$$
where $P$ runs over distinct monic irreducible divisors. The remaining weighted correlation is $T_n=\mathbb E[V(F)V(F+1)]$. The required saving is $T_n=o(1)$.

## 1. Fourier reduction: critical-scale control, no saving yet

Write $B_n(u,v)=\mathbb E[A_F(u)A_{F+1}(v)]$, $M(u,v)=\prod_P(1-|P|^{-1}u^{\deg P}-|P|^{-1}v^{\deg P})$ and $D=B_n-M$. The full coefficient array $D_{ab}=[u^av^b]D$ has zero row and column sums, and CRT gives $D_{ab}=0$ for $a+b\le n$. The out-of-window estimates permit the step
$$
T_n=-\frac12\sum_{a,b\ge0}(a-b)^2D_{ab}+O(e^{-cn})
$$
for some $c>0$. Indeed the mixed weight $(a-K)(b-K)$ differs from $-(a-b)^2/2$ by a sum of single-index weights. This uses the zero marginals of the **full** array, not of the truncated block. In the retained block $|a-b|/n\le 0.35+O(n^{-1})$.

With $\zeta=e^{2\pi i/n}$ let $J_{n,m}=\frac{n^2}{4\pi^2m^2}\operatorname{Re}D(\zeta^m,\zeta^{-m})$. Smoothing the periodic square function by $R$ uniform kernels with total support radius $1/8$ gives the draft reduction
$$
T_n=2\sum_{m=1}^R(-1)^{m+1}
\operatorname{sinc}^{R}\!\left(\frac{\pi m}{4R}\right)J_{n,m}
+O_q\!\left(R^{8/\pi-1}(2\sqrt2/\pi)^R+e^{-cn}\right)
\quad(R\ge2).
$$
On the retained interval smoothing adds only a constant, which cancels. The tail estimate uses the two-residue upper-bound sieve with the multiplicative weights $2|\sin(\pi m\,\deg P/n)|$ and the draft bound $|J_{n,m}|\ll_q m^{8/\pi-2}$. In particular the reduction gives $T_n=O_q(1)$, not $o(1)$.

At $m=1$ the raw kernel is $O_q(n^{-2})$. Matching the CRT leading term would require
$$
\operatorname{Re}B_n(\zeta,\zeta^{-1})=\frac{4\pi^2S}{n^2}+o(n^{-2}),
$$
where $S$ is the singular series in the base note. The analogous savings for every fixed $m$ would suffice; they are not individually necessary if modes cancel. As a check on what the formal identities can do, take $N=\lfloor n/200\rfloor$, $r=\lfloor.695n\rfloor$, and $P_n(u)=u^r(1-u^N)^2/[N^2(1-u)]$. The array of coefficients of $P_n(u)P_n(v)$ has zero marginals, is supported inside the retained block, and has entries $O(n^{-4})$, yet its weighted contribution is $P_n'(1)^2=1$. This is a test array, not a model of actual polynomial translates.

## 2. Determinant completion and a conditional segment reduction

In the central cell $n=10h$, take $BC-MN=1$ with $M,B$ monic of degree $7h$ and $N,C$ of degree $3h$. Set $D_1=CM'-C'M$ and $D_2=NB'-N'B$. Differentiation yields the exact identity $N^2D_1-C^2D_2=(NC)'$. The characteristic-three fiber calculation suggests that generic private quadratic-character conductors still have degree $20h-O(\sqrt h)$, while fixing the actual derivative polynomial sharply limits the translates that occur. Completing to all residues and using the ordinary second moment therefore gives an exponentially large bound in this calculation. This is an obstruction to that completion argument; it gives no lower bound for the signed cell. Finite checks over $\mathbb F_3$ covered the determinant algebra, not its growing-degree bounds.

A separate draft calculation adapts the prime-segment method of [Du, Wang and Shen, v1](https://hexagonmath.org/pdf/2612.02853v1). For fixed $0<\delta<1/8$ and $C\ge3$ use degree segments $[w_i,Cw_i]$, where $w_i=(8C)^i\lceil n^\delta\rceil$ and $Cw_i\le n^{1/2-\delta}$. Let $r(G)$ count segments hit by irreducible factors of $G$. The proposed extension would give, for each fixed $p>0$ and a suitable fixed $r_*$,
$$
\mathbb E\!\left[V(F)V(F+1)\mathbf1_{\max(r(F),r(F+1))\ge r_*}\right]=O_p(n^{-p}).
$$
**Conditional and unaudited.** The extracted degree phases factor into a unit-modulus phase at each endpoint, suggesting diagonal unitary conjugation on the original minor-arc operator. The application still needs the weighted character and operator estimates in the precise new setup (in particular Lemmas 2.1–2.2, (2.7), and Propositions 4.9 and 5.5 of the cited version). Proposition 3.4 is not directly applicable: its roughness hypothesis on both source factors need not hold in the unsieved determinant. The proposed workaround separates out small divisors and rechecks the major arcs and primitive endpoints. Finite divisor identities do not verify this transfer.

## Next check

Audit the many-segment estimate before using it. Even if it holds for $T_n$, it does not give a many-segment bound for each Fourier sample. For the restriction to pairs with few occupied segments, establish the centered reference, the tail/deletion estimates and any zero-marginal identities anew. In particular the unrestricted CRT coefficients cannot simply be subtracted from the restricted array. Until then the Fourier and segment calculations are separate reductions, not a combined proof.
