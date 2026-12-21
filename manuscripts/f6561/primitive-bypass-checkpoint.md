# Shift one over F₆₅₆₁: revised proof route

**Checkpoint, 21 December 2026. Not an independently verified proof or a novelty claim.** This note records a replacement for the large-modulus step in the [existing review draft](shift-one-review-draft.md). The original draft is preserved for comparison. This checkpoint concerns $q=6561$, not the full $q=729$ asymptotic.

## What changes

The original draft uses Theorem 4.5 of [Sawin–Shusterman, arXiv:1808.04001v2](https://arxiv.org/pdf/1808.04001v2). The replacement below works with the coprime case of Proposition 4.3 instead. It avoids the step that must check monicity and cope with noncoprime residue classes in the proof of Theorem 4.5. A local counting lemma supplies the particular principal-character estimate used at (4.29), without relying on the general Proposition 4.2. Checking the journal version of Theorem 4.5 is therefore not required for this route.

## Large-modulus replacement

Use the notation of the review draft: $k>\lfloor 7d/10\rfloor$, $r=d-k$, and $z=\lfloor 4k/5\rfloor$. In the direct branch set $D=k-b$ for $1\le b\le z$. The numerator $L_B=TB+R_B$ is monic, has degree $b+1$, and is coprime to $B$ since $NR_B\equiv-1\bmod B$. For $k\ge6$, $D\ge2$, $D\ge b/4$, and $D\ge(b+1)/5$. Use the one-form case of Proposition 4.3 with $(\epsilon,\delta,\beta)=(1/4,1/5,1/1000)$. Its field-size constant $1/\min(\epsilon/(\epsilon+2),\epsilon\delta/(\epsilon+\delta))$ is $9$, and $(3e\cdot9)^{2/(1-2\beta)}<6561$, where $e$ here is Euler's number.

In the complementary branch write $D=k-c$ for $0\le c\le d-z-1$. Here $D>13k/35$ and $\max(c,r)<22D/13$. The two forms are $L_C+hC$ and $H_C+hN$, with $CH_C-NL_C=1$. Bounded $D<500$ forces bounded $d$ and can be absorbed into the fixed-field error. Otherwise take $m=\lfloor D/500\rfloor\ge1$, $D'=D-m$, and choose a monic irreducible $\pi$ of degree $m$ not dividing $CN$. Indeed $\deg(CN)<3000m$, and the number of degree-$m$ primes is greater than $3000$: for $m=1$ it is $q$, and for $m\ge2$ the finite-field factorization of $T^{q^m}-T$ gives a lower bound $q^m/(2m)$.

Write $h=u+\pi(T+g)$ with $\deg u<m$ and $g$ monic of degree $D'$, a bijection by division by $\pi$. The new moduli are $C\pi,N\pi$; the new numerators are $L_C+(u+\pi T)C$ and $H_C+(u+\pi T)N$. Both numerators are monic of degree one more than their modulus. They are coprime to their moduli except for at most two values of $u$, one from each condition modulo $\pi$. The difference of the two numerator/modulus ratios is $1/(CN\pi)$; its derivative is nonzero because $\pi\nmid CN\pi'$. For the remaining $u$, apply the two-form coprime case of Proposition 4.3 with $\epsilon'=6487/11013$, $\delta'=6487/11026$, and $\beta=1/1000$. These follow from $D\le500D'/499$, $m\le D'/499$, and $D'\ge499$. The field-size constant $2/\min(\epsilon'/(\epsilon'+2),\epsilon'\delta'/(\epsilon'+\delta'))=57026/6487<9$, so the same field check works. Summing over $u$ gives
$$
O_q\big(q^{m+(1-1/3000)D'}+2q^{D'}\big)
=O_q\big(q^{(1-499/1500000)D}\big).
$$
This is stronger than $O_q(q^{(1-1/6000)D})$, the saving budget used in the original draft. The bounded direct-branch cases $k<6$ likewise have bounded $d$.

## Principal-character counting lemma

Let $q$ be odd, $d\ge1$, $M$ monic of degree $m_0$, $J$ monic squarefree, $a$ arbitrary, and $\lambda\in\mathbb F_q^\times$. The number of polynomials $f$ of degree $<d$ such that
$$
M^2 f+a=\lambda JY^2
$$
for a monic $Y$ is at most $2^{\omega(M)}q^{\lceil d/2\rceil}$, where $\omega(M)$ counts distinct prime divisors. In particular, $J$ need not be coprime to $M$.

**Proof.** If there is a solution, fix one $(f_0,Y_0)$. Subtraction gives $M^2(f-f_0)=\lambda J(Y-Y_0)(Y+Y_0)$. For each $P^b\Vert M$, squarefreeness gives
$$
v_P(Y-Y_0)+v_P(Y+Y_0)\ \ge\ 2b-1
$$
when $Y\ne Y_0$. Thus one of $Y\pm Y_0$ is divisible by $P^b$, even when $P\mid J$ or $P\mid Y_0$. The same residue-class conclusion holds for $Y=Y_0$. The Chinese remainder theorem gives at most $2^{\omega(M)}$ classes for $Y\bmod M$. Because $Y,Y_0$ are monic and the characteristic is odd, $\deg(Y+Y_0)\ge\deg(Y-Y_0)$. Taking degrees after subtraction shows $\deg(Y-Y_0)\le m_0+\lfloor(d-1)/2\rfloor$. In each occupied residue class the difference from a fixed valid representative is $M$ times a polynomial of degree at most $\lfloor(d-1)/2\rfloor$. This allows at most $q^{\lceil d/2\rceil}$ choices per class. Each $Y$ determines at most one $f$. ∎

For the use at (4.29), $M=M_1$, $f=r'$, and $a=a_1'M_1-a_1M_1'$ in the paper's notation. Zero discriminant contributes zero before the characters are formed. In a nonzero principal fiber, the paper's conductor argument restricts $J$ to squarefree divisors of $M_1Q$, with $Q$ as in (4.28), and $r\mapsto r'$ is injective on the chosen representatives. Thus over all $\lambda,J$ the count is at most $(q-1)4^{\omega(M_1Q)}q^{\lceil d/2\rceil}$. Uniformly for $\deg(M_1Q)=O(d)$ at fixed $q$, $\omega(M_1Q)=o(d)$: split the primes at a fixed degree cutoff and then let the cutoff grow. Including the $q^{\lceil d/p\rceil}$ elements per derivative fiber yields $q^{(1/2+1/p)d+o(d)}$, within the $q^{(1-\beta/p)d}$ budget for the parameters above.

## What remains to check

Integrate this replacement into a single revised draft and audit the deduction end to end. In particular, check the remaining coprime/nonprincipal inputs of Proposition 4.3 and their reliance on the short character-sum theorem; the small-modulus application of [Sawin's Proposition 8.16](https://arxiv.org/pdf/2102.09730v2), including degree one; and the singular series, proper-prime-power removal, and aggregate error from the review draft. This is a checkpoint on the large-modulus dependency, not a Lean certificate or a verification of the entire counting asymptotic.
