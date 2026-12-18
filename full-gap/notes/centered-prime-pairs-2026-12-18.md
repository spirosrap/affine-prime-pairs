# F729 research checkpoint: the centered distinct-prime correlation

**18 December 2026 · AI-assisted working calculations.** This note records reductions, a restricted proof audit and an unfinished transfer check. It is not a proof of the full shift-one asymptotic over $\mathbb F_{729}$, has not been formalized in Lean, and has not been independently verified by a human expert. No novelty or priority is claimed. The separate $q=6561$ draft is unchanged.

## Where this fits

The [full-count reduction](half-degree-2026-12-17/q729-half-degree-mixed.md) leaves a signed high-degree sum. The calculations here concern **one positive-density lift family of one linear-prime component**, then **the zero short-frequency contribution** of that family. The nonzero short frequencies and the other components are not settled by this reduction.

- The zero short-frequency contribution can be written as a weighted two-Möbius bias. A sieve upper bound on its amplitude shows that decay to zero in a related unweighted four-Möbius average would suffice. The four signs still have the original three prime marks and shifts in the original short space.
- In the four-sign expansion, the parts retaining zero or one prime mark are bounded by $O_q(d^{-4})$ in the working normalization. The two-mark recurrence bounds the combined rank tail $h\ge H$ up to $\lfloor\sqrt d\rfloor$ by $O_q(q^{-H})$. In the rank-zero block, the pair terms and the fully supported term recombine into a nonnegative square on the prescribed CRT class $F\bmod(A,B,D)=(0,0,-1)$. This is a reduction, not a decay estimate.
- Divisor switching controls one Fourier projection with $O_q(d^{-2})$ error. A second calculation, independent of the four-shift input below, controls a further projection that retains $\lfloor .010d\rfloor$ additional low coefficients and any set of at most $q^{.003d}$ inverse-residue characters that includes the principal character, with bound $O_q(q^{-.0002d})$. The equal-prime diagonal in the common-variable second moment is exponentially small. None of these estimates shows that the distinct-prime term decays.

Here $d$ is the original degree, and all degree limits are at fixed $q=729$.

## Removing the full inverse-class mean in this reduction

Write $\mathcal M_u$ for the monics of degree $u$ and $\mathcal V_w$ for the polynomials of degree less than $w$, including zero. On the product-law version of the rank-zero block, $U$ is uniform on $\mathcal M_u$. The fixed low and leading coefficient data $\xi_+$ and residue $\rho$ determine cosets of $DE_+\mathcal V_{w_+}$, with $u\ge .4184d$ and $w_+>.0974d$. Put $X_H(U)=\mu(U)\mu(U+DK)$ for a nonzero middle-coefficient shift $H$, where $K=T^jH$ and $j$ is the starting coefficient index of the middle interval. Sampling twice on the same coset gives the identity
$$
\mathbb E_U\big|\mathbb E[X_H\mid \xi_+,\rho]\big|^2
=\mathbb E_{P\in\mathcal V_{w_+}}\mathbb E_{U\in\mathcal M_u}
\mu(U)\mu(U+DK)\mu(U+DE_+P)\mu(U+DK+DE_+P).
$$
The four shifts have degree less than $u$. They are distinct except possibly for $P=0$ or $E_+P=\pm K$, at a total cost of at most $3q^{-w_+}$.

[Sihan Chen, v1, Corollary 1.2 and Theorem 1.1](https://hexagonmath.org/pdf/2612.02251v1#page=1) supply the stated uniform $o(1)$ input for four distinct shifts with slopes all equal to $1$ and constant phase. A separate AI-assisted audit of this **restricted specialization** found no outstanding gap in the characteristic-three density, the sign mixed moments, the sampling step or the order of limits. This is not a verification of the entire preprint. The use here rests on that fixed-slope input: if $\epsilon_u$ denotes the uniform distinct-shift bound, the displayed square is at most $\epsilon_u+3q^{-w_+}$.

Let $M$ be the average over the actual degree-$a$ primes $A$ in the specified class $(\rho,\theta)$, with $\theta$ recording their other fixed residue and leading coefficient data. Its summand is the product of the two projected right Möbius signs at $V_A=(ABU+1)/D$ and $V_A+ABK$; an empty prime list gives zero. The projection subtracts a translation average from each sign, so $|M|\le4$. Write $m_+=\mathbb E[M\mid\xi_+,\rho,\theta]$, and let $L$ denote the lift indicator, which is measurable in the conditioned data. Conditional Cauchy–Schwarz gives
$$
|\mathbb E_{U,\theta} L X_H m_+|\le 4(\epsilon_u+3q^{-w_+})^{1/2}.
$$
The outer bracket $\mathcal B$ retains the actual marked-prime and degree weights and has bounded total mass. Together with the previously controlled product-law comparison for bounded tests and the negligible $H=0$ term, this removes $\mathcal B(LX_Hm_+)$ at cost $o(1)$, without counting inverse-residue characters.

## What is still missing

The exact remaining signed estimate in this reduction is
$$
\mathcal B\big(LX_H(M-m_+)\big)=o(1).
$$
One sufficient approach is to prove decay of the centered variance. With $B,D$, the class, and the endpoint coefficients shared, and after removing the negligible equal-prime diagonal, this variance is the actual distinct-prime average of
$$
\left|\mathbb E_Y (Qv_A)(Y)(Qv_{A'})(Y)\right|^2
$$
minus the retained class-mean energy, up to the controlled terms. Here $Y$ fills the middle coefficient interval, $v_A$ is the right Möbius sign vector and $Q$ is identity minus the same translation average. The squared term is a stronger sufficient target on its own, not a necessary step. It has growing right slopes of the form $ABT^j$ and $A'BT^j$. Chen's fixed-slope uniformity in the offsets does not give uniformity in these slopes.

An unfinished attempt to adapt divisor sampling suggested that the true data remain exponentially sparse in the ambient sampling space even after pooling the marks and endpoints. No sampling-error bound on that sparse set was established. This is an open check, not a counterexample or a lower bound for the signed correlation. A successful transfer must control the error under the **actual** common-variable, prime-pair law, or a different argument must bound the signed correlation directly.
