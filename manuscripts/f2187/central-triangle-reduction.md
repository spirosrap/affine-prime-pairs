# The shift-one prime-pair count over F₂₁₈₇: reduction to a central triangle

**Review note, not a proof of the full asymptotic.** This note isolates the still-unproved signed cancellation for monic prime-polynomial pairs of shift (+1) over `F_2187`. It is a separate route from the [6561 draft](../f6561/shift-one-review-draft-v2.md) and makes no claim about 729 or integer twin primes. The deduction uses [Sawin’s Theorem 1.7](https://arxiv.org/pdf/2102.09730v2#page=5), [Sawin–Shusterman’s Theorem 2.1](https://arxiv.org/pdf/1808.04001v2#page=8), and the elementary lemmas W, R, D and P in [§3 of the 6561 v2 draft](../f6561/shift-one-review-draft-v2.md#L211-L315). The underlying geometric proofs are taken as inputs; this note has not been independently reviewed.

In plain terms, expand the two prime-counting weights by divisor degree. The proposed bound makes the combined contribution outside an explicit triangle exponentially small. Inside the triangle, the two divisor degrees are close to two-thirds of the polynomial degree, and the surviving sum still has to cancel. This is a reduction of the problem, not a new field-size theorem.

Choosing the slightly padded rational triangle
$$\mathcal R_d := \left\{ (j, k) \in \{0, \dots, d\}^2 \;:\; j \ge \frac{331}{500} d,\quad k \ge \frac{331}{500} d,\quad j + k \le \frac{168}{125} d \right\}$$
(so $0.662\, d \le j, k \le 0.682\, d$ and $1.324\, d \le j + k \le 1.344\, d$) avoids needing either the unbalanced Möbius switch or 2D grid checks: **two 1D monotone inequalities cover the entire complement $\{0, \dots, d\}^2 \setminus \mathcal R_d$**.

---

## Proposition (Reduction to $\mathcal R_d$ at $q = 3^7 = 2187$)

*Fix $q = 3^7 = 2187$. For $F \in \mathcal M_d$ ($d \ge 1$) and $0 \le j, k \le d$, set $b_j(F) := \sum_{D \mid F,\, \deg D = j} \mu(D)$ and $B_{j, k} := q^{-d}\sum_{F \in \mathcal M_d} b_j(F)\, b_k(F + 1)$ (without assuming $B_{j,k} = B_{k,j}$). Assuming Sawin Theorem 1.7 and Sawin–Shusterman Theorem 2.1,*
$$\frac{d^2 \pi_2(d; 1)}{2187^d} - \mathfrak S_{2187}(1) \;=\; \sum_{(j, k) \in \mathcal R_d} \left(j - \frac{2}{3} d\right)\left(k - \frac{2}{3} d\right) B_{j, k} + O\!\left(2187^{-d / 15000}\right).$$

---

## Proof of the reduction

For $1 \le d < 2000$, both sides are bounded by finite constants, so assume **$d \ge 2000$**. Write $H(A, B) := A\ln A - B\ln B - (A - B)\ln(A - B)$ for $0 \le B \le A$ (with $0\ln 0 := 0$). Note the **exact finite-$A$ binomial bound** (no Stirling error): setting $p_0 = B/A$ in $1 = (p_0 + (1 - p_0))^A \ge \binom{A}{B} p_0^B (1 - p_0)^{A - B}$ gives
$$\binom{A}{B} \le \exp\big(H(A, B)\big) \qquad \text{for all integers } 0 \le B \le A.$$

#### 1. Centering, proper prime powers, and $j + k \le d$ (including $j = 0$, $k = 0$, and $j + k = d$)
- For every $F \in \mathcal M_d$ ($d \ge 1$), $\sum_{j=0}^d b_j(F) = 0$ and $\sum_{j=0}^d j\, b_j(F) = -\Lambda(F)$, so centering at $c_0 = \frac{2}{3}$ gives $q^{-d}\sum_{F \in \mathcal M_d}\Lambda(F)\Lambda(F+1) = \sum_{0 \le j, k \le d}(j - \frac{2}{3}d)(k - \frac{2}{3}d) B_{j,k}$. Removing proper prime powers costs $\le 4 d^2 q^{-d/2}$ (as in §5 of [shift-one-review-draft-v2.md](../f6561/shift-one-review-draft-v2.md#L569-L589)).
- Define $M(X, Y) := \sum_{j,k \ge 0} M_{j,k} X^j Y^k = \prod_P (1 - |P|^{-1}X^{\deg P} - |P|^{-1}Y^{\deg P}) = (1 - X)(1 - Y) U(X, Y)$. On $|X|, |Y| \le q^{1/4}$, the Euler product for $U(X, Y)$ converges uniformly and holomorphically, so Cauchy's bound gives $|M_{j,k}| \ll q^{-(j+k)/4}$, while $M(1,Y) = M(X,1) = 0$ gives $\sum_{j,k \ge 0}(j - \frac{2}{3}d)(k - \frac{2}{3}d) M_{j,k} = \partial_X\partial_Y M(1,1) = U(1,1) = \mathfrak S_q(1)$.
- For **$0 \le j, k \le d$ with $j + k \le d$** (which includes every pair with $j = 0$ or $k = 0$, as well as equality $j + k = d$ where $\mathcal M_0 = \{1\}$): CRT gives a unique monic quotient in $\mathcal M_{d - j - k}$ per coprime divisor pair $(D, E) \in \mathcal M_j \times \mathcal M_k$, so **$B_{j, k} = M_{j, k}$ identically**.
- Both the infinite-quadrant tail $\max(j,k) > d$ and $\sum_{1 \le j,k \le d,\, j+k > d} (j - \frac{2}{3}d)(k - \frac{2}{3}d) M_{j,k}$ have $j + k > d$ and contribute $O(d^4 q^{-d/4})$. Every remaining pair has **$1 \le j, k \le d$ and $j + k > d$**.

#### 2. Boundary $j + k > d$ with $\min(j, k) = 1$: $(j, k) \in \{(1, d),\, (d, 1)\}$
- Since $\max(j, k) \le d$ and $j + k > d$, $\min(j, k) = 1$ forces $\max(j, k) = d$.
- For $D = T - \alpha \in \mathcal M_1$ and $\varepsilon \in \{\pm 1\}$, character orthogonality on $\mathbb F_q^\times$ with $L(u, \chi)^{-1} = 1$ ($\chi \ne \chi_0$) and $\frac{1 - qu}{1 - u} = 1 + \sum_{h \ge 1}(1 - q)u^h$ ($\chi = \chi_0$) gives $\sum_{F \in \mathcal M_d,\, F(\alpha) = \varepsilon} \mu(F) = -1$ identically, so $B_{1, d} = B_{d, 1} = q^{-(d - 1)}$.

#### 3. Deletion A: $j + k > d$ and $2 \le m := \min(j, k) < \frac{331}{500} d$ (arbitrary $a := \max(j, k) \in (d - m,\, d]$)
- By substituting $F' = F + 1$ when $k = m$, both orientations take the form $B_{j,k} = q^{-d}\sum_{D \in \mathcal M_m}\mu(D)\sum_{F \in \mathcal M_d,\, F \equiv \varepsilon \bmod D} b_a(F)$ ($\varepsilon \in \{\pm 1\}$), with $2 \le m < \frac{331}{500} d < d$ and $a > d/2$ (including the endpoint $a = d$).
- **Unit-mean term:** Writing $F = E C$ ($E \in \mathcal M_a, C \in \mathcal M_{d-a}$), applying Cauchy's coefficient inequality on $|t| = q^{-1/100}$ to $\sum_{\gcd(E,D)=1}\mu(E)t^{\deg E} = (1 - qt)\prod_{P \mid D}(1 - t^{\deg P})^{-1}$, and applying Lemma W (`v2` §3) bounds $\big|\sum_{E \in \mathcal M_a, \gcd(E,D)=1}\mu(E)\big| \ll q^{0.02 d}$; since $a > d/2$, summing $\frac{q^{d-a}}{\varphi(D)} q^{0.02 d}$ over squarefree $D \in \mathcal M_m$ contributes $O(q^{-0.47 d})$ to $|B_{j,k}|$.
- **Progression discrepancy (Sawin Theorem 1.7):** Taking $\rho_a = \operatorname{Ind}_{S_a \times S_{d-a}}^{S_d}(\operatorname{sgn}_{S_a} \boxtimes \mathbf 1_{S_{d-a}})$ gives $F_{\rho_a}(F) = (-1)^a b_a(F)$ for all $F \in \mathcal M_d$ (transposing repeated roots inside the sign block kills invariants), with $C_2(\rho_a) = \binom{m-1}{d-a}\binom{d+m-2}{d+1-m}$ and $C_1(\rho_a) = \sum_{i=0}^{m-2}\binom{m-1-i}{d-a-i}\binom{d+m-2-i}{d-m} \le (m-1)\binom{m-1}{d-a}\binom{d+m-2}{d-m}$ for $m \ge 2$ (derived in Appendix A below). Using $\binom{m-1}{d-a} \le 2^{m-1} < 2^m$ (including at $a = d$, where $\binom{m-1}{0} = 1$) and $\frac{\binom{d+m-2}{d+1-m}}{\binom{d+m}{d-m}} = \frac{2m(2m-1)(2m-2)}{(d+m)(d+m-1)(d-m+1)} \le 2d$, summing over at most $q^m$ squarefree $D \in \mathcal M_m$ bounds the discrepancy at $s := m/d \in [\frac{2}{d}, \frac{331}{500})$ by
  $$2(1 + 2\sqrt{q})\, d\, \exp\big(d \cdot G_0(s)\big), \qquad G_0(s) := s\ln 2 + H(1 + s, 1 - s) - \frac{1 - s}{2}\ln q.$$
- **1D monotonicity and integer check:** On $(0, \frac{331}{500}]$, $G_0'(s) = \ln\!\left(\frac{\sqrt{q}(1 - s^2)}{2s^2}\right) > \ln\!\left(\frac{46}{2}\cdot\frac{1}{2}\right) > 0$, so $G_0(s) \le G_0(\frac{331}{500})$. Clearing denominators in $\exp(1000\, G_0(\frac{331}{500}))$ reduces $G_0(\frac{331}{500}) < 0$ to the exact integer inequality
  $$831^{1662} \;<\; 2^{662}\cdot 331^{1324}\cdot 169^{338}\cdot 2187^{169}$$
  (verified in exact integer arithmetic; the left/right $1000$-th root ratio is $0.998579\ldots < 2187^{-0.000184}$). Hence $|B_{j,k}| \ll d\, 2187^{-0.000184\, d}$ uniformly throughout Deletion A.

#### 4. Deletion B: $j, k \ge \frac{331}{500} d$ and $j + k > \frac{168}{125} d$ (including $j = d$ and/or $k = d$)
- Put $r := d - j \in [0, \frac{169}{500}d]$, $c := d - k \in [0, \frac{169}{500}d]$, and $L := j + k - d > \frac{43}{125}d = 0.344\, d$.
- Fix coprime cofactors $N \in \mathcal M_r, C \in \mathcal M_c$ (at most $q^{r+c} = q^{d-L}$ pairs, including $N = 1$ at $j = d$ and/or $C = 1$ at $k = d$). As in §4 of [shift-one-review-draft-v2.md](../f6561/shift-one-review-draft-v2.md#L448-L473), solutions $(D, E) \in \mathcal M_j \times \mathcal M_k$ to $CE - ND = 1$ are in bijection with $h \in \mathcal M_L$ via $D = L_C + h C$, $E = H_C + h N$ ($L_C = TC + R_C \in \mathcal M_{c+1}$, $H_C = (1 + NL_C)/C \in \mathcal M_{r+1}$, monic even when $r = c = 0$ because $\deg(NL_C) = r + c + 1 \ge 1$).
- **Prime-$\pi$ split (`v2` §4, covering all cubes $CN$, including $CN = 1$ at $j = k = d$):** Set $m_\pi := \lfloor \frac{d}{1000} \rfloor \ge 2$ (as $d \ge 2000$) and $L' := L - m_\pi > 0.343\, d > \frac{171}{500}d = 3\cdot\frac{57}{500}d \ge 684$. Since $m_\pi \ge 2$, $\#\mathcal P_{m_\pi} > \frac{2187^{m_\pi}}{2m_\pi} > 1000(m_\pi+1) > d \ge \deg(CN)$, so choose $\pi \in \mathcal P_{m_\pi}$ with $\pi \nmid CN$ and write $h = u + \pi(T + g)$ ($u \in V_{m_\pi}, g \in \mathcal M_{L'}$).
  - At most $2$ bad classes $u \in \mathcal B$ contribute $\le 2 q^{L'} \ll q^L \cdot 2187^{-d/1000}$.
  - Each good class $u \in V_{m_\pi} \setminus \mathcal B$ gives coprime monic pairs $(A_{1,u}, C\pi) \in \mathcal M_{c+m_\pi+1}\times\mathcal M_{c+m_\pi}$ and $(A_{2,u}, N\pi) \in \mathcal M_{r+m_\pi+1}\times\mathcal M_{r+m_\pi}$ with $(A_{2,u}/(N\pi) - A_{1,u}/(C\pi))' = (1/(CN\pi))' \ne 0$.
- **Derivative fibers (see Appendix B for the three regimes):** On $g \in \mathcal M_{L'}$ ($\tau := \lceil L'/3 \rceil$):
  - Regimes 1 and 3 (`v2` §3, Lemmas D, P, W) cost $\ll q^{(5/6)L' + 0.01 d} \le q^{L'}\cdot 2187^{-0.04 d}$.
  - In Regime 2 ($2 \le t_0 < m_r$, $t_0 \le \tau$), the separate degree sum gives
    $$m_r \le \deg D_{r,1} + \deg D_{r,2} \le (L' + 2c + 2m_\pi) + (L' + 2r + 2m_\pi) = 2(L + c + r) + 2m_\pi = 2d + 2m_\pi \le M_d := \left\lfloor \frac{1001}{500} d \right\rfloor.$$
    Since $M_d/\tau > 5 > 1 + 1/\sqrt{q}$, $\binom{M_d}{t_0}q^{t_0/2}$ increases strictly with $t_0 \in [1, \tau]$, so $\binom{m_r - 1}{t_0}q^{t_0/2} \le \binom{M_d}{\tau}q^{\tau/2}$. Dividing by $q^\tau$ leaves $\binom{M_d}{\tau}q^{-\tau/2} \le \exp\!\big(d\,\Phi(\tau/d)\big)$, where $\Phi(\sigma) := H(\frac{1001}{500}, \sigma) - \frac{\sigma}{2}\ln q$.
  - **1D monotonicity and integer check:** $\Phi'(\sigma) = \ln\!\left(\frac{1001/500 - \sigma}{\sigma\sqrt{q}}\right) < 0$ for all $\sigma > \frac{1001/500}{\sqrt{2187}+1} \approx 0.0419$. Since $\frac{\tau}{d} \ge \frac{L'}{3d} > \frac{57}{500} = 0.114 > 0.0419$, we have $\Phi(\tau/d) \le \Phi(\frac{57}{500})$. Clearing denominators in $\exp(1000\,\Phi(\frac{57}{500}))$ reduces $\Phi(\frac{57}{500}) < 0$ to the exact integer inequality
    $$1001^{2002} \;<\; 57^{114}\cdot 944^{1888}\cdot 2187^{57}$$
    (verified in exact integer arithmetic; the $1000$-th root ratio is $0.999035\ldots < 2187^{-0.000125}$). Bounding $2^{\omega(Q)} \ll 2187^{0.000025\, d}$ by Lemma W (`v2` §3, $\deg Q \le 4d$) leaves $\ll q^{L'}\cdot 2187^{-d/10000}$ per good class, hence $|B_{j,k}| \ll 2187^{-d/10000}$ throughout Deletion B.

#### 5. Aggregation outside $\mathcal R_d$
Summing $(j - \frac{2}{3}d)(k - \frac{2}{3}d) B_{j,k}$ over the at most $(d + 1)^2$ pairs outside $\mathcal R_d$ contributes $\ll d^5\, 2187^{-d/10000} \ll 2187^{-d/15000}$, leaving only $(j, k) \in \mathcal R_d$. $\square$

---

### Where a new argument is needed at $q = 2187$

Conditional on Sawin Theorem 1.7 and Sawin–Shusterman Theorem 2.1, the entire $\mathbb F_{2187}$ gap-$1$ problem reduces to proving
$$\sum_{\substack{0.662\, d \le j, k \le 0.682\, d \\ j + k \le 1.344\, d}} \left(j - \frac{2}{3} d\right)\left(k - \frac{2}{3} d\right) B_{j, k} \;=\; o(1) \qquad (d \to \infty)$$

No bound for this signed sum is claimed here.

## Appendix A: Derivation of $F_{\rho_a}$, $C_1(\rho_a)$, and $C_2(\rho_a)$

Fix integers $2 \le m \le d$ and $0 \le a \le d$, set $b := d - a$, and let $S_a \times S_b \subseteq S_d$ permute $\{1,\dots,a\} \sqcup \{a+1,\dots,d\}$. Define
$$\rho_a := \operatorname{Ind}_{S_a \times S_b}^{S_d}\!\big(\operatorname{sgn}_{S_a} \boxtimes \mathbf 1_{S_b}\big) \;\cong\; \bigwedge^a(\mathbb C^d),$$
where the isomorphism sends the $(S_a \times S_b)$-line $e_1 \wedge \cdots \wedge e_a \in \bigwedge^a(\mathbb C^d)$ (on which $S_a$ acts by $\operatorname{sgn}_{S_a}$ and $S_b$ trivially) and its $\binom{d}{a}$ coset translates $e_{i_1} \wedge \cdots \wedge e_{i_a}$ ($1 \le i_1 < \dots < i_a \le d$) to a basis of $\bigwedge^a(\mathbb C^d)$.

#### 1A. Trace identity $F_{\rho_a}(F) = (-1)^a b_a(F)$ for all $F \in \mathcal M_d$
In Sawin's Definition 1.6 (`2102.09730v2`, p. 4, lines 157–163), $V_F$ has basis $\mathcal O_F = \{(\alpha_1,\dots,\alpha_d) \in \overline{\mathbb F}_q^d : \prod_{u=1}^d (T - \alpha_u) = F(T)\}$, with commuting actions of $S_d$ (permuting coordinates) and $\operatorname{Frob}_q$ (raising coordinates to the $q$-th power, trivial on $\rho_a$). By Frobenius reciprocity,
$$(V_F \otimes \rho_a)^{S_d} \cong \big(V_F \otimes (\operatorname{sgn}_{S_a} \boxtimes \mathbf 1_{S_b})\big)^{S_a \times S_b}.$$
For geometric degree-$a$ divisors $E$ of $F$, the fibers $\mathcal O_{F,E}$ are precisely the $(S_a\times S_b)$-orbits, and the invariants decompose as a direct sum of their spaces $W_E$. Here $E$ is initially defined over $\overline{\mathbb F}_q$, not necessarily over $\mathbb F_q$. Frobenius permutes these summands according to its action on $E$; non-fixed summands give zero trace. A fixed $E$ is exactly a monic divisor in $\mathbb F_q[T]$, and we compute its contribution below:
- **Non-squarefree $E$ ($\mu(E) = 0$):** Every $\boldsymbol{\alpha} \in \mathcal O_{F, E}$ has $\alpha_u = \alpha_v$ for some $1 \le u < v \le a$. The transposition $(u\ v) \in S_a \times \{1\}$ fixes $e_{\boldsymbol{\alpha}}$ in $V_{F,E}$ and acts by $-1$ on $\operatorname{sgn}_{S_a}$, forcing $W_E = 0$.
- **Squarefree $E = P_1 \cdots P_r$ ($\mu(E) = (-1)^r$):** $E$ has $a$ distinct roots; fixing one ordering $(\xi_1,\dots,\xi_a)$, every $\boldsymbol{\alpha} \in \mathcal O_{F,E}$ has the form $(\xi_{\sigma(1)},\dots,\xi_{\sigma(a)}, \boldsymbol{\beta})$ for a unique $\sigma \in S_a$ and $\boldsymbol{\beta} \in \mathcal O_{F/E}$ (even if $F/E$ has repeated roots or shares roots with $E$). Thus $W_E$ is $1$-dimensional, spanned by $v_E := \sum_{\sigma \in S_a}\operatorname{sgn}(\sigma)\sum_{\boldsymbol{\beta} \in \mathcal O_{F/E}} e_{(\xi_{\sigma(1)},\dots,\xi_{\sigma(a)}, \boldsymbol{\beta})}$. Since $E, F/E \in \mathbb F_q[T]$, $\operatorname{Frob}_q$ permutes $\mathcal O_{F/E}$ and permutes $(\xi_1,\dots,\xi_a)$ as $r$ disjoint cycles of lengths $\deg P_t$, which has permutation sign $\prod_{t=1}^r (-1)^{\deg P_t - 1} = (-1)^{a - r} = (-1)^a\mu(E)$. Hence $\operatorname{Frob}_q(v_E) = (-1)^a\mu(E)\, v_E$.

Summing the trace over all $E \mid F$ of degree $a$ gives $F_{\rho_a}(F) = (-1)^a \sum_{E \mid F,\, \deg E = a} \mu(E) = (-1)^a b_a(F)$.

#### 1B. Exact formulas for $C_2(\rho_a)$ and $C_1(\rho_a)$
In Sawin (`2102.09730v2`, p. 5, lines 170–180, writing $h \in \{0,\dots,d\}$ for Sawin's summation index):
- **$V_{\rho_a}$ and $C_2(\rho_a)$:** Since $\rho_a \otimes \operatorname{sgn}_{S_d} \cong \operatorname{Ind}_{S_a \times S_b}^{S_d}(\mathbf 1_{S_a} \boxtimes \operatorname{sgn}_{S_b})$, Frobenius reciprocity gives
  $$V_{\rho_a} := \big((\mathbb C^{m-1})^{\otimes d} \otimes \rho_a \otimes \operatorname{sgn}_{S_d}\big)^{S_d} \cong \operatorname{Sym}^a(\mathbb C^{m-1}) \otimes \bigwedge^b(\mathbb C^{m-1}),$$
  so $\operatorname{tr}(\operatorname{Diag}(\lambda_1,\dots,\lambda_{m-1}), V_{\rho_a}) = [x^a y^b]\prod_{i=1}^{m-1}\frac{1 + y\lambda_i}{1 - x\lambda_i}$. Since $\frac{\partial}{\partial\lambda}\big|_{\lambda=1}\frac{1+y\lambda}{1-x\lambda} = \frac{x+y}{(1-x)^2}$,
  $$C_2(\rho_a) := \frac{\partial^{m-1}\operatorname{tr}(\operatorname{Diag}(\boldsymbol{\lambda}), V_{\rho_a})}{\partial\lambda_1\cdots\partial\lambda_{m-1}}\Big|_{\lambda_i = 1} = [x^a y^b]\frac{(x + y)^{m-1}}{(1 - x)^{2m - 2}} = \binom{m - 1}{d - a}\binom{d + m - 2}{d + 1 - m}$$
  (with $\binom{m-1}{d-a} = 0$ if $d - a > m - 1$).
- **$V^h_{\rho_a}$ and $C_1(\rho_a)$:** Restrict $\rho_a \cong \bigwedge^a(\mathbb C^{d-h} \oplus \mathbb C^h)$ to $S_{d-h} \times S_h$:
  $$\bigwedge^a\big(\mathbb C^{d-h} \oplus \mathbb C^h\big) \cong \bigoplus_{e=0}^a \left(\bigwedge^{a-e}\mathbb C^{d-h}\right) \boxtimes \left(\bigwedge^e \mathbb C^h\right).$$
  Taking $S_h$-invariants on $\bigwedge^e\mathbb C^h$: for $e = 0$ it is $\mathbb C$ (all $h \ge 0$); for $e = 1$ it is $(\mathbb C^h)^{S_h} \cong \mathbb C$ if $h \ge 1$ and $0$ if $h = 0$; for $e \ge 2$ it is $0$ (transposing the first two indices in any basis wedge $e_{j_1}\wedge\cdots\wedge e_{j_e}$ negates it). Applying Frobenius reciprocity on $S_{d-h}$ as above gives, for $V^h_{\rho_a} := \big((\mathbb C^m)^{\otimes(d-h)} \otimes \rho_a \otimes \operatorname{sgn}_{S_{d-h}}\big)^{S_{d-h}\times S_h}$,
  $$\sum_{h=0}^d v^h \operatorname{tr}(\operatorname{Diag}(\lambda_1,\dots,\lambda_m), V^h_{\rho_a}) = [x^a y^b]\!\left(1 + \sum_{h=1}^\infty v^h(y^h + x y^{h-1})\right)\prod_{i=1}^m\frac{1 + y\lambda_i}{1 - x\lambda_i} = [x^a y^b]\,\frac{1 + vx}{1 - vy}\prod_{i=1}^m\frac{1 + y\lambda_i}{1 - x\lambda_i}.$$
  Evaluating Sawin's two terms in $C_1(\rho_a) := \sum_{h=0}^d(-1)^h \frac{\partial^m\operatorname{tr}(\operatorname{Diag}(\boldsymbol{\lambda}), V^h_{\rho_a})}{\partial\lambda_1\cdots\partial\lambda_m}\big|_{\lambda_i=1} - \sum_{h=m}^d(-1)^{h-m}\binom{h}{m}\dim V^h_{\rho_a}$:
  1. Setting $v = -1$ and differentiating in $\lambda_1,\dots,\lambda_m$ at $1$ gives $[x^a y^b]\,\frac{1 - x}{1 + y}\cdot\frac{(x+y)^m}{(1-x)^{2m}} = [x^a y^b]\,\frac{(x+y)^m}{(1+y)(1-x)^{2m-1}}$.
  2. Writing $\frac{1+vx}{1-vy} = -\frac{x}{y} + \frac{x+y}{y(1-vy)}$, taking $\frac{1}{m!}\frac{\partial^m}{\partial v^m}\big|_{v=-1, \lambda_i=1}$ for $m \ge 2$ gives $[x^a y^b]\,\frac{(x+y)y^{m-1}}{(1+y)^{m+1}}\cdot\frac{(1+y)^m}{(1-x)^m} = [x^a y^b]\,\frac{(x+y)y^{m-1}}{(1+y)(1-x)^m}$.

  Subtracting and factoring $(x+y)^{m-1} - (y(1-x))^{m-1}$ using $(x+y) - y(1-x) = x(1+y)$ cancels $1 + y$ identically:
  $$C_1(\rho_a) = [x^a y^b]\, x\sum_{i=0}^{m-2}\frac{(x+y)^{m-1-i} y^i}{(1 - x)^{2m - 1 - i}} = \sum_{i=0}^{m-2}\binom{m - 1 - i}{d - a - i}\binom{d + m - 2 - i}{d - m}.$$

---

## Appendix B: Standalone two-form derivative-fiber bound for Deletion B

In Deletion B we have $p = 3$, $q = 3^7 = 2187$, $d \ge 2000$, $m_\pi = \lfloor d/1000 \rfloor \ge 2$, $L' = L - m_\pi > \frac{171}{500}d \ge 684$, and two coprime monic pairs $(A_1, M_1) \in \mathcal M_{m_1+1} \times \mathcal M_{m_1}$ ($m_1 = c + m_\pi$) and $(A_2, M_2) \in \mathcal M_{m_2+1} \times \mathcal M_{m_2}$ ($m_2 = r + m_\pi$) with $(A_1/M_1)' \ne (A_2/M_2)'$ and $L' + m_1 + m_2 = L + c + r + m_\pi = d + m_\pi$. Set $\tau := \lceil L'/3 \rceil = \lfloor\frac{L'-1}{3}\rfloor + 1$ and $M_d := \lfloor\frac{1001}{500}d\rfloor \ge 2d + 2m_\pi$.

Using only Lemmas W, R, D, and P already proved in §3 of [shift-one-review-draft-v2.md](../f6561/shift-one-review-draft-v2.md#L211-L315) (at $D = L', p = 3$):

1. **Fiber decomposition and degrees:** Write $g = r_0 + s^3 \in \mathcal M_{L'}$ with $r_0 \in \mathcal R$ ($|\mathcal R| = q^{L'-\tau}$, $r_0 \mapsto r_0' \in V_{L'}$ injective) and $s \in V_\tau$. Since $L' \ge 2$, $F_i(s) := A_i + (r_0 + s^3)M_i \in \mathcal M_{L'+m_i}$, and $D_{r_0,i} := M_i^2 r_0' + A_i' M_i - A_i M_i'$ satisfies $\deg D_{r_0,i} \le L' + 2m_i - 1$. Discard fibers with $D_{r_0,1}D_{r_0,2} = 0$ by Lemma R(1). Set $Q := M_2^2(A_1' M_1 - A_1 M_1') - M_1^2(A_2' M_2 - A_2 M_2') \ne 0$ ($\deg Q \le 2m_1 + 2m_2 < 3d$, $\deg(M_1 Q) < 5d$). Then $U_{r_0} := \gcd(E_{r_0,1}, E_{r_0,2}) \mid \operatorname{rad}(Q)$ ($\ell_{r_0} := \deg U_{r_0}$), and $U_{r_0} = U$ forces $\gcd(U, M_1) = 1$ and $r_0' \equiv -M_1^{-2}(A_1' M_1 - A_1 M_1') \pmod U$.
2. **Regime 1 ($\ell_{r_0} \ge \tau - 1$):** By Lemma D, $\#\{r_0 : U_{r_0} = U\} \le q^{-(\tau-1)}|\mathcal R|$, giving $\Sigma_1 \le 2^{\omega(Q)} q^{-(\tau-1)} |\mathcal R| q^\tau = q\cdot 2^{\omega(Q)} q^{L' - \tau} \le q\cdot 2^{\omega(Q)} q^{\frac{2}{3}L'}$.
3. **Regime 3 ($\ell_{r_0} \le \tau - 2$ and $\chi_{r_0}$ principal on $E_{r_0} = \widehat E_{r_0,1}\widehat E_{r_0,2}$):** Since $q$ is odd, principality forces $E_{1,r_0,1} \mid \widetilde E_{r_0,1} \mid U_{r_0} \mid \operatorname{rad}(Q)$, so $D_{r_0,1} = \lambda J Y^2$ with $\lambda \in \mathbb F_q^\times$ and monic squarefree $J \mid \operatorname{rad}(M_1 Q)$. Injectivity of $r_0 \mapsto r_0' \in V_{L'}$ and Lemma P give $\Sigma_3 \le (q-1)\,4^{\omega(M_1 Q)} q^{\lceil L'/2 \rceil + \tau} \le q^3\,4^{\omega(M_1 Q)} q^{\frac{5}{6}L'}$.
4. **Regime 2 ($\ell_{r_0} \le \tau - 2$ and $\chi_{r_0}$ nonprincipal on squarefree $E_{r_0}$):** Writing $s = u_0 + h_0 U_{r_0}$ ($u_0 \in V_{\ell_{r_0}}$, $h_0 \in V_{t_0}$, $t_0 := \tau - \ell_{r_0} \ge 2$) reduces the inner $h_0$-sum to $\sum_{\gcd(f^* + h_0, E_{r_0})=1} \chi_{r_0}(f^* + h_0)$, where
   $$m_{r_0} := \deg E_{r_0} \le \deg D_{r_0,1} + \deg D_{r_0,2} \le (L' + 2m_1 - 1) + (L' + 2m_2 - 1) = 2d + 2m_\pi - 2 < M_d.$$
   If $t_0 \ge m_{r_0}$ the $h_0$-sum vanishes by orthogonality; if $2 \le t_0 < m_{r_0}$, **SS Theorem 2.1** bounds it by $(\sqrt{q} + 1)\binom{m_{r_0}-1}{t_0}q^{t_0/2} \le (\sqrt{q}+1)\binom{M_d}{t_0}q^{t_0/2}$. Since $\frac{\binom{M_d}{t_0}q^{t_0/2}}{\binom{M_d}{t_0-1}q^{(t_0-1)/2}} = \frac{M_d - t_0 + 1}{t_0}\sqrt{q} > \frac{2d - d/3}{d/3 + 1}\sqrt{q} > 1$ for all $1 \le t_0 \le \tau$, this is at most $(\sqrt{q}+1)\binom{M_d}{\tau}q^{\tau/2}$. Summing over $u_0 \in V_{\ell_{r_0}}$ ($q^{\ell_{r_0}}$ terms) cancels $q^{-\ell_{r_0}}$ from Lemma D across the $\le 2^{\omega(Q)}$ divisors $U \mid \operatorname{rad}(Q)$:
   $$\Sigma_2 \le (\sqrt{q} + 1)\,2^{\omega(Q)}|\mathcal R|\,q^{\tau/2}\binom{M_d}{\tau} = (\sqrt{q} + 1)\,2^{\omega(Q)}\,q^{L'}\cdot\binom{M_d}{\tau}q^{-\tau/2},$$
   which then feeds directly into $\binom{M_d}{\tau}q^{-\tau/2} \le \exp(d\,\Phi(\tau/d)) \le \exp(d\,\Phi(\frac{57}{500}))$, the integer check $1001^{2002} < 57^{114}\cdot 944^{1888}\cdot 2187^{57}$, and Lemma W.
