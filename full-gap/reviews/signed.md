> **Informal audit or independent derivation · no formal certification.** [Scope and assumptions](../README.md) · [Original hashes and edits](../SOURCES.tsv) · [Reproduction](../CHECKS.md). Line numbers and digest references refer to the original records.

# Independent audit of signed denominators v1 and its error budget

**Verdict, 16 December 2026 UTC.** The repaired joint zero-mode estimate and the two reductions survive my checks, assuming the named published progression and translated-character theorems in the [base audit](smooth-and-inverse.md). The choice A zero mode is stretched exponential in $n$, as clarified in the text. The fixed-$\delta$ transfer by itself would not justify these sequences. The stated uniform estimates suffice after the separate checks below. **Neither retained signed sum is shown to be $o(1)$.**

* With Python 3.9.6 and bytecode disabled I reran the inverse, projector and extra checks from the completed snapshot. All three outputs match byte for byte. The independent [edge script](../checks/early/signed-v1/edge_checks.py) and results use separate polynomial arithmetic. The earlier partial folder without the final manifest is not the reviewed version.

## 1. Exact retained expression

Set $q=729$, $R_z$ to exclude all primes of degree **strictly less** than the integer $z$, and $\varepsilon=+1$ for original $j\le k$ and $-1$ after swapping an originally reversed pair. Write $x=j/n,y=k/n$ after sorting. Sum both signs for $j<k$ and only $+1$ for equality. The transfer region is exactly the original smooth support intersected with
\[
 x>.6,\quad x\le y<10500/12167,\quad x>(16501/20000)y,\quad
 x+y<1.575,\quad g(x,y)>-1/20000,
\]
where $g$ is the [transfer entropy function](transfer.md). There is no symmetry assumption. Weights are $n^2 f(j/n)f(k/n)$. Group the complementary divisibilities $D\mid A,E\mid B$ by degrees $d,e$ on primes below $z$. Sort $DC,EZ$ by length as $Q,P$ of degrees $r\le s$. At a tie use the original order. Replace $\varepsilon$ by $-\varepsilon$ on this second swap only in the inverse phase, not in the scalar monic subtraction. Put $u=n-s,m=r-u$. Each side has exactly one small part and a coefficient equal to $\mu$ of the entire side times its small-part selector (degree and admissible subsets). The denominator is $q^{r+s}$.

Define $\mathcal T_g^*$ from (4) minus (5) of the [signed note](../notes/signed-denominators.md), or equivalently by
\[
 q^{-r-s}\sum_{Q,P}\alpha_Q\beta_P
 \sum_{\substack{G\mid Q\\\deg G=g}}
 \sum_{A\bmod G}^{*}\mathbf e(AP/G)
 \left(q^{-u}\!\!\!\sum_{\substack{B\in\mathcal M_u\\(B,Q)=1}}
   \mathbf e(-\varepsilon A\bar B/G)
  -\frac{\phi(Q)}{|Q|}\frac{\mu(G)}{\phi(G)}\right).
\]
The displayed $\varepsilon$ includes both orientation decisions. Here $A$ is a reduced numerator and $B$ is the new complementary monic, local dummy variables. This is the entire nonzero $W$ packet projected to degree $g$. The zero-extended kernel on the residue ring must be Fourier expanded **before** any restriction to the monic translate. In particular do not insert $(P,Q)=1$ again into this projection.

For each regime $\mathcal V_n$ is the stated weighted sum over ordered retained pairs, then $d,e$, then the retained $g$ of $\mathcal T_g^*$. In B there is an alternative replacing the last sum by the sum of (8) of the signed note with $\ell,v\ge0$, $\ell+v<\min(m,100\log_q n)$. This alternative starts from coprime $Q,P$, and concerns gcds of the **original** $W$ with both polynomials. It cannot be intersected with the projection cutoff without a new bound.

## 2. Zero mode, failure and repair

In a fixed $d,e$ group the original zero mode is the coefficient sum $\sum_{(D,E)=1}\ell_D\ell_E/|DE|$ times the coprime mean $V_{j,k}(z)$ of the two marked signs. Its scalar has modulus at most one by counting monics at these degrees. This separation holds because marked factors are rough and all primes of $D,E$ are below $z$. Reordering changes neither the scalar nor the joint mean.

**Failed bound in B.** Removing coprimality by a union bound loses $O_q(q^{-z})$. Eventually $1/(q\log n)\le q^{-z}\le1/\log n$. Even $n^4$ times this majorant does not tend to zero. This is a failure of a proof by that majorant. At $j=k=z$ the exact coprimality correction to the product of the one-sided means is $-\#\mathcal P_z/q^{2z}$, since both marked polynomials would have to be single primes. This is an algebraic check outside the asymptotic marked range.

**Valid repair.** For $d=\deg p$, let $a=(X/q)^d,b=(Y/q)^d$. The local possibilities at retained primes are neither, left or right, giving $1-a-b$, while omitted primes give 1. Formally divide by the two one-variable products for all primes. Restoring the omitted primes gives the two low-prime inverse products. At retained primes the remaining factor is $1-ab/((1-a)(1-b))$. At common absolute coefficient radius $1<R\le q^{1/4}$ the norm of its difference from 1 is at most $(R/q)^{2d}/(1-(R/q)^d)^2$. The sum over primes is uniformly finite since $R^2/q\le q^{-1/2}$. Thus, including the polynomial $(1-X)(1-Y)$,
\[
 |V_{j,k}(z)|\ll_q R^{-j-k}M_z(R)^2,\qquad
 M_z(R)=\prod_{\deg p<z}(1-(R/q)^{\deg p})^{-1}.
\]
No absolute convergence of the uncorrected product at $R>1$ is invoked. This series describes **independent monics restricted by coprimality**, not the translated pair. It is valid specifically at $W=0$.

In A, $R=e^{1/z}$ gives $\log M_z\le\log z+O_q(1)$ by bounding $\sum_{d<z}(e^{d/z}-1)/d$ and the convergent higher powers. The cost over all blocks and groups is at most $O_{q,f}(n^6z^2 e^{-1.198n/z})$, a stretched exponential after absorbing polynomial factors. It would be unjustified to read the table's “exponentially small” as $O(e^{-cn})$ in A. In B, $R=q^{1/4}$ gives $\log M_z=O_q(q^{z/4})=O_q((\log n)^{1/4})$. This gives $O_{q,f}(n^{6+o(1)}q^{-1.198n/4})$. The exponent $1.198$ is conservative since $j+k>1.2n$ here.

## 3. Regimes, quantifiers and budgets

| Cost after normalization | A | B |
|---|---|---|
| Cutoff | $\delta=n^{-1/5}$, $z=\lceil n^{4/5}\rceil$ | $z=\max(2,\lceil\log_q\log n\rceil)$, $\delta=z/n$ for sufficiently large $n$ |
| Smooth reduction | $O_{q,f}(q^{-n/200000}+n^{-1/5})$ | $O_{q,f}(q^{-n/200000}+z/n)$ |
| Transfer and complementary flags | $O_{q,f}(n^{4/5}K^{-K}+n^4 q^{-n/200000})$ | $O_{q,f}(n^4 q^{-n/200000})$ |
| Strip | delete $k-j\le n^{1/10}$ at $O_{q,f}(n^{-1/10})$ | keep equality and all neighboring degrees |
| Dual cutoff, retain strict inequality | $r-g<30z\log n$ | $r-g<80\log_q n$ |
| Dual tail | $O_{q,f}(n^{-20})$ | $O_{q,f}(n^{-12+o(1)})$ |
| Alternate two-gcd tail | unused | $O_{q,f}(n^{-12+o(1)})$ |

The [transfer check](transfer.md) gives strict natural-log margins greater than $4.669214\cdot10^{-6}$, $1.4411871\cdot10^{-5}$ and $7.999014\cdot10^{-6}$ respectively after reserving $(\log729)/200000$. In A the hypothesis $\delta\le10^{-9}$ alone requires $n\ge10^{45}$ and $K=\lfloor10^{-6}/(16\delta)\rfloor\ge62$. The degree bound $(4K+6)z\le.512\cdot10^{-6} n$, factorial tails, number of distinct primes, sieve corrections and character exclusions all use uniform bounds in the indicated ranges. The smoothing estimate uses only the fixed filter. No large-$n$ bound with uncontrolled dependence on a fixed $\delta$ is moved to this sequence. The strip costs $O(n^2n^{1.1}z^{-4})=O(n^{-.1})$ using the direct two-sided rough sieve. In B the full primorial degree is $\le(q^z-q)/(q-1)=O_q(\log n)$, eventually below $10^{-6}n$. Exact expansions have unit-bounded coefficients and no replacement tail. On this scale the rough sieve alone would give $O(n^3/z^4)$ even on the diagonal. Neither regime needs a repeated-prime estimate carrying $2^{1/\delta}$.

The [signed estimate and first moment](signed-audit.md) give the remaining powers explicitly. For the dual tail use $(g+1)M_z^2 R^{-(r-g)}$ per group. The exterior costs are $n^2$ times at most $O(n^2)$ ordered degree pairs, $O(n^2)$ sieve degree pairs and $O(n)$ denominator lengths. Hence in A the exponent is at most $7+1+2-30=-20$, in B $7+1-20+o(1)=-12+o(1)$. In the alternative B version there are two gcd lengths instead of one, so $8+5-25+o(1)=-12+o(1)$ using the kernel moment. The power $5$ includes the bound for the normalized divisor-weighted mean with the unit condition and the $1$ on a miss. Strict cutoff equality belongs to the discarded tail. The bounds are deductions for $n\to\infty$, without an effective onset.

In the separate [fixed-cutoff rough-part argument](projection.md), the order is first $\limsup_n$ at each fixed $\delta$, then $\delta\downarrow0$. The term $q^{-z/2+o_q(n)}$ in that argument cannot be used as a varying-cutoff estimate here. Conversely the logarithmic total-denominator result is not a statement at every fixed positive $\delta$.

## 4. Edge cases and status

* The old zero mode and the constant of the dual transform are distinct. The latter is $-\sum_{J\mid Q,\deg J>u}\mu(J)/|J|$, positive $q^{-r}$ for prime $Q$ and negative $-q^{-r}$ for two primes individually of degrees at most $u$ with $r>u$.
* With $C=Z=T^2+1$, $B=T$, $\varepsilon=1$ over $\mathbb F_3$, the two Ramanujan contributions are $1,-1$. They cancel only in the complete projection. An extra condition $(C,Z)=1$ changes separate projections. Similarly the full grouped formula must extend over $P,Q$ sharing a factor. The monic phase matters on the restricted space. My direct residue test with $Q=T^2+1,s=3,u=1$ gave zero reconstruction mismatches with the phase and 21 out of 27 without it.
* The independent transfer tests give raw $4,-4$ for the allowed $E=J=T+1$ overlap. My group tests give 448 nonzero projections with $(C,Z)\ne1$ across 2,592 cases. For unrestricted inputs the original zero-mode grouping needs $\mathbf1_{(P,D)=1}$ even though actual support ensures it.
* In the alternative original-mode partition the inverse requires $(Q,P)=1$. Writing $W=JLw$, the reduced condition is $(w,GH)=1$, with possible shared factors with $JL$. My gcd test independently reproduces 5,592 such modes per sign at $r=s=4,n=5$ over $\mathbb F_3$. The kernel majorant is $1+q^{p'}\mathbf1_{\rm hit}$, not zero on a miss.
* I compared the joint series with the factored repair via two separate integer coefficient constructions at $q=729$ through bidegree $(12,12)$ for each $z=1,2,3,4$, totaling 676 coefficients. Another 100 coefficients at $q=3$ were also checked directly on pairs of monics. These are diagnostic identities only. They do not validate an asymptotic by computation.

**Established reduction from the cited inputs.** With either allowed retention used consistently,
\[
 \Delta_n=\mathcal V_n+O_{q,f}(n^{-1/10})\quad\text{in A},\qquad
 \Delta_n=\mathcal V_n+O_{q,f}(z/n)\quad\text{in B}.
\]
**Open.** The required scalar estimate is $\mathcal V_n=o(1)$, equivalent in each version to the original goal. In particular $g=r$ is present at every retained degree group in the dual version, and $\ell=v=0$ remains in the alternative. A bound only at the single endpoint would still need to handle the neighboring retained terms or show their joint cancellation. The [absolute-bin obstruction](fourier-bin.md) rules out the indicated absolute argument. The [signed remainder analysis](signed-remainder.md) disposes of equal fractions and large common factors in a sufficient second-moment approach, leaving a specified small-gcd correlation unproved. The scalar conclusion does not follow from any of the verified cutoff errors.
