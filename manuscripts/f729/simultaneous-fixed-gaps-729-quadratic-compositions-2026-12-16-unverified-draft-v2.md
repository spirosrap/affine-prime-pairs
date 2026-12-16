# Simultaneous irreducibility at fixed gaps in quadratic compositions over $\mathbb F_{729}$

**UNVERIFIED research draft · v2 · 16 December 2026 · Priority open**

## Abstract

Among distinct compositions of $k$ monic quadratics over $\mathbb F_{729}$, consider the proportion for which a prescribed collection of constant translates are all irreducible. We give a candidate proof of a positive limiting proportion for six simultaneous translates, including gaps $1$ and $-1$. Every prescribed nonzero constant gap belongs to a six-translate pattern covered by the construction. A fixed outer word of length $49$ permits every inner continuation. The argument combines an orbit calculation in $\mathbb F_{27}$ with a deterministic reduction of the image of $\mathbb F_{729}$ to that subfield. A finite system gives the limiting proportion and a uniform error bound. All density statements concern the thin family of compositions.

## 1. Statement and quantifiers

Put $K=\mathbb F_{729}$, $q=729$, and $f_c(X)=X^2+c$ for $c\in K$. For $k\ge 1$ put $n=2^k$ and let $\mathcal D_k$ be the set of distinct polynomials obtained by composing $k$ monic quadratics in $K[T]$. For any set $0\in H\subseteq K$ define

$$
N_k(H)=\#\{F\in\mathcal D_k:\ F+h\text{ is irreducible over }K
                    \text{ for every } h\in H\}.
$$

We count the base polynomial $F$ once. A word lists constants from the outermost quadratic to the innermost. Extending the word means composing on the right.

**Proposed theorem.** For every such $H$ there is a rational $\delta(H)\in[0,1]$ such that for every $k\ge1$,

$$
|\mathcal D_k|=q^{k+1},\qquad
0\le \frac{N_k(H)}{q^{k+1}}-\delta(H)
\le \left(\frac{728}{729}\right)^k
=n^{-\log_2(729/728)}.                                      \tag{1}
$$

Choose $i\in K$ with $i^2=-1$ and let $C_{91}$ be the subgroup of $K^\times$ of order $91$. For either sign $\sigma\in\{1,-1\}$ and every $w\in C_{91}$, set

$$
H_{w,\sigma}=w\big(\mathbb F_3\ \cup\ (\sigma i+\mathbb F_3)\big).
$$

For each $w,\sigma$ as above and every $H$ satisfying $0\in H\subseteq H_{w,\sigma}$, we propose the bounds

$$
\delta(H)\ \ge\ 729^{-49},\qquad
N_k(H)\ \ge\ 729^{k+1-49}\quad(k\ge49).                         \tag{2}
$$

More precisely, each $H_{w,\sigma}$ has a fixed length-$49$ prefix, independent of $k$, that works for all its shifts together, all choices of the remaining $k-49$ constants in $K$, and every final input translation. In particular $H_{1,1}=\{0,1,-1,i,i+1,i-1\}$. For **each** $h\in K^\times$ there exists a pattern $H_{w,\sigma}$ containing $0,h$. Thus (1)–(2) hold for $\{0,h\}$ with uniform bounds. The pattern and prefix may depend on $h$. Requiring every shift in $K$ at once would already fail the first test in §2.

**Scope.** The denominator in (1) is the number $q^{k+1}=q\,n^{\log_2 q}$ of distinct members of $\mathcal D_k$. Their proportion among all $q^n$ monic polynomials tends to zero. Even for gap $1$, (1)–(2) give no unrestricted twin-prime asymptotic. The lower bound counts one prescribed prefix and makes no optimality claim.

## 2. Distinct polynomials and the simultaneous critical-value test

### 2.1. Normal form

Set $P_0(X)=X$ and $P_j=P_{j-1}\circ f_{c_j}$. Every element of $\mathcal D_k$ has exactly one description

$$
F(T)=P_k(T+a),\qquad (c_1,\ldots,c_k,a)\in K^{k+1}.              \tag{3}
$$

Indeed, a monic quadratic has the form $(X+b)^2+c$ since $2$ is invertible. In a composition, adding $b$ to the output of the next inner quadratic changes only its constant. Moving inward leaves just the last input translation. Conversely $f_{c_k}(T+a)$ is itself a monic quadratic. To see uniqueness, compare $U^2+c=V^2+d$ with $U,V$ monic of the same positive degree. In

$$
(U-V)(U+V)=d-c
$$

the second factor has positive degree since its leading coefficient is $2$. Thus $U=V$ and $c=d$. Removing one quadratic at a time leaves equality of the two linear polynomials. This argument covers reducible outputs as well. It proves the denominator in (1) and shows that adding $h$ to the output replaces just $c_1$ by $c_1+h$.

### 2.2. Criterion

Let $\mathcal N$ be the nonzero nonsquares of $K$ and put

$$
G_H=\bigcap_{h\in H}(\mathcal N-h).
$$

The polynomial (3) is counted by $N_k(H)$ exactly when

$$
P_{j-1}(c_j)=P_j(0)\in G_H\qquad(1\le j\le k).                 \tag{4}
$$

At $j=1$, $X^2+c_1+h$ is irreducible exactly when $-(c_1+h)$ is a nonsquare. Since $q\equiv1\pmod4$, $-1$ is a square in $K$. This yields (4) at the first step, including rejection of zero.

For $j\ge2$ suppose $Q=P_{j-1}+h$ is irreducible. It is monic of even degree $d=2^{j-1}$. Let $\xi$ be a root in $E=\mathbb F_{q^d}$, and take $\eta$ with $\eta^2=\xi-c_j$. Then $K(\eta)$ contains $K(\xi)=E$ since $\xi=\eta^2+c_j$. The polynomial $Q(X^2+c_j)$ has degree $2d$ and root $\eta$. It is irreducible exactly when $[K(\eta):E]=2$, equivalently when $\xi-c_j$ is a nonsquare in $E$.

For $z\in E^\times$,

$$
\operatorname{N}_{E/K}(z)^{(q-1)/2}=z^{(q^d-1)/2}.
$$

Thus nonsquareness is equivalent to nonsquareness of the norm, with zero excluded in both fields. The conjugates of $\xi$ give

$$
\operatorname{N}_{E/K}(\xi-c_j)=(-1)^d Q(c_j)=P_{j-1}(c_j)+h.
$$

This proves the step separately for each $h$. A factorization of any shifted prefix into nonconstant factors persists on every further nonconstant substitution. Translation of the variable is an automorphism of $K[T]$. These facts give both implications in (4), without an assumption on possible factor degrees.

## 3. Limiting density and a criterion for positivity

By (3) a uniform polynomial corresponds to independent uniform constants and a uniform $a$. Translation leaves (4) unchanged. For an accepted prefix $P$ record just the subset

$$
S=\{x\in K:P(x)\in G_H\}.
$$

Here $P$ is evaluated as a function on $K$. Initially $S=G_H$. By (4) the next letter $c$ must lie in $S$. Otherwise the word is rejected permanently. On success the next state is

$$
S_c=\{x\in K:x^2+c\in S\}.
$$

The state $K$ accepts every letter and remains $K$. At each proper subset, including the empty set, the conditional probability of accepting the next letter is at most $r=(q-1)/q$. Thus the probability of accepting $k$ letters while avoiding $K$ through step $k$ is at most $r^k$, by conditioning successively on the past.

Let $D(S)$ be the probability of ever reaching $K$ before rejection, starting from $S$. First-step conditioning gives

$$
D(K)=1,\qquad D(S)=\frac1q\sum_{c\in S}D(S_c)\quad(S\subsetneq K),
\qquad \delta(H)=D(G_H).                                      \tag{5}
$$

The matrix $M$ of transitions among proper subsets has rational entries and row sums at most $r<1$. Thus $I-M$ is invertible by the convergent geometric series, and its inverse is rational by finite-dimensional linear algebra. This gives a unique rational solution. Eventual arrival at $K$ implies acceptance through step $k$ for every $k$. The excess probability of acceptance through step $k$ is bounded by the probability of acceptance while still avoiding $K$, proving (1).

In particular $\delta(H)>0$ exactly when there exists a finite accepted prefix $P$ with $P(K)\subseteq G_H$. Indeed reaching $K$ is a countable union of finite-word events, and a specific such prefix of length $m$ has probability $q^{-m}$. Proving positivity therefore requires a reachability argument. Regularity of the language alone would allow the acceptance probability to tend to zero.

## 4. Six outer constants and a word over the subfield

We use the standard elementary facts that finite fields have cyclic multiplicative groups and that the subfields of $\mathbb F_{3^6}$ correspond to divisors of $6$. Write $L=\mathbb F_{27}$. The chosen $i$ lies in $\mathbb F_9$ and is outside $L$, since $27\equiv3\pmod4$. Hence

$$
K=L\oplus iL,\qquad \bar v=v^{27},\qquad \bar i=-i.
$$

The cubic $X^3-X-1$ has no root in $\mathbb F_3$, so is irreducible there. Choose a root $\alpha\in L$. Directly,

$$
\alpha^3=\alpha+1,\quad \alpha^9=\alpha-1,\quad
\alpha^{13}=\alpha(\alpha+1)(\alpha-1)=1 .
$$

Since $\alpha\ne1$ and $13$ is prime, $\alpha$ has order $13$.

### 4.1. A common nonsquare calculation

Define

$$
\mathcal U=\{\alpha+s+\varepsilon i:s\in\mathbb F_3,\quad
                    \varepsilon\in\{1,-1\}\},\qquad
E_0=\mathbb F_3\cup(\alpha+\mathbb F_3).
$$

For every $u\in\mathcal U$ we claim

$$
u+E_0\subseteq\mathcal N.                                      \tag{6}
$$

Indeed $u+t=x+\varepsilon i$ for $t\in E_0$, with $x=\alpha+s'$ or $x=-\alpha+s'$ for $s'\in\mathbb F_3$ because $2=-1$. Thus $x^3-x=\pm1$, so the three successive conjugates of $x$ over $\mathbb F_3$ comprise $x+\mathbb F_3$. The norm of $x+\varepsilon i$ to $L$ is $x^2+1$. Using $\prod_{a\in\mathbb F_3}(z+a)=z^3-z$ and $i^3-i=i$ gives

$$
\begin{aligned}
\operatorname{N}_{K/\mathbb F_3}(u+t)
&=\prod_{a\in\mathbb F_3}\big((x+a)^2+1\big)\\
&=\big((x+i)^3-(x+i)\big)\big((x-i)^3-(x-i)\big)\\
&=(x^3-x)^2-(i^3-i)^2=1-i^2=2=-1 .
\end{aligned}
$$

The total norm is the power $(729-1)/(3-1)=364$, precisely the quadratic character on $K^\times$ with values identified with $\{1,-1\}$ in $\mathbb F_3$. This proves (6).

### 4.2. The six tests in word order

For $u\in\mathcal U$ define

$$
B_u=f_u\circ f_0\circ f_{-1}\circ f_{-1}\circ f_{-1}\circ f_1 .
$$

Let $B_{u,j}$ be its length-$j$ outer prefix, with $B_{u,0}=X$. Evaluating each new constant through the preceding maps gives the following individual tests.

| $j$ | $1$ | $2$ | $3$ | $4$ | $5$ | $6$ |
|---|---|---|---|---|---|---|
| $c_j$ | $u$ | $0$ | $-1$ | $-1$ | $-1$ | $1$ |
| $B_{u,j-1}(c_j)$ | $u$ | $u$ | $u+1$ | $u$ | $u+1$ | $u$ |

For example, in the last test the input $1$ passes through $0,-1,0,0$ before $f_u$. All entries in the last row belong to $\mathcal N$ by (6). Since $B_{u,j}+(u'-u)=B_{u',j}$ for $j\ge1$, the same table proves simultaneous acceptance for $H=\mathcal U-u$.

### 4.3. The image of $L$ in evaluation order

We need the stronger fact

$$
B_u(L)\subseteq\mathcal N\qquad(u\in\mathcal U).                 \tag{7}
$$

For $L\setminus\mathbb F_3$, define $A_+,B_+,C_+,D_+$ to be the sets of powers of $\alpha$ with the following exponent sets, respectively, modulo $13$.

| Orbit | Exponents |
|---|---|
| $A_+$ | $1,3,9$ |
| $B_+$ | $2,6,5$ |
| $C_+$ | $4,12,10$ |
| $D_+$ | $8,11,7$ |

Multiplication of exponents by $3$ cycles each row. The rows exhaust the nonidentity elements of $\langle\alpha\rangle$. Their negatives are disjoint from that subgroup since $-1$ has order $2$. Together they account for all $24$ elements in question. Write $A=A_+\cup(-A_+)$, and likewise for $B,C,D$. The sign refers to negating a field element. Squaring each unsigned class gives the next positive orbit cyclically, by doubling the exponents.

The translations in the table below follow from

$$
A_+=\alpha+\mathbb F_3,\qquad C_+=B_+-1,\qquad D_+=-B_+-1 .
$$

For the second equality use $\alpha^4=\alpha^2+\alpha=(\alpha-1)^2-1$, with $\alpha-1=\alpha^9$ conjugate to $\alpha$. For the third, square $\alpha^2+\alpha$ and use $\alpha^3=\alpha+1$ to get $\alpha^8=-\alpha^2-1$. Cubing each identity supplies the other conjugates.

| Input class | $f_1(x)=x^2+1$ | $f_{-1}(x)=x^2-1$ | $f_0(x)=x^2$ |
|---|---|---|---|
| $A$ | $-D_+$ | $C_+$ | $B_+$ |
| $B$ | $B_+$ | $-D_+$ | $C_+$ |
| $C$ | $-B_+$ | $-C_+$ | $D_+$ |
| $D$ | $A_+$ | $A_+$ | $A_+$ |

For instance $C_+-1=B_+-2=B_++1=-D_+$ and $D_+-1=-B_++1=-C_+$. Translation by either sign of $1$ preserves $A_+$. These checks also explain the signs in the middle column.

Evaluate the five inner maps of $B_u$ from right to left. We can forget the sign of each intermediate orbit because the next operation begins by squaring. The sets of classes met are

$$
\{A,B,C,D\}\xrightarrow{f_1}\{A,B,D\}
\xrightarrow{f_{-1}}\{A,C,D\}\xrightarrow{f_{-1}}\{A,C\}
\xrightarrow{f_{-1}}\{C\}\xrightarrow{f_0}\{D\}.
$$

The square in the outermost $f_u$ sends $D$ into **$A_+$**, since $2\cdot 8\equiv3\pmod{13}$. Thus the output on $L\setminus\mathbb F_3$ lies in $u+\alpha+\mathbb F_3$. On $\mathbb F_3$ every operation up to and including the last square stays in $\mathbb F_3$, so the output lies in $u+\mathbb F_3$. This proves (7) by (6).

## 5. A deterministic word of length 43 mapping $K$ into $L$

We first construct the maps in **evaluation order**. The target is a single polynomial $R$ with all constants in $L$ and $R(K)\subseteq L$. Each choice below is made for the whole current image.

### 5.1. Three squarings

After three applications of $f_0$ the image is

$$
I_0=\{x^8:x\in K\}=\{0\}\cup C_{91},
$$

since $K^\times$ is cyclic of order $728=8\cdot91$. The intersection $C_{91}\cap L^\times$ has size $\gcd(91,26)=13$. No element of $C_{91}$ is in $iL$, since a nonzero $v\in iL$ satisfies $v^{27}=-v$, hence $v^{26}=-1$, impossible in a group of odd order. Put $J=L\cup iL$. The image $I_0$ is stable under conjugation, which has fixed field $L$. Thus $I_0\setminus J$ has $91-13=78$ elements in exactly $39$ conjugate pairs. This count pertains to the image after the three squarings.

### 5.2. Removing pairs from the current image

Every $f_b$ with $b\in L$ commutes with conjugation and satisfies

$$
f_b(L)\subseteq L,\qquad f_b(iL)\subseteq L.
$$

For a conjugation-stable set $I\subseteq K$, let $m(I)=|I\setminus J|/2$. If $m(I)>0$, choose $v$ in **$I\setminus J$** and set

$$
b=-\frac{v^2+\bar v^{\,2}}2\in L.
$$

Then

$$
f_b(v)=\frac{v^2-\bar v^{\,2}}2,\qquad
f_b(\bar v)=-f_b(v).
$$

Writing $v=x+iy$ with $x,y\in L^\times$ shows that $f_b(v)=2xyi\in iL$. Both members of the selected pair have therefore entered $J$. Values already in $J$ go into $L$. Every other pair outside $J$ gives at most one pair outside $J$, by conjugation equivariance. Images of different pairs may coincide. Consequently

$$
m(f_b(I))\le m(I)-1\qquad\text{if }m(I)>0.                       \tag{8}
$$

For $j=1,\ldots,39$ apply this rule to $I_{j-1}$, choosing $b_j=0$ if $m(I_{j-1})=0$, and put $I_j=f_{b_j}(I_{j-1})$. To specify one word unambiguously, whenever a choice is needed take the eligible $v$ with lexicographically first coordinate vector in the basis $(1,\alpha,\alpha^2,i,i\alpha,i\alpha^2)$ over $\mathbb F_3$, using the order $0<1<2$ in each of the six positions. Any eligible choice gives (8).

The sets remain conjugation-stable and $m(I_j)\le39-j$. Thus $I_{39}\subseteq J$. One final $f_0$ sends the whole image into $L$, including the last pair that may have landed in $iL$. This argument needs no independence between inputs.

### 5.3. Reversal and all intervening tests

The chronological list of operations on a field element is

$$
0,0,0,b_1,\ldots,b_{39},0.
$$

Its outer-to-inner word is the reverse list. In particular

$$
R=f_0\circ f_{b_{39}}\circ\cdots\circ f_{b_1}\circ f_0^{\circ3},
\qquad R(K)\subseteq L,\qquad \operatorname{length}(R)=43.      \tag{9}
$$

Fix one such $R$ for all six choices of $u$. The proposed prefix $W_u=B_u\circ R$ has the following $6+43=49$ letters in word order.

$$
\underbrace{u,0,-1,-1,-1,1}_{B_u},\quad
\underbrace{0,b_{39},\ldots,b_1,0,0,0}_{R}.                     \tag{10}
$$

The intermediate images in §5.2 followed evaluation order. They cannot by themselves justify acceptance in word order. To check this separately, let $r_1,\ldots,r_{43}$ be the letters of $R$ in (10) and $R_t=f_{r_1}\circ\cdots\circ f_{r_t}$ with $R_0=X$. For **every** $0\le t<43$, the next letter $r_{t+1}$ lies in $L$ and $R_t(L)\subseteq L$. Thus for every $u'\in\mathcal U$ the critical value for the shift $u'-u$ is

$$
(B_u\circ R_t)(r_{t+1})+(u'-u)
=B_{u'}\big(R_t(r_{t+1})\big)\in\mathcal N                       \tag{11}
$$

by (7). This includes $t=0$, the reversed choices, and every zero used for padding. Together with §4.2 it verifies all $49$ tests. Now (9) and (7) imply

$$
W_u(K)+(u'-u)=B_{u'}(R(K))\subseteq\mathcal N
\qquad(u'\in\mathcal U).
$$

Hence $W_u(K)\subseteq G_{\mathcal U-u}$. Every further inner word over $K$ takes $K$ into $K$, so all future tests pass. This last image argument is used only after checking the prefix itself.

## 6. Fixed patterns, scaling and counting

For $u=\alpha+\sigma i$ we have $\mathcal U-u=H_{1,\sigma}$, since the difference of the two imaginary coefficients is $-2\sigma=\sigma$ in characteristic three. In particular, one base polynomial with the prefix for $u=\alpha+i$ works for all six shifts of $H_{1,1}$ together.

Fix $w\in C_{91}$. Let $d_*=2^{49}$ be the degree of (10). Since $\gcd(d_*,91)=1$, there is $s\in C_{91}$ with $s^{-d_*}=w$. For the word $W=W_u$ define

$$
\widetilde W(X)=s^{-d_*}W(sX).
$$

This is again a centred monic word of length $49$. Specifically, for the letters $c_j$ of $W$ the new letters are

$$
\widetilde c_j=s^{-d_*/2^{j-1}}c_j\qquad(1\le j\le49).
$$

To see the identity at every stage, write $W_j,\widetilde W_j$ for the two prefixes of length $j$ and $t_j=s^{d_*/2^j}$ for $0\le j\le49$. Then $t_{j-1}=t_j^2$ and $t_{j-1} f_{\widetilde c_j}(X)=f_{c_j}(t_jX)$. Consequently

$$
\widetilde W_j(X)=w W_j(t_jX),\qquad
\widetilde W_j(0)+wh=w(W_j(0)+h) \quad(h\in H_{1,\sigma}).
$$

The identity starts with $w t_0=1$ and ends with $t_{49}=s$. Since $w$ is a nonzero square, every shifted test is preserved. Also $\widetilde W(K)=w W(K)$, so this one prefix reaches the accepting state for $H_{w,\sigma}$, independently of the future length. Dropping any shifts preserves acceptance.

Finally, $K^\times=\mathbb F_9^\times C_{91}$ is a direct product, since the orders $8$ and $91$ are coprime and multiply to $728$. For any prescribed $h\ne0$ write $h=w(a+bi)$ with $a,b\in\mathbb F_3$ and $w\in C_{91}$. If $b=0$ either sign works. Otherwise choose $\sigma=b$. This gives $0,h\in H_{w,\sigma}$ as asserted.

For $k\ge49$ each prescribed prefix leaves $k-49$ letters and one input translation free. Formula (3) gives $q^{k-49}q$ distinct polynomials, and (5) gives a limiting probability at least $q^{-49}$. For $1\le k<49$ the first $k$ letters already pass all their tests. This completes the proposed proof of (1)–(2).

## 7. Relation to the primary literature

The arguments above are given in full so that the proposed finite-field construction can be checked independently. The following comparisons identify substantial precedents. Page references for the preprints refer to the versions linked here.

### 7.1. Ferraguti–Micheli–Schnyder (FMS)

Andrea Ferraguti, Giacomo Micheli and Reto Schnyder, [*Irreducible compositions of degree two polynomials over finite fields have regular structure*, arXiv:1701.06040v3, pp. 2–3](https://arxiv.org/pdf/1701.06040v3#page=3), give the freeness result in Proposition 2.3, the field-extension and norm steps in Lemmas 3.1–3.2, and the exact nonsquare test in Proposition 3.3. Their convention $(X-a_j)^2-b_j$ gives $b_j=-c_j$ for the centred letters here. Their first test uses $b_1$ and the later ones use the preceding composition at $-b_j$. Section 2 applies this to every translated outer letter, with the first sign simplified over $K$.

Their [Definition 3.6, Remark 3.7, Theorem 3.8 and Remark 3.9, pp. 4–5](https://arxiv.org/pdf/1701.06040v3#page=4) give the automaton, regularity and closure under taking prefixes. The proof reverses the arrows and uses the subset construction. When $-1$ is a square their two types of field-element states can be identified. Reversing the arrows $x\mapsto f_c(x)$ gives precisely the subset update $S\mapsto f_c^{-1}(S)$ in §3, and the reversed transition to the original start state tests $c\in S$. For joint acceptance the initial field-element set becomes $G_H$. This also follows by intersecting the languages for the shifted first letters. The error estimate uses the fact that every proper subset state has a rejecting letter under the full alphabet. Sections 4–6 address the separate question of reaching $K$ for the specified shifts.

The [published Theorem 3.11 and proof, *Quart. J. Math.* 69 (2018), 1094–1095](https://ricerca.sns.it/retrieve/handle/11384/101136/88637/hay015.pdf#page=6) explicitly require **monic irreducible outputs**. The [arXiv v3 statement, p. 5](https://arxiv.org/pdf/1701.06040v3#page=5) omits “monic” there. In odd characteristic the published theorem partitions such outputs of nonempty quadratic compositions into disjoint classes obtained by input translations $X\mapsto X+a$ of one regular language of centred words. Its proof uses $\{X^2-b:b\in\mathbb F_q\}$ and compares monic squares. Section 2.1 uses that comparison also for reducible outputs to count the denominator. The simultaneous shifts in (1) act on the output $F\mapsto F+h$.

[Published Example 3.12, p. 1095](https://ricerca.sns.it/retrieve/handle/11384/101136/88637/hay015.pdf#page=7) already gives a full-alphabet continuation for one output over $\mathbb F_3$. With $g=X^2-2$, every $g^{\circ2}\circ V$ is irreducible for any centred word $V$ over that field, including the identity. Neither the example nor regularity alone supplies a common prefix for six output shifts over $K$.

In [*On Sets of Irreducible Polynomials Closed by Composition*, WAIFI 2016, LNCS 10064, 77–83](https://doi.org/10.1007/978-3-319-55227-9_6), FMS show that for irreducible monic quadratic generators every nonempty word is irreducible exactly when no positive-length path from a critical value reaches a square. See [Theorem 2.4, Corollary 2.5 and Example 2.7, preprint pp. 3–4](https://arxiv.org/pdf/1604.05223v1#page=3). For $q\equiv1\pmod4$ their example preserves the consecutive nonsquares $\{a,a+1\}$ using $(X-a)^2+a$ and $(X-a-1)^2+a$. Their difference is nonconstant. Here even the reducible letter $X^2$ is allowed after the completed prefix.

### 7.2. Pollack and the binomial comparison

In *Prime Polynomials over Finite Fields*, Dartmouth doctoral thesis (2008), [Theorem 3.1.2, p. 62, and Theorem 3.1.3, p. 63](https://www.pollack-math.net/thesis/thesis-final.pdf#page=73), Paul Pollack proves infinitude for every nonzero constant gap when $q\ne2$ and also treats simultaneous preservation of irreducibility by substitutions $T\mapsto T^{\ell^k}-\beta$. The latter theorem gives a prime $\ell\mid q-1$ and a single $\beta$ for all $k\ge0$ under a field-size hypothesis. For six linear inputs the sufficient condition (3.2) in that thesis reads $q>2^{10}6^2=36864$. This numerical comparison concerns that displayed sufficient condition only.

Pollack’s [Corollary 3.2.3 and ensuing discussion of Hall’s method, p. 68](https://www.pollack-math.net/thesis/thesis-final.pdf#page=79) cover the dyadic binomials when $q\equiv1\pmod4$. The [proof of Lemma 6.3.2, pp. 157–158](https://www.pollack-math.net/thesis/thesis-final.pdf#page=169) counts consecutive nonsquares. Here for $k\ge1$ the two binomials $T^{2^k}-a$ and $T^{2^k}-a+1$ are both irreducible exactly when $a,a-1\in\mathcal N$. This follows also from (4) with first letter $-a$ and every later letter zero. The case $k=0$ gives linear polynomials for every $a$.

For completeness, let $\chi$ be the quadratic character with $\chi(0)=0$. In $\sum_{a\in K}\chi(a)\chi(a-1)$ the term $a=1$ vanishes and $a\mapsto a/(a-1)$ bijects $K\setminus\{1\}$ with itself. Thus the sum is $-1$. Expanding $\sum_a(1-\chi(a))(1-\chi(a-1))$ gives $q-1$, with zero contributions at $0,1$ since $\chi(-1)=1$. Division by four gives $182$ parameters. Even with input translations these supply only $182q$ distinct base polynomials per $k$, a proportion $182/q^k$ by (3). The distinction in (2) is the freedom of every letter after a common fixed prefix.

### 7.3. Heath-Brown–Micheli

D. R. Heath-Brown and Giacomo Micheli, [*Irreducible polynomials over finite fields produced by composition of quadratics*, arXiv:1701.05031v2, Lemma 1 and Theorem 1, pp. 2–3](https://arxiv.org/pdf/1701.05031v2#page=2), treat dynamically irreducible sets. For a prime $p\equiv1\pmod4$, a nonsquare $h\in\mathbb F_p^\times$ and $\xi^p-\xi=h$, their maps

$$
(X-b-\xi)^2+c+\xi,\qquad b,c\in\mathbb F_p,
$$

form a restricted alphabet of $p^2$ generators over $\mathbb F_{p^p}$. Every nonempty word in that alphabet is irreducible. The norm of each $\xi+a$ for $a\in\mathbb F_p$ is $h$. Theorem 1 requires $p\equiv1\pmod4$ for this construction, and Theorem 2 gives large alphabets for infinitely many fields. Neither statement specializes to the claimed prefix at $729$.

Their [§2 argument, Oxford manuscript p. 5](https://ora.ox.ac.uk/objects/uuid%3A133358fd-b8a9-4223-95c7-0870d77cc2bb/files/s02870v881#page=5) ([journal article](https://doi.org/10.4171/RMI/1072)) applies to extensions $M/E$ of finite fields of odd characteristic when both $E+\xi$ and $E-\xi$ consist of nonsquares in $M$. Conjugating a word $G$ in $(X-b)^2+c$ with $b,c\in E$ gives $G(X-\xi)+\xi$. The coset $E+\xi$ is invariant since $G(E)\subseteq E$. The opposite coset supplies the initial sign test. Lemma 1 then controls all later critical values.

For §4.2 take $M=K$, $E=\mathbb F_3$ and $\xi\in\mathcal U$. Equation (6) gives $E+\xi\subseteq\mathcal N$, and $-1$ is square in $K$, so $E-\xi\subseteq\mathcal N$ too. Substituting $X+\xi$ in the conjugated word gives $G(X)+\xi$. Using the same $G=B_u-u$ for each $\xi$ accounts for all six outputs $B_\xi$ at this restricted stage. The coset argument alone gives no control over arbitrary inner letters from $K$. The draft uses (7) on the larger $L=\mathbb F_{27}$, the map $R(K)\subseteq L$ and every test in (11) to allow a common unrestricted tail for all six outputs.

### 7.4. Hindes–Jacobs–Ye

Wade Hindes, Reiyah Jacobs and Peter Ye, [*Irreducible polynomials in quadratic semigroups*, arXiv:2208.03856v1, Theorem 1.1 and Remark 1, p. 1](https://arxiv.org/pdf/2208.03856v1#page=1), give a close precedent for the positive-probability argument. For a finite set of maps $\phi_j=X^2+c_j$ with distinct integer constants and at least two maps irreducible over $\mathbb Q$, they find $N\ge2$ and indices $i,j$ such that $\phi_i^{\circ N}\circ\phi_j\circ\phi_i\circ F$ is irreducible over $\mathbb Q$ for every $F$ in the generated semigroup. Their remark deduces positive probability of stability under a product measure giving every generator positive mass.

Their [Proposition 2.1, p. 2](https://arxiv.org/pdf/2208.03856v1#page=2) gives a sufficient criterion in characteristic different from two. Their [proof of Theorem 1.1, §3, p. 6](https://arxiv.org/pdf/2208.03856v1#page=6) checks the early critical values and uses exclusion of rational squares on integer inputs for the tail. This supplies a precedent for the logic of a fixed prefix and unrestricted continuation. The arithmetic hypotheses there concern integral generators over $\mathbb Q$. Here the joint condition concerns several output translates over a finite field, and (5) gives a rational limiting probability with an explicit error.

## 8. Status and provenance

**UNVERIFIED.** The preceding sources establish the indicated earlier results. The specific simultaneous image calculation, the reversed length-$43$ word, its assembly with the six outer letters, and the resulting density claim are proposed here for independent checking. The comparison leaves priority open. No numerical solution of (5), extremal assertion, or publication-readiness assessment is offered.

This v2 revises only the scope and prior-work comparison of the [49-letter draft](./simultaneous-fixed-gaps-729-quadratic-compositions-2026-12-16-unverified-draft.md). Its statements, proof steps and bounds are unchanged.

Original draft SHA-256

    73fec7cac0d09362a5382bc09eeff8641327186e74d249a4e2703adf3a3672ed

The source note is [*Fixed gaps over F₇₂₉ in compositions of monic quadratics*, 16 December 2026, §§4–6](./fixed-gap-729-quadratic-compositions-2026-12-16-unverified.md). The present draft replaces its probabilistic subfield step with the proposed deterministic pair elimination and uses scaling at the fixed prefix degree.

Input SHA-256

    4d9d2a2711af87544b7ca6ebbbb27d7fce14a9ecc0a4408f63e3edd4777ecb41
