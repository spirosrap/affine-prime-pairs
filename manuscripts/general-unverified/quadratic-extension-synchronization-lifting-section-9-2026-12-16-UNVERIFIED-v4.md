# UNVERIFIED — Quadratic-extension synchronization, conjugate pairs and irreducible quadratic compositions

**Research note for independent audit · Version 4 · 16 December 2026**

**Status — UNVERIFIED.** This is a self-contained record of proposed statements and proofs. Version 4 makes the word hypotheses in §11.1 explicit and expands the small-field checks and source comparisons in §§8 and 12.2. The statements of S, L and E and the entire text of §9 are unchanged from v3. Section 13 records the changes and the points still requiring scrutiny.

## 1. Claims, dependencies and conventions

Three assertions need separate scrutiny.

| Claim | Quantifiers and conclusion | Dependencies within this note |
|---|---|---|
| S, §2 | For every odd prime power $q$, every run of the stated selection rule gives a word over $\mathbb F_q$ mapping $\mathbb F_{q^2}$ into $\mathbb F_q$. | Elementary field and set calculations |
| L, §7 | Given $r$ suitable outer constants with a common inner word over $\mathbb F_q$, each such synchronization word gives $2r$ distinct outer constants with a common inner word over $\mathbb F_{q^2}$, valid for every further inner word. | §§2, 5, 6 and the stated hypotheses on the input family |
| E, §9 | For every odd prime power $q$ there exists a nonempty centered monic quadratic composition over $\mathbb F_q$ that is irreducible and takes only nonsquare values on the entire field. | §5 and the maximal-set, power-sum and digit arguments of §9. Neither S nor L is assumed. |

Section 9 is the principal claim to audit. If E fails, S and the conditional statement L still have their own proofs. The general existence and tower statements of §10 use E. The explicit examples in §8 can be checked without E. In particular, **the $q=3$ case of E is already explicit** in Ferraguti, Micheli and Schnyder, [arXiv:1701.06040v3, Example 3.12, p. 6](https://arxiv.org/pdf/1701.06040v3#page=6). The passage to every odd prime power is a separate assertion.

Throughout, $q=p^e$ with $p$ an odd prime and $e\ge1$. Put
$$
L=\mathbb F_q,\qquad K=\mathbb F_{q^2},\qquad
\sigma(x)=x^q,\qquad M=\{x\in K:x^q=-x\}.
$$
For any finite field $F$ of odd order put $f_c(X)=X^2+c$ for $c\in F$. Write $\mathcal C_F^+$ for the nonempty compositions of these letters and $\mathcal C_F=\mathcal C_F^+\cup\{X\}$ for the monoid including the empty word. We use the same letters on extensions by evaluation. The field of irreducibility is always specified. A polynomial and its induced function on a finite field are distinct objects. In particular, all factorizations and degrees below concern formal polynomials.

The written word $(a_1,\dots,a_n)$ denotes
$$
[a_1,\dots,a_n]=f_{a_1}\circ\cdots\circ f_{a_n}.
$$
It has length $n$ and degree $2^n$. Its prefix of length $k$ is $[a_1,\ldots,a_k]$, with $[\,]=X$. Evaluation starts with $a_n$. Throughout, “prepend” and “append” refer to the **written** word. For $P=[a_1,\dots,a_n]$ and a set of arguments $S$ the two operations satisfy
$$
\begin{aligned}
[c,a_1,\ldots,a_n]&=f_c\circ P, & (f_c\circ P)(S)&=f_c(P(S)),\\
[a_1,\ldots,a_n,c]&=P\circ f_c, & (P\circ f_c)(S)&=P(f_c(S)).
\end{aligned}
$$
To act on the current image, **prepend** $c$ on the left. To extend a fixed outer prefix by an inner letter, **append** $c$ on the right. A chronological list records the order in which an input meets the maps. Its reversal is the written word.

Let $\chi_F$ take the integer values $1,-1,0$ on nonzero squares, nonsquares and zero, respectively. Thus zero never passes a nonsquare test. In a field identity we use the images of these integers in $F$, where $\chi_F(z)=z^{(|F|-1)/2}$. The distinction between integer and field equalities matters in §9.

Say that $P$ **admits all continuations over $F$** if $P\circ H$ is irreducible in $F[X]$ for every $H\in\mathcal C_F$, including $X$. For several $P_j$ this means that for every length $\ell\ge0$ and every $(c_1,\ldots,c_\ell)\in F^\ell$, all $P_j\circ[c_1,\ldots,c_\ell]$ are irreducible. The same continuation may be used for every $j$. No irreducibility restriction is placed on its letters. The quantifier covers finite words and therefore every finite stage of an infinite sequence.

## 2. Claim S — synchronization into the subfield

**Proposed lemma S.** Start with $S_0=K$ and put $D=L\cup M$. Whenever $S_{j-1}\setminus D$ is nonempty, choose any $v_j$ in that set and put
$$
c_j=-\frac{v_j^2+v_j^{2q}}2,\qquad S_j=f_{c_j}(S_{j-1}).
$$
The procedure terminates after $s\le(q-1)^2/2$ selections. With one more letter the word
$$
W=f_0\circ f_{c_s}\circ\cdots\circ f_{c_1}\in\mathcal C_L^+
\quad\text{satisfies}\quad W(K)\subseteq L.
\tag{2.1}
$$
The bound counts the final $f_0$ separately. More explicitly, put $P_0=X$ and $P_j=f_{c_j}\circ P_{j-1}=[c_j,\ldots,c_1]$. The chronological list is $(c_1,\ldots,c_s,0)$ and the written completion is $W=f_0\circ P_s=[0,c_s,\ldots,c_1]$. Section 3 improves the bound on $s$.

**Proof.** The fixed field of $\sigma$ is $L$ and $\sigma^2$ is the identity on $K$. The trace $x\mapsto x+x^q$ is an $L$-linear map $K\to L$ taking $1$ to $2\ne0$. Its kernel $M$ has dimension one over $L$. Also $L\cap M=\{0\}$ since any common element satisfies $x=-x$. Therefore
$$
|D|=2q-1,\qquad |K\setminus D|=(q-1)^2.
$$
Both $D$ and its complement are $\sigma$-invariant. All $\sigma$-orbits in the complement have size two because a fixed point would be in $L$.

For **every** $c\in L$ and $x\in K$,
$$
\begin{aligned}
f_c(x)\in L
&\iff x^{2q}+c=x^2+c\\
&\iff (x^q-x)(x^q+x)=0\\
&\iff x\in D.
\end{aligned}
\tag{2.2}
$$
Thus $f_c^{-1}(L)=D$, in particular $f_c(D)\subseteq L\subseteq D$. Subsequent allowed letters preserve $L$.

For a selected $v=v_j$ write $c=c_j$. Since $v^{q^2}=v$, one has $c^q=c$, so $c\in L$. Directly,
$$
f_c(v)=\frac{v^2-v^{2q}}2=w,\qquad
w^q=-w,\qquad f_c(v^q)=w^q.
$$
If $w=0$, (2.2) gives $v\in D$, a contradiction. Hence the target orbit becomes the pair $\{w,-w\}$ in $M\setminus\{0\}$. Its members are still distinct at this stage. The next allowed letter merges them in $L$.

Every $S_j$ is $\sigma$-invariant by induction from $S_0=K$ and $f_c(x^q)=f_c(x)^q$. For any such set define the integer
$$
N(S)=\tfrac12|S\setminus D|.
$$
This counts pairs of distinct current image values, with no multiplicities attached. Each orbit in $D$ gives no outside orbit. The chosen outside orbit also gives none. Every other outside orbit gives at most one, by equivariance. Different orbits may have the same image. Consequently
$$
N(S_j)\le N(S_{j-1})-1
$$
at every selection. Strict descent from $N(K)=(q-1)^2/2$ proves termination. Induction gives $S_j=(f_{c_j}\circ\cdots\circ f_{c_1})(K)$. At termination $S_s\subseteq D$, and (2.2) proves (2.1). Any final $f_c$ with $c\in L$ would take $D$ into $L$. We retain $f_0$ as proposed. $\square$

The selection can be made from full image sets before any particular input is supplied. Once the choices have been made, a single word works for **all** starting points. There is no assertion that every word over $L$ works.

## 3. Length improvements and rank one

**Every run.** Put $m=(q-1)/2$. The initial outside points split into four-element sets $\{v,-v,v^q,-v^q\}$. They have size four since $v\ne0$ and $v^q\ne\pm v$. Negation and conjugation commute, so these are disjoint or identical. Evenness and equivariance give at most one outside pair per four-element set after the first selection. The selected set gives none. Thus
$$
N(S_1)\le m^2-1,\qquad s\le m^2,\qquad |W|_{\rm letters}\le m^2+1.
\tag{3.1}
$$
The first selection always exists for odd $q\ge3$. This argument only uses four-element sets at the start. Later images need not be invariant under negation.

**A choice giving $O(q\log q)$ letters.** For each current outside pair, the equation $\operatorname{Tr}_{K/L}(v^2+c)=0$ determines exactly one $c\in L$, the same for both members. The largest class of pairs requiring the same constant has at least $\lceil N(S)/q\rceil$ members. Choosing that class gives
$$
N(S_j)\le(1-1/q)N(S_{j-1})\le N(K)\exp(-j/q)
$$
where the last bound uses iteration of the first inequality. Within $\lfloor q\log N(K)\rfloor+1$ selections the bound is strictly less than one, so the integer count is zero. **Prepend $0$ to the written word** to apply $f_0$ last to the current image. This gives $W=f_0\circ P_s$ of length at most $\lfloor q\log N(K)\rfloor+2$ for this choice rule. The other order $P_s\circ f_0$ acts first on the original input by squaring. Section 4.3 shows that it can fail.

**Ordinary synchronization.** A reset word has image of cardinality one. Equation (2.1) only promises cardinality at most $q$. To continue the construction, take distinct $a,b$ in the current image in $L$. For $c=-(a^2+b^2)/2$ one has $f_c(a)=-f_c(b)$, so $f_0\circ f_c$ merges them. Starting with $R=W$, replace $R$ by $[0,c]\circ R$ at each step. Each such two-letter block decreases the cardinality by at least one and keeps the image in $L$. After at most $q-1$ blocks the whole of $K$ has one image. Hence the transformation semigroup is synchronizing and a reset word of length at most $m^2+1+2(q-1)$ suffices. The polynomial representing the reset word still has positive degree. See [C] and [Cam] in §12 for the general pair-merging principle.

## 4. Small synchronization checks and order

### 4.1. The full run for $q=3$

Use $K=\mathbb F_3(i)$ with $i^2=-1$ and $i^3=-i$. Here $M=iL$, $D=\{0,1,-1,i,-i\}$, and the four outside points are $\pm1\pm i$ with independent signs. With $v=1+i$ the squares of $v$ and $v^3=1-i$ are $-i$ and $i$. The prescribed constant is zero for either conjugate pair. In detail,
$$
(1+i)^2=(-1-i)^2=-i,\qquad (1-i)^2=(-1+i)^2=i.
$$
The squares of $0,\pm1,\pm i$ are $0,1,-1$. Hence $S_1=D$, $N(S_1)=0$ and $S_2=f_0(D)=L$. We obtain $W=X^4$. A single letter has image $1+(9-1)/2=5$ because squaring identifies precisely opposite nonzero points and translation preserves cardinality. Length two is optimal here.

### 4.2. A run whose reversal fails for $q=5$

Write $K=\mathbb F_5(u)$ with $u^2=2$, so $u^5=-u$. Use $(a,b)$ in the table to denote the pair $\{a+bu,a-bu\}$, with $b$ represented by $1$ or $2$ up to sign. The update is
$$
(a,b)\longmapsto (a^2+2b^2+c,\,2ab)
$$
with the second component taken up to sign. A zero component means the image lies in $D$. Initially the outside pairs have $a\in\{1,2,3,4\}$ and $b\in\{1,2\}$. Applying the displayed formula gives the following complete list of surviving outside pairs.

| Selected pair | Chronological letter | Outside pairs after the letter |
|---|---|---|
| $(1,1)$ | $2$ | $(1,1),(3,1),(4,2)$ |
| $(1,1)$ | $2$ | $(1,1),(3,1)$ |
| $(1,1)$ | $2$ | $(3,1)$ |
| $(3,1)$ | $4$ | none |

Prepending $0$ gives $W=[0,4,2,2,2]$. Reversing that entire written word gives $[2,2,2,4,0]$, which acts on $2+u$ in the following order, with coefficients reduced modulo five.
$$
2+u\xrightarrow{0}1-u\xrightarrow{4}2-2u
\xrightarrow{2}4+2u\xrightarrow{2}1+u\xrightarrow{2}2u\notin L.
$$
The all-zero run for $q=3$ would conceal this order error.

### 4.3. A greedy run that fails if only the final zero is misplaced

Keep $q=5$, $u^2=2$ and the notation of §4.2. The following check addresses the separate reader's counterexample. It keeps the four selected letters in their correct relative order. The constant that targets $(a,b)$ is $-(a^2+2b^2)$ modulo five. Initially the pairs $(\pm1,1),(\pm2,1),(\pm1,2),(\pm2,2)$ require $2,4,1,3$, respectively. Here each sign in the first component denotes a different pair. Thus each nonempty class initially contains two pairs.

| Step | Selected pair | Applied constant | Surviving outside pairs | Constants they require, in the same order |
|---|---|---|---|---|
| 1 | $(1,1)$ | $2$ | $(1,1),(3,1),(4,2)$ | $2,4,1$ |
| 2 | $(3,1)$ | $4$ | $(2,2),(3,1)$ | $3,4$ |
| 3 | $(2,2)$ | $3$ | $(4,1)$ | $2$ |
| 4 | $(4,1)$ | $2$ | none | none |

The first update is that of §4.2. For the second, adding $4$ after squaring sends $(1,1)$ to $(2,2)$, $(3,1)$ to $(0,1)$ and $(4,2)$ to $(3,1)$. For the third, $(2,2)$ goes to $(0,2)$ and $(3,1)$ to $(4,1)$. For the fourth, $(4,1)$ goes to $(0,2)$. All pairs with first component zero are in $M$ and (2.2) prevents any return to the outside. After the first update all remaining nonempty classes have size one at each step. Every choice in the table therefore attains the greedy maximum, allowing ties.

The current word after chronological choices $2,4,3,2$ is $P_4=[2,3,4,2]$. The table proves $P_4(K)\subseteq D$. Thus $[0,2,3,4,2](K)\subseteq L$ by (2.2). Here are both orders on the same argument, with arrows labelled by the applied constant.
$$
\begin{aligned}
f_0\circ P_4:\quad &1+u\xrightarrow{2}2u\xrightarrow{4}2
          \xrightarrow{3}2\xrightarrow{2}1\xrightarrow{0}1,\\
P_4\circ f_0:\quad &1+u\xrightarrow{0}3+2u\xrightarrow{2}4+2u
          \xrightarrow{4}3+u\xrightarrow{3}4+u\xrightarrow{2}3u.
\end{aligned}
$$
Since $3u\notin L$, the right-appended word $[2,3,4,2,0]$ fails. In fact $P_4(f_0(K))\subseteq P_4(K)\subseteq D$ was guaranteed, and the final $3u$ lies in $M\setminus L$. Only the left completion applies the squaring to the set already known to lie in $D$.

**Excluded characteristic.** In characteristic two, squaring is a bijection on the finite field and so is every translate. A composition cannot take the larger field into the smaller one.

## 5. The arithmetic test and all right continuations

Let $F$ have odd order $Q$. If $P=AB$ in $F[X]$ with $\deg A,\deg B>0$, then for every nonconstant $J\in F[X]$,
$$
P\circ J=(A\circ J)(B\circ J),\qquad
\deg(A\circ J)=(\deg A)(\deg J)>0,\quad
\deg(B\circ J)=(\deg B)(\deg J)>0.
$$
Thus a reducible prefix stays reducible under every nonconstant right substitution. In particular, irreducibility of a written composition forces irreducibility of every nonempty prefix.

**Capelli step.** If $P\in F[X]$ is irreducible of degree $d$, $\alpha$ is a root in an algebraic closure of $F$, and $g\in F[X]$ has positive degree $n$, then
$$
P\circ g\ \text{is irreducible over }F
\iff g-\alpha\ \text{is irreducible over }F(\alpha).
$$
Indeed, choose $\beta$ with $g(\beta)=\alpha$. Then $F(\alpha)\subseteq F(\beta)$ and
$$
[F(\beta):F]=d[F(\beta):F(\alpha)].
$$
The left side is $dn$ precisely when the minimal polynomial of $\beta$ over $F$ has the degree of $P\circ g$. The last factor on the right is $n$ precisely when its minimal polynomial over $F(\alpha)$ has the degree of $g-\alpha$. In each case the minimal polynomial divides the indicated polynomial, so equality of degrees is equivalent to irreducibility. This proves both directions. See [FMS2], Lemma 3.1, and [BDFKW, Lemma 2.2, p. 3](https://arxiv.org/pdf/2309.15304v3#page=3) for the monic case with the root explicitly taken in a splitting field.

**One-letter test.** Assume $P$ is monic, irreducible and of positive even degree $d$. For every $c\in F$,
$$
P\circ f_c\ \text{is irreducible over }F
\iff \chi_F(P(c))=-1.
\tag{5.1}
$$
For $E=F(\alpha)$ of order $Q^d$, the Capelli step asks whether $X^2-(\alpha-c)$ is irreducible over $E$. This holds exactly when $\alpha-c$ is a nonsquare. The Frobenius conjugates of $\alpha$ are the $d$ roots of $P$, so
$$
N_{E/F}(\alpha-c)=(-1)^dP(c)=P(c).
$$
For nonzero $z\in E$, the norm is $z^{(Q^d-1)/(Q-1)}$, and raising it to $(Q-1)/2$ gives $z^{(Q^d-1)/2}$. The two characters therefore agree,
$$
\chi_F(N_{E/F}(z))=\chi_E(z),
\tag{5.2}
$$
including at zero. This proves (5.1), the centered specialization of [FMS2], Lemma 3.2.

In particular $[a_1,\ldots,a_n]$, $n\ge1$, is irreducible precisely when the following elements are nonsquares in $F$,
$$
-a_1,\qquad [a_1,\ldots,a_{k-1}](a_k)\quad(2\le k\le n).
\tag{5.3}
$$
The first test is the quadratic root test. The others follow by (5.1) successively, since every preceding nonempty prefix is monic of even degree. This is [FMS2], Proposition 3.3, with its $b_i=-a_i$ and all centers zero. The initial minus sign matters when $-1$ is a nonsquare.

**All continuations.** For a monic polynomial $P$ of positive even degree, the following are equivalent.

1. $P$ admits all continuations over $F$.
2. $P$ is irreducible and $P\circ f_c$ is irreducible for each $c\in F$.
3. $P$ is irreducible and $\chi_F(P(x))=-1$ for every $x\in F$.

Indeed, 1 implies 2 by the empty and one-letter cases. The equivalence of 2 and 3 is (5.1). If 3 holds then $P\circ f_c$ is irreducible and $(P\circ f_c)(F)\subseteq P(F)$, so 3 holds again. Induction proves 1.

**Failure of the endpoint condition.** Suppose $P$ is monic, irreducible of positive even degree and $\chi_F(P(x_0))\ne-1$ for some $x_0\in F$. Then (5.1) gives a specific reducible extension $P\circ f_{x_0}$. For every nonconstant $J$, $P\circ f_{x_0}\circ J$ is reducible by the factorization argument above. Now consider $P\circ T$ with $T\in\mathcal C_F^+$ whose first written letter differs from $f_{x_0}$. Its endpoint test concerns $P(T(F))$, which may avoid the offending values. If $P\circ T$ is irreducible and passes that test, the longer prefix admits all continuations. The original $P$ still fails the universal assertion. Section 8 checks both possibilities for the same two prefixes.

For completeness, 3 also permits every finite sequence of degree-two inner substitutions over $F$, even with varying centers and leading coefficients. Write a letter as $g=a(X-u)^2+v$ with $a\ne0$. The root test over $E$ uses $(\alpha-v)/a$, of norm $P(v)/a^d$, a nonsquare. To repeat the argument normalize $P\circ g$ to be monic by dividing by $a^d$, a nonzero square. This normalization preserves all nonsquare tests and irreducibility, including after further substitutions. Linear changes of variable over $F$ preserve irreducibility and permute the arguments, with the same square normalization in even degree. Thus the one-substitution condition agrees here with 2-superirreducibility as in [BDFKW], Lemma 3.3. Iteration follows from preservation of condition 3.

## 6. What the synchronization word does and does not supply

For $a\in L^\times$ one has $a^{(q^2-1)/2}=(a^{q-1})^{(q+1)/2}=1$. In particular, $-1$ is a square in $K$, and every $X^2+c$ with $c\in L$ is reducible over $K$, including $c=0$. Also (2.1) is a polynomial square because of the outer $f_0$. It cannot itself serve as an irreducible prefix.

Let $G\in K[X]$ be monic, irreducible of positive even degree. Write $W=[b_1,\ldots,b_n]$ with $b_i\in L$ and $W_k=[b_1,\ldots,b_k]$. For $W$ in (2.1), $n=s+1$ and the written list is $(0,c_s,\ldots,c_1)$. Applying (5.1) to each successive inner letter, then applying the all-continuations criterion, gives the exact test
$$
\begin{aligned}
G\circ W\text{ admits all continuations over }K
\iff{}&
\chi_K(G(W_k(b_{k+1})))=-1 \quad(0\le k<n)\\
&\text{and }\chi_K(G(y))=-1\quad(y\in W(K)).
\end{aligned}
\tag{6.1}
$$
Under $W(K)\subseteq L$ every argument passed to $G$ on the right belongs to $L$, since $W_k(L)\subseteq L$. Consequently it suffices that $G$ takes nonsquare values throughout $L$. For a particular word, (6.1) only requires the indicated arguments. For any finite family of such $G$ the test is applied to every member with the same $W$.

**Order check.** The image construction of §2 has finished before these tests start. For $W=[0,2,3,4,2]$ from §4.3, build $G\circ W$ from $G$ by successive **right** extensions in the written order $0,2,3,4,2$. The five arguments $W_k(b_{k+1})$ of $G$ are
$$
0,\quad [0](2)=4,\quad [0,2](3)=1,\quad
[0,2,3](4)=4,\quad [0,2,3,4](2)=1.
$$
The test order starts with $0$ because $f_0$ is adjacent to $G$. Evaluating the completed $W$ at an input starts instead with the rightmost $2$.

**Passing the endpoint test despite an earlier factorization.** Use $K=\mathbb F_3(i)$ as in §4 and put $G=X^2-1+i$, $V=f_{-1}\circ f_1\circ X^4$. The norm of $-1+i$ is $2$, so (5.2) and the fact that $-1$ is square in $K$ make $G$ irreducible. From §4, $\{x^4:x\in K\}=L$. Then $f_1(L)=\{1,-1\}$ and $V(K)=\{0\}$. Thus $G(V(K))=\{-1+i\}$ consists of a nonsquare. Yet $G(-1)=i$ has norm $1$ and is square in $K$. By (5.1), $G\circ f_{-1}$ already factors, so $G\circ V$ is reducible. The singleton image suffices for the second line of (6.1) while the first line fails at $k=0$.

## 7. Claim L — conditional conjugate-pair lifting

**Proposed theorem L.** Let $r\ge1$ and let $a_1,\ldots,a_r$ be distinct elements of $L$. Fix a **common nonempty** $U\in\mathcal C_L^+$. Suppose, for each $1\le j\le r$, that
$$
P_j=f_{a_j}\circ U=U^2+a_j
\quad\text{is irreducible in } L[X],
\qquad
\chi_L(P_j(t))=-1\quad\text{for all }t\in L.
\tag{7.1}
$$
Here $U^2$ is the ordinary square. Take **any** $W\in\mathcal C_L$ satisfying $W(K)\subseteq L$, for instance any outcome of S. For each $j$ choose either square root $r_j$ of $-a_j$ in $K$. Then for every $H\in\mathcal C_K$ the $2r$ polynomials
$$
(U\circ W\circ H)(X)+\varepsilon r_j,
\qquad 1\le j\le r,\quad \varepsilon\in\{1,-1\},
\tag{7.2}
$$
are distinct and irreducible over $K$. The choices of $U,W,r_j$ precede the universal quantifier on $H$. The extension to arbitrary quadratic inner letters follows from §5.

**Proof.**

1. Irreducibility of $P_j$ forces that of $f_{a_j}$ over $L$. Hence $-a_j$ is a nonzero nonsquare in $L$ and its square roots generate the degree-two extension $K$. They are $r_j$ and $-r_j$, with $r_j^q=-r_j$ because Frobenius exchanges them. Thus $r_j\in M\setminus\{0\}$.

2. Over $K$ the polynomial $P_j$ factors as $(U-r_j)(U+r_j)$. Apply the Capelli step over $L$ to the irreducible outer $f_{a_j}$ and inner $U$. The hypothesis on $P_j$ proves irreducibility of $U-r_j$ over $L(r_j)=K$. Coefficient conjugation gives irreducibility of $U+r_j$, or use the other root. Both $G_{j,\varepsilon}=U+\varepsilon r_j$ are monic of even degree since $U$ is nonempty.

3. For every $t\in L$ one has $U(t)\in L$ and
   $$
   N_{K/L}(G_{j,\varepsilon}(t))
   =(U(t)+r_j)(U(t)-r_j)=U(t)^2+a_j=P_j(t).
   $$
   Equations (5.2) and (7.1) give $\chi_K(G_{j,\varepsilon}(t))=-1$. These equalities use $t\in L$. A general $t\in K$ need not be fixed under conjugation.

4. In written order $W=[b_1,\ldots,b_n]$, start with $G_{j,\varepsilon}$, then append $b_1$ on the right, then $b_2$, and so on. At stage $k$ the required argument of $G_{j,\varepsilon}$ is $W_k(b_{k+1})\in L$. Step 3 proves every intermediate test of (6.1). In particular, $G_{j,\varepsilon}\circ W$ is irreducible over $K$.

5. For every $x\in K$, $W(x)\in L$. Step 3 proves the remaining endpoint test of (6.1). Thus $G_{j,\varepsilon}\circ W$ admits all continuations over $K$, giving (7.2).

6. Equality of any two signed shifts gives equality of their squares, hence of the original $a_j$. With the index fixed the two signs are distinct since $2r_j\ne0$. Finally, writing $U=f_d\circ T$ with $T\in\mathcal C_L$ gives
   $$
   G_{j,\varepsilon}\circ W=f_{d+\varepsilon r_j}\circ(T\circ W).
   $$
   The $2r$ outer constants are therefore distinct and the inner word is common and nonempty, since an identity word cannot map $K$ into the proper subfield $L$. $\square$

The completed prefixes for opposite signs are conjugate under coefficient Frobenius. After an arbitrary $K$-continuation, Frobenius also conjugates $H$. Simultaneous irreducibility in (7.2) does not require the two final polynomials to be coefficient conjugates for that same $H$.

**Exact converse for the quantifier over all subfield-valued words.** Fix $U\in\mathcal C_L^+$ and $r_0\in M\setminus\{0\}$, and set $a=-r_0^2\in L$. Then (7.1) for $P=U^2+a$ is equivalent to
$$
\forall\,W\in\mathcal C_L\text{ with }W(K)\subseteq L,\quad
\forall\,H\in\mathcal C_K,\qquad
(U+r_0)\circ W\circ H\ \text{irreducible over }K.
$$
The forward implication was proved above for both signs. For the converse, choose one $W_0$ by S. Irreducibility with $H=X$ forces $G=U+r_0$ to be irreducible over $K$. Since $r_0\notin L$, $f_a$ is irreducible over $L$ with root $-r_0$ and $L(-r_0)=K$. The Capelli step makes $P$ irreducible over $L$. For each $c\in L$, $f_c\circ W_0$ is also a word taking $K$ into $L$. Using it in the hypothesis forces $G\circ f_c$ irreducible. Hence (5.1) and step 3 give $\chi_L(P(c))=\chi_K(G(c))=-1$ for every $c\in L$. This proves the converse. This reasoning varies $W$ over **all** the indicated words, a larger class than the outputs of the algorithm ending in an outer $f_0$. For a single fixed $W$, the criterion is (6.1).

## 8. Arithmetic checks at small orders

**$q=3$ — the base-field precedent.** Ferraguti, Micheli and Schnyder [FMS2, Example 3.12, p. 6](https://arxiv.org/pdf/1701.06040v3#page=6) use $S=\{X^2,X^2-1,X^2-2\}$ over $\mathbb F_3$ and $h=X^2-2=X^2+1$. Their description of the irreducible words explicitly includes
$$
h^{\circ 2}\circ k=(h\circ h)\circ k
\qquad\text{for every }k\in\mathcal C_{\mathbb F_3},
$$
including $k=X$. Here the superscript denotes iteration. This is exactly the unrestricted centered right-continuation statement of E for this field. In the notation of §7 take $U=h=f_1$ and $P=f_1\circ U=(X^2+1)^2+1$. As a direct check, the tests (5.3) are $-1=2$ and $f_1(1)=2$, both nonsquares in $L$. For each of $0,1,-1$, the value of $P$ is $2$.

**$q=3$ — an irreducible prefix that cannot be extended to admit all continuations.** Work over $F=\mathbb F_3$ with the centered alphabet of §1. The other branch of [FMS2, Example 3.12, p. 6](https://arxiv.org/pdf/1701.06040v3#page=6) consists of $h\circ g\circ f^{\circ n}$ for $n\ge0$, with $h=f_1$, $g=f_2$ and $f=f_0$ in our notation. By their classification and freeness, these are exactly the irreducible words beginning with $[1,2]$. Here is a direct check and the consequence for right extensions.

Put $R=[1,2]=f_1\circ f_2=(X^2+2)^2+1=X^4+X^2+2$. The input meets $f_2$ first. In written prefix order the tests are $-1=2$ and $f_1(2)=2$, so $R$ is irreducible. We have $R(0)=2$ and $R(1)=R(2)=1$. For a polynomial $Q$ write $A(Q)=\{x\in F:\chi_F(Q(x))=-1\}$. Thus $A(R)=\{0\}$, and (5.1) permits only $0$ as the next written letter if irreducibility is to persist.

For $n\ge0$ let $R_n=R\circ f_0^{\circ n}$ with $R_0=R$. If $R_n$ is irreducible and $A(R_n)=\{0\}$, then (5.1) proves irreducibility of $R_{n+1}$ and
$$
A(R_{n+1})=f_0^{-1}(A(R_n))=\{x\in F:x^2=0\}=\{0\}.
$$
This proves both assertions by induction. A suffix consisting entirely of zeros, including the empty suffix, leaves a prefix that fails on appending $1$. For any other suffix the first nonzero written letter gives a reducible prefix, which stays reducible by §5. Hence
$$
\forall\,T\in\mathcal C_F\quad\exists\,H\in\mathcal C_F,\qquad
R\circ T\circ H\ \text{is reducible over }F.
$$
This rules out extending **every** irreducible centered prefix to admit all centered continuations. The successful $[1,1]$ above shows why the existential assertion E is compatible with this obstruction.

The endpoint condition alone can still be achieved. For $T=[2,1]$ we have $f_1(F)=\{1,2\}$, $f_2(\{1,2\})=\{0\}$ and $(R\circ T)(F)=\{2\}$. The prefix $R\circ f_2$ has already factored.

**$q=3$ — the lift to $\mathbb F_9$.** Use the successful prefix $[1,1]=h\circ h$ from [FMS2, Example 3.12] as the input over $\mathbb F_3$. To obtain a pair over the larger field take $r_1=i$ and $W=X^4$ from §4.1. Claim L gives the pair
$$
X^8+1+i,\qquad X^8+1-i.
$$
Directly these are $[1\pm i,0,0]$. The initial test is $-(1\pm i)$ and both later tests are $1\pm i$. Their norms are $2$. Also $x^8$ is $0$ or $1$ on $K$, so the two possible values for either sign are $1\pm i$ and $2\pm i$, all of norm $2$. Consequently $H(X)^8+1\pm i$ are simultaneously irreducible for every $H\in\mathcal C_{\mathbb F_9}$. This verifies the input and the lift separately.

**$q=5$.** Take $P=[2,0]=X^4+2$. The tests are $-2=3$ and $2$, and $P(L)=\{2,3\}$, exactly the nonsquares. Thus $U=f_0$ and $r_1^2=3$ work. In §4.2 one can take $r_1=2u$, since $(2u)^2=3$. For that word or any other $W$ in S the lifted polynomials are $W(X)^2\pm r_1$ before continuation.

**The arithmetic effect of the misplaced zero.** Let $G_\pm=f_0\pm r_1$ and take $W'=[2,3,4,2,0]$ from §4.3. Steps 2–3 of §7 give irreducibility of $G_\pm$ over $K$ and nonsquare values on $L$. The intermediate tests of (6.1) therefore still pass since every letter of $W'$ is over $L$. Thus $G_\pm\circ W'$ are irreducible. However, at $x=1+u$ we have $W'(x)=3u$, and
$$
G_\pm(W'(x))=3\pm r_1,\qquad
N_{K/L}(3\pm r_1)=9-3=1\quad\text{in }\mathbb F_5.
$$
Both values are squares in $K$ by (5.2). Set $P_\pm=G_\pm\circ W'$ and $B=f_{1+u}$. Each $P_\pm$ is irreducible but fails the endpoint test. Compare the following two extensions of **these same prefixes**.

1. **Take $B$ immediately.** Both $P_\pm\circ B$ are reducible by (5.1). Hence $P_\pm\circ B\circ J$ are reducible for every nonconstant $J\in K[X]$, even if $J(K)\subseteq L$.
2. **Append the synchronizing word $T=[0,2,3,4,2]$ directly to $P_\pm$.** We keep $W'$ intact. On $L$ the successive images under $W'=[2,3,4,2,0]$ in evaluation order are
   $$
   L\xrightarrow{0}\{0,1,4\}\xrightarrow{2}\{2,3\}
   \xrightarrow{4}\{3\}\xrightarrow{3}\{2\}\xrightarrow{2}\{1\}.
   $$
   Thus for every $t\in L$,
   $$
   P_\pm(t)=1\pm r_1,\qquad N_{K/L}(P_\pm(t))=1-r_1^2=1-3=3.
   $$
   For unrestricted $y\in L$, $y^4-3$ takes the two values $2,3$, with $2$ only at $y=0$. Here $y=W'(t)=1$, so the norm image on $L$ is exactly $\{3\}$. This gives $\chi_K(P_\pm(t))=-1$ for all $t\in L$. In (6.1) with outer polynomial $P_\pm$ and inner word $T$, the five intermediate arguments are $0,4,1,4,1$ by §6. All lie in $L$. The endpoint arguments lie in $T(K)\subseteq L$ by §4.3, so $W'(T(K))=\{1\}$ as well. Consequently $P_\pm\circ T=G_\pm\circ W'\circ T$ are irreducible and admit every further $H\in\mathcal C_K$.

In particular $P_\pm\circ B\circ T$ are reducible and $P_\pm\circ T\circ B$ are irreducible. In the second expression the input meets $B$ before $T$. The two suffixes have different written first letters. No factorization has been undone. These two prefixes admit a suitable right extension, whereas $[1,2]$ over $\mathbb F_3$ admits none with the universal property.

**$q=7$.** Take $P=[1,2,6]$. Its tests are $6$, $f_1(2)=5$ and $f_1(f_2(6))=3$, all nonsquares. Indeed $f_6(L)=\{6,0,1,3\}$, $f_2(f_6(L))=\{2,3,4\}$ and $P(L)=\{3,5\}$. This is a longer working prefix in a case where the single-quadratic test of §11.1 fails.

**$q=7$ — a second example from a translated iterate.** Let $C=X^2-2=f_5$ over $\mathbb F_7$ and let $\tau_b(X)=X+b$. Heath-Brown and Micheli [HBM, §1, first paragraph of p. 2](https://arxiv.org/pdf/1701.05031v2#page=2) give a sufficient condition for every positive iterate of
$$
D_b=\tau_b\circ C\circ\tau_{-b}=(X-b)^2+b-2
$$
to be irreducible. For $b=4$ the required nonsquares $2-b,2+b$ are $5,6$. Cancelling the adjacent inverse translations gives $D_4^{\circ n}(X+4)=C^{\circ n}(X)+4$. Translation of the input preserves irreducibility, so the cited observation implies irreducibility of each such polynomial for $n\ge1$. The stable polynomial here is $D_4$. In fact $C$ itself has root $3$.

Take the **third iterate** of $C$ (degree eight). Its ordinary cube would have degree six. Adding $4$ changes the outer constant from $5$ to $2$, giving
$$
Q=C^{\circ3}+4=f_2\circ f_5\circ f_5=[2,5,5].
$$
Independently, the tests in (5.3) are $-2=5$, $f_2(5)=6$ and $f_2(f_5(5))=f_2(2)=6$. All lie in the nonsquare set $\{3,5,6\}$. The endpoint calculation is
$$
\mathbb F_7\xrightarrow{C}\{0,2,5,6\}\xrightarrow{C}\{2,5,6\}
\xrightarrow{C}\{2,6\}\xrightarrow{+4}\{3,6\}.
$$
Thus §5 gives irreducibility of $Q\circ H$ for every $H\in\mathcal C_{\mathbb F_7}$. This last deduction uses the whole image. For example, the first translated iterate $C+4$ is irreducible but takes the square value $2$ at zero. Section 12.2 distinguishes the cited stability statement from the calculation here.

**$q=13$ — checking each preimage and each prefix.** Let $F=\mathbb F_{13}$, let $\mathrm{Sq}=\{0,1,3,4,9,10,12\}$ be the squares including zero, and let $N=F\setminus\mathrm{Sq}=\{2,5,6,7,8,11\}$. Write $(a_1,a_2,a_3,a_4)=(2,0,3,5)$ and $Q_j=[a_1,\ldots,a_j]$, with $Q_0=X$. Put $A_j=Q_j^{-1}(N)$ as a preimage of sets. In written order,
$$
A_0=N,\qquad A_j=f_{a_j}^{-1}(A_{j-1})
=\{x\in F:x^2\in (A_{j-1}-a_j)\cap\mathrm{Sq}\}.
$$
The squares of $0,\pm1,\pm2,\pm3,\pm4,\pm5,\pm6$ are respectively $0,1,4,9,3,12,10$. These give every entry of the table.

| $j$ | $a_j$ | $(A_{j-1}-a_j)\cap\mathrm{Sq}$ | $A_j$ |
|---|---|---|---|
| 1 | $2$ | $\{0,3,4,9\}$ | $\{0,2,3,4,9,10,11\}$ |
| 2 | $0$ | $\{0,3,4,9,10\}$ | $\{0,2,3,4,6,7,9,10,11\}$ |
| 3 | $3$ | $\{0,1,3,4,10,12\}$ | $F\setminus\{3,10\}$ |
| 4 | $5$ | $\mathrm{Sq}$ | $F$ |

In the last step $x^2+5$ cannot be $3$ or $10$ because $11$ and $5$ are nonsquares. The first test uses the minus sign. The full list from (5.3) is
$$
-2=11,\qquad Q_1(0)=2,\qquad Q_2(3)=3^4+2=5,\qquad
Q_3(5)=(5^2+3)^4+2=5
\quad\text{in }F.
$$
Thus all four prefixes are irreducible. As a separate check, evaluation runs in the opposite order,
$$
\begin{aligned}
F&\xrightarrow{5}\{1,2,4,5,6,8,9\}\xrightarrow{3}\{0,2,4,6,7\}\\
 &\xrightarrow{0}\{0,3,4,10\}\xrightarrow{2}\{2,5,11\}.
\end{aligned}
$$
This agrees with $A_4=F$. By §5, $[2,0,3,5]$ admits every centered right continuation over $F$. This is a direct finite calculation independent of the general argument in §9.

## 9. Claim E — proposed existence over every odd prime power (UNVERIFIED)

**Proposed proposition E.** For every odd prime power $q=p^e$ there is a nonempty composition $P$ of the letters $X^2+c$ over $F=\mathbb F_q$ such that
$$
P\ \text{is irreducible in } F[X],\qquad
\chi_F(P(t))=-1\quad\text{for every }t\in F.
\tag{9.0}
$$
Equivalently, for each such $F$ some $n\ge1$ and some $(a_1,\ldots,a_n)\in F^n$ give a prefix $[a_1,\ldots,a_n]$ that admits all continuations over $F$. There is no prescribed starting letter. The proof allows rescaling the entire current word and makes no claim about its minimal length. The universal quantifier over fields is the part that needs a general proof beyond [FMS2, Example 3.12](https://arxiv.org/pdf/1701.06040v3#page=6).

### 9.1. A maximum exists and exceeds half the field

Set $m=(q-1)/2$. For each **irreducible** $P\in\mathcal C_F^+$ define
$$
A(P)=\{x\in F:\chi_F(P(x))=-1\}.
$$
The candidates include a quadratic $f_b$ with $-b$ nonsquare, since $F^\times$ has nonsquares. Then $b\ne0$ and $x^2+b$ never vanishes. The number of pairs $(x,y)\in F^2$ with $y^2=x^2+b$ is both
$$
q+\sum_{x\in F}\chi_F(x^2+b)
\quad\text{and}\quad q-1.
$$
For the second count, $(y-x)(y+x)=b$ and the change of coordinates $(x,y)\mapsto(y-x,y+x)$ is invertible in odd characteristic. There are $q-1$ choices for the first nonzero factor and the second is forced. The integer character sum is $-1$, so $|A(f_b)|=(q+1)/2=m+1$.

Let $s$ denote the maximum of $|A(P)|$ over these irreducible words of all positive lengths. This maximum is attained because the possible cardinalities form a nonempty subset of $\{0,\ldots,q\}$. Let $\mathscr A$ be the collection of **all** sets $A(P)$ attaining $s$. Each is invariant under $x\mapsto-x$ because $P(-X)=P(X)$ for a nonempty centered word. We know $s\ge m+1$. Assume for contradiction that $s<q$.

### 9.2. Closure of the maximizing sets under two choices of character

Fix any $A\in\mathscr A$ and a word $P=[a_1,\ldots,a_n]$ witnessing it. For any $\lambda\in F^\times$ put
$$
P_\lambda(X)=\lambda^{2^n}P(X/\lambda).
$$
Explicitly $P_\lambda=[a'_1,\ldots,a'_n]$ with
$$
a'_i=\lambda^{2^{n-i+1}}a_i\qquad(1\le i\le n).
$$
To check the formula, the innermost step is $\lambda^2 f_{a_n}(X/\lambda)=X^2+\lambda^2a_n$. Each outer squaring doubles the exponent of the scaling factor and multiplies that level's constant by the resulting power. Equivalently apply the same calculation by induction to $P=f_{a_1}\circ[a_2,\ldots,a_n]$.

Multiplication by a nonzero scalar and the invertible input scaling preserve irreducibility. The scalar $\lambda^{2^n}$ is square since $n\ge1$. Therefore $A(P_\lambda)=\lambda A$. For any $c\in A$, equation (5.1) makes $P_\lambda\circ f_{\lambda c}=[a'_1,\ldots,a'_n,\lambda c]$ irreducible. This is a right extension, so its set of nonsquare arguments is the **preimage** $f_{\lambda c}^{-1}(\lambda A)$, explicitly
$$
B_{\lambda,c}
=\{x\in F:x^2+\lambda c\in\lambda A\}
=\{x\in F:x^2\in\lambda(A-c)\}.
\tag{9.1}
$$
The fibers $x^2=\lambda(a-c)$ for different $a\in A$ are disjoint. The fiber for $a=c$ consists of $0$. Counting all fibers gives the following equality **in the integers**,
$$
|B_{\lambda,c}|=s+\chi_F(\lambda)\Delta_A(c),
\qquad \Delta_A(c)=\sum_{a\in A}\chi_F(a-c).
$$
If $\Delta_A(c)$ were positive or negative, choosing $\chi_F(\lambda)$ with that same sign would give size greater than $s$. Both signs occur. Hence
$$
\Delta_A(c)=0,\qquad B_{\lambda,c}\in\mathscr A
\quad(A\in\mathscr A,\ c\in A,\ \lambda\in F^\times).
\tag{9.2}
$$
In particular $s$ is odd, since the $s-1$ nonzero terms in $\Delta_A(c)$ have equally many of each sign. The ability to change the whole prefix in (9.1) is essential to the argument for both signs.

### 9.3. The field-valued zeroth moment and the prime case

All power sums and polynomial identities in the rest of the proof are in $F$. Put
$$
M_k(A)=\sum_{a\in A}a^k\quad(k\ge0),
\qquad a^0=1\ \text{also at }a=0.
$$
Thus $M_0(A)=s\cdot1_F$. The subscripted notation $M_k$ is unrelated to the trace-zero subspace $M$ of §2.

By (9.2) and Euler's criterion the polynomial
$$
R_{A,0}(X)=\sum_{a\in A}(a-X)^m
$$
vanishes on $A$. Its degree is at most $m<s$, so it is identically zero. Its coefficient of $X^m$ is $(-1)^m M_0(A)$, hence
$$
M_0(A)=0,\qquad p\mid s.
\tag{9.3}
$$
If $q=p$, this contradicts $0<s<p$ and completes the prime case under the contradiction assumption. For $e>1$ it is invalid to conclude $s=q$ from $p\mid s$ alone.

### 9.4. Find a first nonzero moment across all maximizing sets

Let $d=q-s$, so $1\le d\le m$. For $0\le k<d$ the sum of $x^k$ over all $x\in F$ is zero. For $k=0$ this is $q\cdot1_F=0$. For $k>0$ it follows by summing over the cyclic group $F^\times$, since $k<q-1$.

Write $F\setminus A=\{z_1,\ldots,z_d\}$. If $M_k(A)=0$ for all $0\le k<d$, then $\sum_{i=1}^d z_i^k=0$ for all these $k$. Thus the matrix $(z_i^k)_{0\le k<d,\,1\le i\le d}$ kills the column of $d$ ones. Its determinant is a product of nonzero differences of the distinct $z_i$, so this is impossible. This also excludes $d=1$ in view of (9.3).

Choose
$$
j=\min\{k\ge0:\text{there exists }A\in\mathscr A
                    \text{ with }M_k(A)\ne0\}.
$$
Then $1\le j\le d-1\le m-1$. Symmetry under negation makes every odd moment vanish, so $j$ is even, in particular $j\ge2$. If the range contains no such integer, the contradiction is already obtained. Otherwise
$$
M_k(A)=0\quad\text{for every }A\in\mathscr A,\quad 0\le k<j,
\tag{9.4}
$$
and at least one maximizing set has $M_j\ne0$. It would be insufficient here to minimize for just one fixed $A$.

### 9.5. Force coefficient identities for every maximizing set

For $A\in\mathscr A$, $c\in A$, $\lambda\in F^\times$ and an integer $t\ge0$, the fibers of (9.1) give
$$
\begin{aligned}
M_{2t}(B_{\lambda,c})
&=\sum_{a\in A}(\lambda(a-c))^t
           \bigl(1+\chi_F(\lambda(a-c))\bigr)\\
&=\lambda^t\left(\sum_{a\in A}(a-c)^t+
            \chi_F(\lambda)\sum_{a\in A}(a-c)^{m+t}\right).
\end{aligned}
\tag{9.5}
$$
Indeed, every root of $x^2=\lambda(a-c)$ contributes $(\lambda(a-c))^t$ to the $2t$-th moment. When $a=c$ and $t=0$ the unique root contributes $1$. This explains the zeroth-power convention and the absence of any correction at zero.

Take $\lambda=1$ and an integer $0\le t<j/2$. By (9.2) and (9.4) the left side is zero. The first sum on the right vanishes by binomial expansion and (9.4), as $t<j$. Hence
$$
R_{A,t}(X)=\sum_{a\in A}(a-X)^{m+t}
=\sum_{k=0}^{m+t}\binom{m+t}{k}(-X)^{m+t-k}M_k(A)
$$
vanishes at each $c\in A$. Since the coefficients indexed by $k<j$ vanish, the degree, if the polynomial is nonzero, is at most $m+t-j<m<s$. It follows that $R_{A,t}=0$ as a formal polynomial. Each $k$ contributes to its own power of $X$. Therefore
$$
\boxed{\binom{m+t}{k}M_k(A)=0}
\quad
\begin{gathered}
A\in\mathscr A,\quad 0\le t<j/2,\\
0\le k\le m+t,\qquad t,k\in\mathbb Z.
\end{gathered}
\tag{9.6}
$$
In particular the restriction $2t<j$ applies to the moment used to derive the identity. It places no additional restriction $k<j$ on the coefficient being read.

### 9.6. The base-$p$ digit choice

We recall and prove the digit rule used below. Write $n=\sum_i n_i p^i$ and $k=\sum_i k_i p^i$ with digits in $\{0,\ldots,p-1\}$, including leading zeros. In characteristic $p$,
$$
(1+Z)^n=\prod_i(1+Z^{p^i})^{n_i}.
$$
In a term of the product the exponent is $\sum_i \ell_i p^i$ with $0\le\ell_i\le n_i<p$. There are no carries. Uniqueness of the digit expansion gives Lucas's congruence
$$
\binom nk\equiv\prod_i\binom{n_i}{k_i}\pmod p.
\tag{9.7}
$$
A factor is zero for $k_i>n_i$ and otherwise is nonzero modulo $p$ by the factorial formula. Thus the coefficient is nonzero in $F$ exactly when every $k_i\le n_i$.

**Source for (9.7).** See Lucas [Lu], original French §XXI, [printed p. 230, formula (137) and the preceding reductions](https://archive.org/download/jstor-2369311/2369311.pdf#page=35). In modern notation the one-step reduction for $A=pA'+a$, $B=pB'+b$, $0\le a,b<p$, is
$$
\binom AB\equiv\binom ab\binom{A'}{B'}\pmod p.
$$
Iterating uses the residues of successive quotients, starting with the units digits. This gives (9.7) with $A=n,B=k$. The nonvanishing test is its immediate corollary. The proof above is self-contained. Section 12.3 compares the indexing in the French original and the English edition separately. Equation (9.7) uses zero-based digits throughout.

Now fix $A_*\in\mathscr A$ with $M_j(A_*)\ne0$. Let $h=(p-1)/2$. The $e$ digits of $m=(p^e-1)/2$ are all $h$, because $m=h(1+p+\cdots+p^{e-1})$. If all digits of $j$ are at most $h$, use $t=0$ and $k=j$ in (9.6). Equation (9.7) gives a nonzero coefficient, a contradiction.

Otherwise index digits from $0$ at the units place. Let $b$ be the highest position whose digit of $j$ exceeds $h$, and put
$$
D=p^{b+1},\qquad j=uD+v,\qquad 0\le v<D,\qquad
t=v-\frac{D-1}{2}.
$$
Here $D$ is a positive integer local to this digit argument. The leading digit of the $b+1$ digit block of $v$ exceeds $h$, so $v>(D-1)/2$ and $t$ is a positive integer. Because
$$
m=\frac{q/D-1}{2}D+\frac{D-1}{2},
\qquad m+t=\frac{q/D-1}{2}D+v,
$$
the low block of $m+t$ equals that of $j$, with no carry into the high block. All higher digits of $j$ are at most $h$ by choice of $b$. The higher digits of $m+t$ up to position $e-1$ are all $h$. Thus $\binom{m+t}{j}\ne0$ in $F$.

The integer inequalities are
$$
2t=2v-D+1\le v\le j.
$$
Equality in the first inequality requires $v=D-1$. Equality in the second requires $u=0$. If either inequality is strict, then $2t<j$ and (9.6) with $A_*,k=j$ contradicts $M_j(A_*)\ne0$. The remaining case is exactly $j=D-1$. Here the proposed $t$ equals $j/2$, so (9.6) cannot be used with this $t$.

### 9.7. Exceptional case $j=D-1$ in full

Assume $j=D-1$ with $D=p^{b+1}$. We have $D\ge3$, and $j\le m-1$ implies $D<q$. Therefore $q/D=p^{e-b-1}\ge p$.

Choose any $c\in A_*$. In (9.5) take the moment parameter equal to $j$. This is permitted in (9.5), which holds for all nonnegative moment parameters. Binomial expansion and (9.4) give
$$
\sum_{a\in A_*}(a-c)^j=M_j(A_*).
$$
Put $Z_c=\sum_{a\in A_*}(a-c)^{m+j}$. Then
$$
M_{2j}(B_{\lambda,c})
=\lambda^j\bigl(M_j(A_*)+\chi_F(\lambda)Z_c\bigr).
\tag{9.8}
$$
If both possible expressions inside the parentheses were zero, their sum would give $2M_j(A_*)=0$, impossible in odd characteristic. Select a nonzero $\lambda$ giving a nonzero expression. By (9.2) this yields
$$
B=B_{\lambda,c}\in\mathscr A,\qquad M_{2j}(B)\ne0.
$$
The set $B$ may differ from $A_*$. Equations (9.4) and (9.6) still hold for $B$ with the original global index $j$.

Now use a **different** integer $t'=(D-3)/2$. It is nonnegative, and $2t'=D-3=j-2<j$. Compute
$$
m+t'=\frac{q/D-1}{2}D+(D-2),
\qquad 2j=2D-2=D+(D-2).
$$
Both integers have the same low $b+1$ digits, those of $D-2$. The high block of $2j$ is $1$. The high block of $m+t'$ is $(q/D-1)/2$, which has at least one digit and all its digits equal $h\ge1$. Thus $2j\le m+t'$ and every digit of $2j$ is at most the corresponding digit of $m+t'$. Equation (9.7) proves
$$
\binom{m+t'}{2j}\ne0\quad\text{in }F.
$$
Apply (9.6) to **$B$** with $t=t'$ and $k=2j$. It forces $M_{2j}(B)=0$, contradicting (9.8). This completes the exceptional case.

The assumption $s<q$ has led to a contradiction in every case of the proposed proof. Thus $s=q$. A maximizing word is irreducible by its definition and takes nonsquare values everywhere. This is (9.0). $\square$

### 9.8. Small checks on the proof, including the boundary of Lucas's rule

- For $q=3$, $m=1$ and $s\ge2$. An assumed $s<3$ conflicts with (9.3). The length-two witness is in §8. For $q=5,7$ the same prime argument applies.
- For $q=9$, $5\le s<9$ and $3\mid s$ would force $s=6$, contradicting the oddness in (9.2). In particular this field does not require a nontrivial Lucas case.
- For $q=27$, $m=13=(111)_3$. In a hypothetical exceptional case $j=2$, $D=3$ and $t'=0$. The test uses $2j=4=(011)_3$ against $m+t'=13=(111)_3$, valid even at $t'=0$. In the case $j=8$, $D=9$ and the unusable first choice is $t=4$. Now $t'=3$ gives $m+t'=16=2j=(121)_3$, with coefficient exactly $1$. These are checks of the arithmetic in the contradiction, not assertions that such maximizing sets exist.
- If $q/D=p$, the high block in §9.7 consists of the single digit $h$. When also $p=3$ it is exactly $1$. The comparison requires weak digit inequalities, so equality of the two binomial indices is harmless.

## 10. Consequences of the proposed proofs

### 10.1. Existence of a simultaneous conjugate pair

**Proposed corollary of E, S and L.** For every odd prime power $q$, with $L,K,M$ as in §1, the following quantifiers apply.
$$
\boxed{\begin{gathered}
\exists\,V\in\mathcal C_L^+,\quad \exists\,r\in M\setminus\{0\},\quad
\forall\,H\in\mathcal C_K,\\
V\circ H+r\ \text{and}\ V\circ H-r
\ \text{are both irreducible in }K[X].
\end{gathered}}
\tag{10.1}
$$
Here $r\notin L$ and $r^q=-r$. The shifts are outside the composition, so $(V+r)\circ H=V\circ H+r$.

**Proof.** By E choose $P$ over $L$ satisfying (9.0). Every irreducible one-letter word has exactly $(q+1)/2<q$ nonsquare arguments by §9.1. Thus the length is at least two. Write $P=f_a\circ U$ with $U\in\mathcal C_L^+$. This supplies (7.1) for a singleton family. Take either root $r$ of $-a$ and any $W$ as in S. Apply L with $V=U\circ W$. This proves (10.1), with the same $V$ and signs at every length. $\square$

The two polynomials differ by $2r\in M\setminus\{0\}$. In particular that difference cannot be $1$ or any other nonzero element of $L$. The bare existential statement does not prescribe the difference.

**What scaling gives.** If the chosen $P$ has length $\ell$, §9.2 shows that $P_\lambda$ also satisfies (9.0) for every $\lambda\in L^\times$. Its outer constant is $\lambda^{2^\ell}a$, so the differences furnished by those rescalings and both orderings are
$$
\{\pm 2r\,\lambda^{2^{\ell-1}}:\lambda\in L^\times\}.
$$
If $q\equiv3\pmod4$, then $q-1$ is twice an odd integer. Since $\ell\ge2$, cyclicity gives the squares of $L^\times$ as the image of the power map, and $-1$ is nonsquare in $L$. Both signs together give every nonzero element of the one-dimensional space $M$. When $q\equiv1\pmod4$ both signs remain in the same square class of multipliers, so this rescaling of one seed only covers a proper subset of $M\setminus\{0\}$. This last restriction concerns the displayed rescalings only.

### 10.2. Iterating the family statement

For each $n\ge0$ let $F_n=\mathbb F_{q^{2^n}}$ in a fixed algebraic closure. Subject to the proposed proofs, for each $n$ there exist a common nonempty $U_n\in\mathcal C_{F_n}^+$ and a set $C_n\subseteq F_n$ of $2^n$ distinct constants such that
$$
\forall\,H\in\mathcal C_{F_n},\quad
\forall\,a\in C_n,\qquad
f_a\circ U_n\circ H\ \text{is irreducible over }F_n.
$$
For $n=0$ take the splitting of the word from E used in §10.1, and apply §5. Given this assertion at level $n$, §5 gives both hypotheses (7.1) for each $a$. Write $U_n=f_d\circ T$. Take a word $W_n$ from S for $F_{n+1}/F_n$. Step 6 of L gives $U_{n+1}=T\circ W_n$ and constants $d\pm\sqrt{-a}$ for $a\in C_n$. They are distinct and $U_{n+1}$ is nonempty even if $T=X$. This proves the induction. A starting family of size $r$ satisfying (7.1) gives $2^n r$ by the same induction without using E.

The field changes at each doubling. The assertion gives no family of unbounded size in one fixed field. It does not imply that any individual irreducible polynomial stays irreducible under the field extension. In fact step 2 of L uses its splitting.

### 10.3. What a fixed successful prefix counts

Over a field of order $Q$, a fixed length-$d$ prefix admitting all continuations gives $Q^{n-d}$ irreducible words of each length $n\ge d$, hence a proportion at least $Q^{-d}$ among all $Q^n$ written words. A family of $r$ distinct length-$d$ prefixes with this property gives proportion at least $rQ^{-d}$. If the family is required to use the same suffix, there are $Q^{n-d}$ simultaneous ordered families indexed by that suffix.

These counts also hold for the corresponding distinct formal compositions. Length is determined by degree. If $A^2+a=B^2+b$ with $A,B$ monic inner words, possibly the identity, then $(A-B)(A+B)=b-a$. The polynomial $A+B$ has positive degree since the characteristic is odd and $A,B$ have the same degree. A nonzero constant on the right is impossible. Thus $a=b$ and $A=B$. Induction proves uniqueness of the written word, also a case of [FMS2], Proposition 2.3. The counts concern this composition family only. They give no positive density claim among all monic polynomials of degree $2^n$.

## 11. Exact boundaries and counterexamples

### 11.1. One quadratic required to pass on the entire subfield

The strong shortcut
$$
\exists\,b\in K\quad\forall\,t\in L,\qquad \chi_K(t^2+b)=-1
\tag{11.1}
$$
holds **exactly for $q=3,5$** among odd prime powers. For any $b$ satisfying the displayed character condition, the test at $t=0$ and the fact that $-1$ is square in $K$ imply irreducibility of $f_b$ over $K$. For every $W\in\mathcal C_L$ with $W(K)\subseteq L$, (6.1) then gives irreducibility of $f_b\circ W\circ H$ over $K$ for every $H\in\mathcal C_K$. Indeed, the letters of $W$ lie in $L$, so all intermediate arguments in (6.1) belong to $L$. The image condition puts all endpoint arguments in $L$ as well.

**Proof of necessity.** Condition (11.1) excludes $b\in L$ by §6. Write $T=b+b^q$, $N=b^{q+1}$, and put $J(Y)=(Y+b)(Y+b^q)=Y^2+TY+N$. It has no root in $L$ and $N\ne0$. Completing the square gives $(Y+T/2)^2+(N-T^2/4)$ with nonzero constant term after translation. The count in §9.1 gives $\sum_{y\in L}\chi_L(J(y))=-1$. Thus exactly $m+1$ arguments give character $-1$, where $m=(q-1)/2$. By (5.2) and (11.1) those arguments include every square in $L$, including zero. There are $m+1$ such squares, so the two sets are equal.

It follows that on all of $L$ the field-valued functions $J(Y)^m$ and $Y^{2m}-Y^m-1$ agree. At zero both give $-1$, and at a nonzero argument the latter is $-Y^m$. Their degrees are at most $2m=q-1<q$, whence they are identical polynomials. For $q\ge7$ one has $m\ge3$ and both coefficients of degrees $2m-1,2m-2$ on the right are zero. On the left they give
$$
mT=0,\qquad mN+\binom m2 T^2=0.
$$
Here $m$ is invertible in $L$ because $2m=-1$ in the field. Thus $T=N=0$, which is impossible. For $m=2$ the degree $2m-2$ coincides with $m$, so this argument would fail.

**Sufficiency.** For $q=3$, $b=1\pm i$ gives norms $(t^2+1)^2+1=2$ for all $t\in L$. For $q=5$, take $b^2=3$, so $b^q=-b$ and $N_{K/L}(t^2+b)=t^4-3$ is $2$ or $3$. These are nonsquares in the respective subfields. $\square$

This obstruction concerns requiring one quadratic to pass on **all** of $L$. It does not rule out a quadratic passing the smaller set of tests for a particular $W$, or a higher-degree $G$ as in §7.

### 11.2. The exact shift test for a fixed word

For a nonempty $V=[c_1,\ldots,c_n]\in\mathcal C_K^+$ put $V_j=[c_1,\ldots,c_j]$ and
$$
\mathcal E(V)=V(K)\cup\{V_j(0):1\le j<n\},
\qquad \mathcal E(X)=K.
$$
For any set of desired shifts $B\subseteq K$,
$$
\begin{aligned}
&\forall\,H\in\mathcal C_K,\ \forall\,b\in B,\quad
V\circ H+b\ \text{irreducible in }K[X]\\
&\hspace{15mm}\iff\quad
B\subseteq\bigcap_{u\in\mathcal E(V)}
\{b\in K:\chi_K(b+u)=-1\}.
\end{aligned}
\tag{11.2}
$$
Indeed, adding $b$ changes only the first letter to $c_1+b$. In (5.3) the first minus sign has no effect on the character over $K$. The tests are precisely $b+V_j(0)$ for $1\le j\le n$, since $V_{j-1}(c_j)=V_j(0)$. The full-word argument $V_n(0)$ is already in $V(K)$. The remaining requirement of §5 is exactly the set of tests on $V(K)$. This proves both implications, including the case $n=1$. The definition at $X$ is used for the recurrence below.

For any $R\in\mathcal C_K$,
$$
\mathcal E(f_a\circ R)=\{a\}\cup f_a(\mathcal E(R)).
\tag{11.3}
$$
For $R=X$ this holds because $a=f_a(0)$. Otherwise the prefix of length one contributes $a$ and all other prefixes and image values come from $R$. By induction every such set has at least two elements. The initial field has at least two, so any preceding set has a nonzero $z$ and the new set contains the distinct elements $a$ and $a+z^2$.

### 11.3. A uniform upper bound and a sharp case

Take distinct $u,v\in\mathcal E(V)$, write $Q=q^2$ and $\chi=\chi_K$. The number of shifts passing these two tests is
$$
\frac14\sum_{b\in K\setminus\{-u,-v\}}(1-\chi(b+u))(1-\chi(b+v))
=\frac{Q-3+2\chi(u-v)}4.
\tag{11.4}
$$
To see this, the complete sum before division by four is $Q-1$. The two linear character sums vanish because the nonzero squares and nonsquares are equinumerous. The product character sum is $-1$ by completing the square in $(b+u)(b+v)$ and using the factor count of §9.1 with the nonzero constant $-(u-v)^2/4$. The omitted terms together contribute $2(1-\chi(u-v))$ since $\chi(-1)=1$. This proves (11.4), also the two-constant count of [MSSS], Theorem 2.4, with constants $-u,-v$.

In particular (11.2) gives $|B|\le(q^2-1)/4$. When $q-1=2^k$, this is attainable. Take $W$ from S. Its coefficients and its image on $K$ lie in $L$, hence $\mathcal E(W)\subseteq L$. Put $V=f_0^{\circ k}\circ W$. Repeated use of (11.3) gives
$$
\mathcal E(V)=\{0\}\cup\{z^{2^k}:z\in\mathcal E(W)\}=\{0,1\},
$$
since $\mathcal E(W)$ contains a nonzero element. Now (11.2) requires exactly the two tests counted by (11.4), and their difference is a square. In particular the maximum over $\mathbb F_9$ is two, attained in §8. No equality claim for other $q$ follows from this construction.

### 11.4. An additional small-field check on prescribed differences

Over $K=\mathbb F_9=\mathbb F_3(i)$ the possible nonzero ordered differences for two shifts of a common $V\in\mathcal C_K^+$ admitting all continuations are **exactly $i$ and $-i$**. This check allows arbitrary coefficients from $K$ in $V$. In particular a gap of $1$ is impossible under these hypotheses.

To prove this, let $b$ and $b+\delta$ be two successful shifts with $\delta\ne0$. By (11.2) the translate $b+\mathcal E(V)$ is contained in
$$
\{x\in K:\chi_K(x)=\chi_K(x+\delta)=-1\}.
$$
The translate has at least two elements. Applying (11.4) with $u=0,v=\delta$ gives cardinality one on the right if $\delta$ is nonsquare, and two if it is square. Thus $\delta$ is in $\{1,-1,i,-i\}$, the four nonzero squares by §4.1. The two choices $\pm i$ occur by ordering the pair of §8.

If $\delta=\pm1$, interchange the two shifts if necessary to get $\delta=1$. The nonsquares are precisely $\pm1\pm i$, so the displayed set is $\{1+i,1-i\}$. It follows that $\mathcal E(V)$ has exactly two elements differing by $\pm i$. Write $V=f_a\circ R$. By (11.3) these elements are $a$ and $a+z^2$ for a nonzero $z\in\mathcal E(R)$. Thus $z^2=\pm i$ and $\mathcal E(R)\subseteq\{0,z,-z\}$. Since $z^4=-1$, $z$ is a nonsquare. Every nonzero difference inside this three-element set is $\pm z$ in characteristic three and hence nonsquare. This is impossible. If $R=X$ then $\mathcal E(R)=K$ contains $0,1$. Otherwise (11.3) gives two elements of $\mathcal E(R)$ differing by a nonzero square. This exhausts the cases. $\square$

### 11.5. Limits on continuation

All continuations act on the **right**. An outer squaring gives $f_0\circ P=P^2$, always reducible for nonconstant $P$. Allowing arbitrary degrees on the right would also be false. For $\deg P=d\ge2$ take $H=X+P(X)$. Then $P(H)\equiv P(X)\equiv0\pmod{P(X)}$ and $\deg P(H)=d^2>d$, so $P(H)$ is reducible. This is the degree-$d$ case of [BDFKW, Lemma 2.1, p. 2](https://arxiv.org/pdf/2309.15304v3#page=2). The positive extension in §5 concerns finite sequences of linear and quadratic substitutions.

## 12. Primary sources and the scope of the comparison

The locators below use the linked versions, including the indicated arXiv versions where applicable. A statement that a result needs an extra argument concerns the cited passage. It makes no assertion about the absence of that argument elsewhere in the literature.

### 12.1. Synchronizing transformations

**[C]** Ján Černý, [*Poznámka k homogénnym experimentom s konečnými automatmi*](https://dml.cz/bitstream/handle/10338.dmlcz/126647/MathSlov_14-1964-3_2.pdf#page=5), *Matematicko-fyzikálny časopis* **14** (1964), no. 3, 208–216, Veta 2 and proof, printed p. 211. The equivalence between a reset word and the ability to merge each pair, with successive reductions of the current image, applies directly to §3 once pair mergeability has been established. The trace choice in §2, the invariant subfield and the bounds in §§2–3 require the particular calculations for these letters.

**[Cam]** Peter J. Cameron, [*Dixon’s Theorem and random synchronization*](https://arxiv.org/pdf/1108.3958v1#page=4), arXiv:1108.3958v1, §3, Theorem 3.1 and Corollary 3.2(b), p. 4. The graph connects pairs that no element of a transformation monoid merges. Its clique and chromatic numbers equal the minimum rank. Having no edges is equivalent to synchronization. Adjoining the identity here does not change which distinct pairs merge. S followed by the mergers in §3 certifies the edgeless case. The graph result alone does not supply S or an irreducible prefix.

**Order across conventions.** In [C] the input blocks are listed chronologically. In [Cam] transformations act on the right, so $v(fg)=(vf)g$. The corresponding map in this note is $g\circ f$. Both arguments apply the next merger to the current image, hence put that merger on the left in §3.

### 12.2. Irreducibility, dynamics and automata

**[FMS1]** Andrea Ferraguti, Giacomo Micheli and Reto Schnyder, [*On sets of irreducible polynomials closed by composition*](https://arxiv.org/pdf/1604.05223v1#page=3), arXiv:1604.05223v1, Theorem 2.4, Corollary 2.5 and Example 2.7, pp. 3–4. For monic quadratics the test for **every** nonempty word to be irreducible requires nonsquares in $-D_S$ and no positive-length path from the critical-value set $D_S$ to a square. The first condition is automatic for individually irreducible generators. Example 2.7 uses two generators with different centers for $q\equiv1\pmod4$. The full centered alphabet here includes the reducible $X^2$. Claim E asks for one fixed outer prefix after which all words of that alphabet are allowed. These quantifiers differ.

**[FMS2]** Andrea Ferraguti, Giacomo Micheli and Reto Schnyder, [*Irreducible compositions of degree two polynomials over finite fields have regular structure*](https://arxiv.org/pdf/1701.06040v3#page=3), arXiv:1701.06040v3. Journal version in [*The Quarterly Journal of Mathematics* **69** (2018), no. 3, 1089–1099](https://doi.org/10.1093/qmath/hay015).

- Proposition 2.3, Lemmas 3.1–3.2 and Proposition 3.3, p. 3, give freeness in the present alphabet, the Capelli criterion, the even-degree extension test and the prefix tests. The root of the outer polynomial in the Capelli argument is taken in an algebraic closure. The proof in §5 includes this point. The equivalence for all continuations follows directly by induction using image inclusion.
- [Definition 3.6, Remark 3.7 and Theorem 3.8, p. 4](https://arxiv.org/pdf/1701.06040v3#page=4), followed by the [proof on p. 5 and Remark 3.9](https://arxiv.org/pdf/1701.06040v3#page=5), distinguish a test of the last condition from the requirement that every prefix pass. The construction is detailed below.
- [Example 3.12, p. 6](https://arxiv.org/pdf/1701.06040v3#page=6) explicitly includes $h^{\circ2}\circ k$ with $h=X^2-2=X^2+1$ over $\mathbb F_3$ and $k$ arbitrary in their centered monoid, including the identity. Thus E over $\mathbb F_3$ is stated there in its right-continuation form. The lifted pair over $\mathbb F_9$ in §8 uses additional steps. For general $q$, §9 has to justify the two choices of scaling, closure at the maximum and the moment argument separately.
- The same example lists the identity, $h$, the words $h\circ g\circ f^{\circ n}$ for $n\ge0$, and the $h^{\circ2}\circ k$ family as the complete list. Here $g=X^2-1$ and $f=X^2$. Consequently every irreducible extension of $[1,2]=h\circ g$ uses only further $f$ letters. The impossibility of extending this prefix to admit every continuation is a direct deduction from their list, also proved by induction in §8.

**The four automata in the proof of [FMS2, Theorem 3.8](https://arxiv.org/pdf/1701.06040v3#page=5).** Use their notation $f=(X-a_f)^2-b_f$. Call the start state of $\mathcal N$ $s_0$ here, and distinguish their auxiliary language $\mathcal L$ from their irreducible language $\mathcal I$. The letters of a word $f_1\cdots f_k$ are always written in the order $f_1\circ\cdots\circ f_k$.

1. **$\mathcal N$ reads right to left.** Its start state is accepting. Reading $f$ there gives their state $[-b_f]$. A state $[a]$ accepts when $-a$ is nonsquare, and a state $\{a\}$ accepts when $a$ is nonsquare. Reading $f$ from either type gives $\{f(a)\}$. These brackets denote states locally. Thus $\mathcal L$ tests $b_{f_1}$ for a one-letter word and $(f_1\circ\cdots\circ f_{k-1})(-b_{f_k})$ for $k\ge2$. These are the last required tests in Proposition 3.3. The empty word is accepted.
2. **$\mathcal U$ reverses the arrows.** The accepting states of $\mathcal N$ become initial states of this nondeterministic automaton, and $s_0$ becomes its sole final state. Reversing a path also reverses the order of its labels, so $\mathcal U$ reads left to right and still accepts $\mathcal L$.
3. **$\mathcal V$ uses the subset construction.** Each state records the possible states of $\mathcal U$ after the letters read so far. A subset accepts precisely when it contains $s_0$. This deterministic automaton still accepts $\mathcal L$. Its final state on a word can be accepting even if the run previously visited a nonaccepting state.
4. **$\mathcal M$ removes every nonaccepting state of $\mathcal V$ and its incident transitions.** The initial subset survives since the empty word belongs to $\mathcal L$. A transition into a deleted state is now undefined and rejects immediately. Every remaining state accepts. By determinism a run survives exactly when the state of $\mathcal V$ after **each** written prefix was accepting. This implements the condition that every prefix belong to $\mathcal L$, which by Proposition 3.3 is exactly membership in $\mathcal I$.

**Check on the distinction.** Over $\mathbb F_3$ the word $[2,0]$ passes the last test $f_2(0)=2$ and hence belongs to $\mathcal L$. Its prefix $[2]$ fails because $-2=1$ is square. The partial automaton $\mathcal M$ rejects at the first letter, consistently with $[2,0]=X^4-1=(X^2-1)(X^2+1)$. This check is an illustration of the construction. The removal step concerns irreducibility of the prefixes already read. It does not discard an irreducible prefix merely because some future continuation would fail, as in §8.

For the centered alphabet $b_{f_c}=-c$, so the signs agree with (5.3). In §9.1 the identity $A(P\circ f_c)=f_c^{-1}(A(P))$ follows by evaluation when both words are eligible. Regularity alone cannot imply reachability of a state from which every word is accepted. For instance the prefix-closed regular language of words using only one specified letter of a two-letter alphabet has no such prefix.

**[HBM]** D. R. Heath-Brown and Giacomo Micheli, [*Irreducible polynomials over finite fields produced by composition of quadratics*](https://arxiv.org/pdf/1701.05031v2#page=2), arXiv:1701.05031v2, Lemma 1 and Theorems 1–2, pp. 2–3, [invariant-set argument in §2, pp. 4–5](https://arxiv.org/pdf/1701.05031v2#page=4). Lemma 1 starts with individually irreducible monic quadratics and tests all nonempty compositions on their critical values. Theorem 1 uses a prime $p\equiv1\pmod4$, a nonsquare $h\in\mathbb F_p$ and $\xi^p-\xi=h$. It gives a dynamically irreducible family $(X-b-\xi)^2+c+\xi$ with $b,c\in\mathbb F_p$ over $\mathbb F_{p^p}$. Each map sends $t+\xi$ to $(t-b)^2+c+\xi$ and hence preserves $\mathbb F_p+\xi$. The norm of each element of this translate is $h$. Theorem 2 gives a size bound from below for infinitely many fields. The invariant-set method is relevant, but this alphabet and these field hypotheses differ from those in E and the quadratic lift L.

**[HBM] and the translated example in §8.** The journal reference is [*Revista Matemática Iberoamericana* **35** (2019), no. 3, 847–855, DOI 10.4171/RMI/1072](https://ems.press/journals/rmi/articles/16173). Page numbers here refer to arXiv:1701.05031v2. In [§1, p. 1](https://arxiv.org/pdf/1701.05031v2#page=1) they explain dynamic irreducibility for one generator, also called stability. The [unnumbered first paragraph on p. 2](https://arxiv.org/pdf/1701.05031v2#page=2), before Lemma 1, treats $D_b=(X-b)^2+b-2$ over an odd finite field. They use $D_b^{\circ n}(b-2)=b+2$ for $n\ge1$ and give stability when both $2-b$ and $2+b$ are nonsquares. In §8, specializing to $q=7,b=4$ and translating the input gives irreducibility of $C^{\circ3}+4$. The image $\{3,6\}$ and the resulting assertion for arbitrary centered continuations are deductions here. The three quadratics over $\mathbb F_{13}$ in [HBM, p. 3](https://arxiv.org/pdf/1701.05031v2#page=3) form a dynamically irreducible set with nonzero centers. The word $[2,0,3,5]$ in §8 uses the centered alphabet and is checked separately.

**[BDFKW]** J. W. Bober, L. Du, D. Fretwell, G. S. Kopp and T. D. Wooley, [*On 2-superirreducible polynomials over finite fields*](https://arxiv.org/pdf/2309.15304v3#page=5), arXiv:2309.15304v3. Journal version in [*Indagationes Mathematicae* **36** (2025), no. 3, 753–763](https://doi.org/10.1016/j.indag.2024.08.005). Lemma 3.3, p. 5, tests $\alpha+c$ at a root $\alpha$ of a monic irreducible even-degree polynomial $P$, for all constants $c$ in the base field of odd order. The norm is $P(-c)$, so the value condition in §5 is equivalent. [Theorem 1.1(c), p. 1](https://arxiv.org/pdf/2309.15304v3#page=1) and [Theorem 3.4, p. 6](https://arxiv.org/pdf/2309.15304v3#page=6) give an asymptotic and an estimate for the count in the unrestricted monic class. For fixed odd $q$, even $d\to\infty$, the main term is $q^d/(d\,2^q)$. This gives existence for sufficiently large even degrees, including large powers of two. At $d=2^n$ our centered words account for only $q^n$ candidates among $q^d$ monic polynomials. The count gives no required intersection with that class.

There is also a direct necessary bound from their Theorem 1.1(b). A witness to E of length $n$ must satisfy $q\le(2^n-1)^2$. The degree is allowed to grow with $q$ in (9.0). This external bound is not used to prove E.

**[HJY]** Wade Hindes, Reiyah Jacobs and Peter Ye, [*Irreducible polynomials in quadratic semigroups*](https://arxiv.org/pdf/2208.03856v1#page=1), arXiv:2208.03856v1, Theorem 1.1 and Remark 1, p. 1. Given distinct integral constants and at least two irreducible generators over $\mathbb Q$, they obtain a prefix $\phi_i^{\circ N}\circ\phi_j\circ\phi_i$ for some $N\ge2$ working for every member of the generated semigroup on the right. For a product measure giving every generator positive probability, the remark gives positive probability of irreducibility at all finite stages. This is a close precedent for the quantifier order in §§9–10. Irreducibility over $\mathbb Q$ does not imply irreducibility after reduction to a given finite field.

### 12.3. Counts and the digit congruence

**[MSSS]** Bernard Mans, Min Sha, Igor E. Shparlinski and Daniel Sutantyo, [*Functional graphs of families of quadratic polynomials*](https://arxiv.org/pdf/2208.01885v2#page=4), arXiv:2208.01885v2, Theorems 2.4–2.5, p. 4, and [§4.4, pp. 12–13](https://arxiv.org/pdf/2208.01885v2#page=12). A shift $b$ passes the tests indexed by $u\in\mathcal E(V)$ precisely when $b$ has no incoming edge for any map $X^2-u$ in that family. For $Q=q^2=4k+1$ and constants $-u,-v$ their Theorem 2.4 gives $k+(\chi_K(v-u)-1)/2$, which is (11.4) since $\chi_K(-1)=1$. Theorem 2.5 gives an estimate for general families. Identifying the required test set of a word and realizing a two-element test set in §11.3 are separate steps.

**[Lu] Original source.** Édouard Lucas, *Théorie des fonctions numériques simplement périodiques*, *American Journal of Mathematics* **1** (1878), [no. 2, pp. 184–196](https://www.jstor.org/stable/2369308), [no. 3, pp. 197–240](https://www.jstor.org/stable/2369311) and [no. 4, pp. 289–321](https://www.jstor.org/stable/2369373). The relevant installment is no. 3, [DOI 10.2307/2369311](https://doi.org/10.2307/2369311). Section XXI on Pascal's triangle and Fermat's theorem begins on printed p. 229. The reduction by one base-$p$ digit, its iteration and the product **formula (137)** are on p. 230. The number labels the displayed congruence now called Lucas's theorem.

**French original, checked against the page images.** See the [scan of p. 229, PDF p. 34](https://archive.org/download/jstor-2369311/2369311.pdf#page=34) and [p. 230, PDF p. 35](https://archive.org/download/jstor-2369311/2369311.pdf#page=35). A second reproduction is in the [appendix to Douglas Smith's essay, PDF pp. 17–18](https://home.adelphi.edu/~bradley/HOMSIGMAA/lucas.pdf#page=17). Lucas uses $C_m^n$ for $\binom mn$. Write $d_i(z)=\lfloor z/p^i\rfloor\bmod p$ for the least nonnegative residue, $i\ge0$. The next two points distinguish what is printed from our reconciliation of the notation.

- The first reduction on p. 230 uses $\mu,\nu$ for the residues of $m,n$, and $m_1,n_1$ for their integer quotients by $p$. The second reduction uses $\mu_1,\nu_1$ alongside $m_2,n_2$. Applying the first rule to $m_1,n_1$ gives $\mu_1=d_1(m)$ and $\nu_1=d_1(n)$ at this step.
- Formula (137) itself starts with $C_{\mu_1}^{\nu_1}$, then $C_{\mu_2}^{\nu_2}$, and so on. The French sentence immediately below it lists the residues of $m$ and of the integer parts of $m/p,m/p^2,\ldots$, and likewise for $n$. Read in the listed order this gives $\mu_j=d_{j-1}(m)$ and $\nu_j=d_{j-1}(n)$ for $j\ge1$ **in the product**. Its first factor therefore includes the units. There is a local change in how the subscripts are used between the second reduction and the product. This reading reconciles the product with the recurrence. It does not establish why the notation changed.

**English edition, checked separately.** Édouard Lucas, [*The Theory of Simply Periodic Numerical Functions*](https://www.mathstat.dal.ca/FQ/simply-periodic.html), translated by Sidney Kravitz, translation edited by Douglas Lind, Fibonacci Association, 1969. Section XXI begins on [printed p. 60, PDF p. 64](https://www.mathstat.dal.ca/FQ/Books/Complete/simply-periodic.pdf#page=64). The first reduction on [printed p. 61, PDF p. 65](https://www.mathstat.dal.ca/FQ/Books/Complete/simply-periodic.pdf#page=65) has the same unsubscripted units and subscripted quotients. At the top of [printed p. 62, PDF p. 66](https://www.mathstat.dal.ca/FQ/Books/Complete/simply-periodic.pdf#page=66) the second reduction uses $\mu_1,\nu_1$, and the product (137) again begins at subscript $1$. Both displays follow the French indexing. The difference is in the sentence after (137). There the English edition describes $\mu_1,\mu_2,\ldots$ as the integer parts of $m/p,m/p^2,\ldots$, and similarly for $n$. It omits the initial residue of $m$ and the instruction to take residues of the quotients given in the French text. V1's reference to printed pp. 60–61 missed the product on p. 62.

**Check on a literal reading.** For $p=3$, $m=5$ and $n=1$, the digit product is $\binom21\binom10=2\equiv\binom51\pmod3$. Substituting just the successive integer quotients from the English sentence would instead give $\binom10=1$ followed by factors $\binom00$. This diagnoses a problem with that literal reading. The shift in the displayed subscripts is already visible in French. These pages do not establish who was responsible for either feature. The direct proof of (9.7) uses neither edition's subscript convention.

Only (9.7) is attributed to Lucas. The choice of the low block $v$, the obstruction at $j=D-1$ and the passage from $M_j(A_*)$ to $M_{2j}(B)$ require the separate arguments in §§9.6–9.7.

## 13. Changes, order checks and unresolved status

**UNVERIFIED.** V4 records a model recheck of the word hypotheses in §11.1, the indicated finite-field examples and the specific source passages cited for them. The small-field calculations are by hand. No exhaustive search or formal proof checker was used. The recheck leaves the general proof of E for independent scrutiny.

### 13.1. Revision history

**V3 to v4.** The comparison copy is `quadratic-extension-synchronization-lifting-section-9-2026-12-16-UNVERIFIED-v3.md` with SHA-256 `260f10711c8dec70db2262a9c58f2c09eb944437c686b99cdf859879ce88cedb`. Line numbers in this list refer to v3.

- **Header, lines 3–5.** Updated the version and scope of the changes.
- **§8, lines 309–311.** Added the direct proof for $[1,2]$ over $\mathbb F_3$, its only irreducible right extensions and the distinction between reaching an all-nonsquare image and admitting all continuations. Identified $[1,1]$ explicitly as the input to the lift.
- **§8, lines 327–333.** Computed $W'(L)=\{1\}$ and the exact norm image $\{3\}$ on $L$ in the $\mathbb F_{25}$ example. Contrasted this successful extension with the obstruction over $\mathbb F_3$.
- **§8, after line 335.** Preserved $[1,2,6]$. Added the translated third iterate $[2,5,5]$ over $\mathbb F_7$, with its tests and image, and $[2,0,3,5]$ over $\mathbb F_{13}$, with all successive preimages, prefix tests and forward images.
- **§11.1, line 596.** Specified $W\in\mathcal C_L$ and $W(K)\subseteq L$ and explained their roles in (6.1).
- **§12.2, after lines 689 and 702.** Identified the relevant branch in [FMS2, Example 3.12] and the precise stability observation in [HBM, §1]. Added the journal reference for [HBM] and separated the deductions for the centered examples from the source statements.
- **§13, lines 729–733 and 774.** Updated the scope, revision history and remaining questions. The earlier history is retained. Sections 1–7, 9 and 10 are unchanged.

**V2 to v3.** The comparison copy is `quadratic-extension-synchronization-lifting-section-9-2026-12-16-UNVERIFIED-v2.md` with SHA-256 `a68e9ee1763f12187b5e6f280b28a7f00772b7720f99fa3e5a79a9df97e3475a`. The following lines refer to v2.

- **Lines 171, 214, 241, 311–316, 713 and 726.** Replaced the ambiguous reference to a failed prefix with the persistence of an actual factorization under nonconstant right substitution. Clarified which test passes in the $\mathbb F_9$ example. Checked both orders of a bad letter and a synchronizing word on the same irreducible prefixes over $\mathbb F_{25}$.
- **Line 671.** Distinguished the auxiliary language from the irreducible language in [FMS2]. Explained the reversal, subset construction and final deletion of all nonaccepting states, with an example in which the last test alone passes.
- **Lines 460–464 and 688–690.** Linked the journal page images and separated the two uses of subscripts on French p. 230 from the wording in the English edition on pp. 61–62. The digit proof and the exceptional-case argument are unchanged.
- **Header and §13.** Updated version information, retained the previous change history and recorded the scope of this recheck.

**V1 to v2.** The following list records the earlier revision.

The comparison copy is `quadratic-extension-synchronization-lifting-section-9-2026-12-16-UNVERIFIED-v1.md` with SHA-256 `39b20aeb42fd61a0f3a4e7e47f582f2e2f37411a96b40ef064b1520dad08e6d3`. The line numbers in this list refer to that file.

- **Header and §§1–3, lines 3–5, 17, 30, 48, 100 and 102.** Updated the version and review status, highlighted the precedent over $\mathbb F_3$, defined both ways of extending a written word and wrote the image recurrence. Corrected “Append the final letter” at line 100 to **prepend $0$**. Included the final letter in the greedy length bound and specified the side for reset blocks. Formula (2.1) was already in the correct order.
- **§§4, 6 and 8, line 129 and additions after lines 134, 202 and 264.** Kept the earlier full-reversal example. Added a separate greedy run, its tie checks and the two trajectories for the misplaced zero. Gave the five written prefix tests and a common continuation that makes both incorrectly completed lifts reducible.
- **§§8–9, lines 258, 276 and 305.** Expanded the attribution already present in v1 to give the exact scope of [FMS2], Example 3.12. Separated the $\mathbb F_3$ prefix, the $\mathbb F_9$ lift and the all-fields claim. Made the right extension and preimage in §9.2 explicit.
- **§§9.6 and 12.3, lines 406 and 626.** Retained the verified French locator. Corrected the English page reference, explained the digit-index problem and gave the one-step reduction. The proof of (9.7) and the exceptional case in §9.7 are unchanged.
- **§§12–13, lines 600–643.** Added the conversion between transformation conventions, sharpened the hypotheses and scope of the cited results, supplied journal details for [FMS2] and [BDFKW], and expanded the audit record. No change to the conclusions of S, L or E is proposed.

### 13.2. Order check across the arguments

| Passage | Composition actually used and reason |
|---|---|
| §§2–4 | The current image is $P_j(K)$. The next letter acts on that set, so $P_{j+1}=f_{c_{j+1}}\circ P_j$. Completion gives $f_0\circ P_s$ and a reset block gives $f_0\circ f_c\circ R$. Both selection bounds count left extensions, with one further letter for completion. |
| §§5–6 | For monic irreducible $P$ of positive even degree, test $P(c)$ for $P\circ f_c$. A reducible prefix stays reducible under every nonconstant right substitution. In §8 the irreducible $P_\pm$ fail the endpoint condition, yet $P_\pm\circ T$ pass both tests. The intermediate tests read $W$ from the left. |
| §§7–8 | First construct $W$ on images. Then attach the completed $W$ on the right of $G=U\pm r_j$, followed by $H$ on the right. Evaluation meets $H$, then $W$, then $G$. The converse in §7 uses $G\circ(f_c\circ W_0)=(G\circ f_c)\circ W_0$, explaining why $G\circ f_c$ is a prefix. |
| §9 | For the written list $[a_1,\ldots,a_n]$, scaling multiplies the innermost constant by $\lambda^2$ and the outermost by $\lambda^{2^n}$. The next letter goes on the right. This gives (9.1), on which all subsequent moment and digit arguments depend. |
| §10 | The common word is $V=U\circ W$. Splitting $U=f_d\circ T$ gives the new common inner word $T\circ W$. In the tower the same order gives $T\circ W_n$. The count in §10.3 varies only the written suffix. |
| §11 | Adding a shift changes the outer constant. The identity $V_j(0)=V_{j-1}(c_j)$ tests written prefixes. In (11.3) the new outer letter acts on the old test set and contributes its own critical value. Repeated squarings in §11.3 are on the left. The gap argument uses this recurrence, and §11.5 distinguishes outer squaring from inner substitution. |

### 13.3. Proof obligations for further review

The following are the points where a shorter argument could fail.

| Step | What must be checked |
|---|---|
| §§2–4 | Count current conjugate pairs outside $L\cup M$. A targeted pair enters $M$ before merging. The chronological list must be reversed in the written composition. |
| §§5–8 | Keep the first sign, the even-degree norm and every intermediate test. In §6 the endpoint passes after a reducible prefix. In §8 an irreducible prefix fails the endpoint, and two different continuations give different outcomes. Irreducibility of each lifted factor uses the irreducibility of $U^2+a_j$ over the smaller field. |
| §§9.1–9.3 | Maximize over irreducible centered words of all lengths. Both signs of the scaling must stay within that class after appending the letter. The equality in (9.2) is an integer equality. The zeroth moment in (9.3) only yields divisibility by $p$. |
| §§9.4–9.5 | The Vandermonde argument includes exponent zero. The index $j$ is minimized across the entire family. Formula (9.5) counts the zero fiber once at $t=0$. The degree bound uses vanishing lower moments before interpolation. |
| §§9.6–9.7 | The first index fails when $j=D-1$. Formula (9.8) uses (9.5) at $t=j$, which is unrestricted. After choosing a maximizing $B$ with $M_{2j}(B)\ne0$, the proof uses (9.6) with $t'=(D-3)/2$ and $k=2j$. Both $2t'<j$ and the digit comparison for $2j$ are required. |
| §§10–11 | The universal quantifier follows the choice of prefix. The base field, the allowed continuations, the gap and the class of words must be kept fixed in each assertion. |

**Remaining questions.** Section 8 shows that some irreducible centered prefixes failing the endpoint condition can acquire all continuations by a right extension and others cannot. A general classification is left open here. The examples and automaton comparison give no independent proof of E. In particular the uniform use of (9.6) after selecting $B$ in §9.7 remains a point for independent review. The two Lucas editions establish the printed differences, while their editorial origin remains undetermined.

No minimal length for E, arbitrary prescribed-gap theorem, classification of all maximizing words or general sharp reset bound is asserted. The source comparison is selective and supports no inference of novelty or priority.
