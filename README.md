# Affine prime pairs over finite fields

## The question, in plain English

How often are a polynomial and that same polynomial **plus 1** both prime? Here, a prime polynomial is one you can’t split into two polynomials of smaller positive degree using the same coefficient arithmetic. Mathematicians call it **irreducible**. It plays the role of a prime number, but it isn’t a prime number in disguise.

**What does 729 mean?** Think of the coefficients as letters in a fixed alphabet. The *field* supplies 729 choices for each coefficient, along with rules for adding, multiplying, and dividing by nonzero elements. It’s built from arithmetic modulo 3, not modulo 729. In `T² + aT + b`, there are just two slots to fill, `a` and `b`. Each has 729 choices, and repeats are fine. A higher degree means more slots, not a bigger alphabet.

**What counts as a pair?** Add 1 to the constant term and check that neither version factors. For example, in arithmetic modulo 5, `T² + 2` and `T² + 3` have no roots, so neither quadratic factors. At 729, **132,678 of the 531,441** quadratics with leading coefficient 1 pass both tests. That’s about one in four.

**What am I trying to prove?** Keep the field fixed at 729 and let the degree `n` grow. The prediction is that the fraction of degree-`n` polynomials with leading coefficient 1 that pass both tests is about **a specific constant divided by `n²`**, with the ratio tending to 1. This is the polynomial version of the [Hardy–Littlewood twin-prime prediction](https://arxiv.org/html/1808.04001#S1.SS1), not a step an integer twin-prime proof has to pass through.

**What’s known?** [Infinitely many pairs already exist at 729](https://www.pollack-math.net/hyph8.pdf#page=2). The question here is how many there are at each large degree. [Sawin and Shusterman](https://annals.math.princeton.edu/2022/196-2/p01) proved this kind of counting formula for much larger fields. Their bounds on the error don’t reach 729. I use Astra to explore ways of making the positive and negative terms cancel, and Lean to check selected algebraic steps. This project has not established the full count at 729. A recent external manuscript claims it; see the update below.

**Go deeper:** [The full problem and what would settle it](full-gap/README.md#what-would-settle-the-question) · [Latest working checkpoint](full-gap/notes/q729-signed-remainders-2026-12-20.md) · [Lean certificates](full-gap/lean/extra/adjacent-degree/README.md)

## Where the different field sizes stand

These are versions of the same counting question, not rungs that a proof has to climb in order.

| Field size | What’s known or being explored |
| --- | --- |
| **Below 729** | Small examples over 3 or 5 elements help check identities or count pairs by hand. The smaller powers of 3 are 3, 9, 27, 81, and 243. These examples and checks are not proofs of the large-degree formula. |
| **729 = 3⁶** | The main target here. There are exact calculations and machine-checked algebraic steps, but this project does not prove the full count. |
| **2,187 = 3⁷** | [Reduction to a central triangle](manuscripts/f2187/central-triangle-reduction.md). The note bounds the contribution outside the triangle; the signed cancellation inside it remains open. |
| **6,561 = 3⁸** | [v2 draft ready for specialist review](manuscripts/f6561/shift-one-review-draft-v2.md). A continuous deduction from two cited estimates; not independently verified. |
| **4,782,969 = 3¹⁴** | A larger test case for adapting the existing proof. The project explored a different split in the argument; this is not a published result of this project. |
| **14,348,907 = 3¹⁵ and higher powers of 3** | Covered by the [published Sawin–Shusterman theorem](https://annals.math.princeton.edu/2022/196-2/p01). This is the first power of 3 in [their theorem’s range](https://arxiv.org/html/1808.04001#S1.SS1), not the first field where the formula could be true. |

A [2026 preprint](https://hexagonmath.org/pdf/2612.01293) claims a broader range: odd field sizes of at least 50,000. In characteristic 3, that starts at 59,049. I list it separately from the peer-reviewed theorem; it would cover 3¹⁴ but not 729, 2,187, or 6,561.

**20 December external manuscript.** [Du, Shen, and Wang’s Theorem 1.1(2)](https://github.com/429349613/fq-char3-two-point-chowla/blob/cd60063b8fe9579b0aba6f0d2b992882d8637dd3/paper/all-finite-fields-twin-goldbach/main.tex#L150-L156) claims the full count for every power of 3, including 729, 2,187, and 6,561. This is a manuscript claim, not an independently verified result here. The [independent audit](full-gap/lean/extra/char3-external-audit/README.md#follow-up-audit-why-the-proof-is-not-independently-verified) records a normalization correction and repairs to parts of the Fourier argument. The full proof remains unverified: the shared-cofactor cancellation and strong reflection estimate with the sieve still need complete derivations. The audit gives a concrete test for the reflection step.

**What if every polynomial case were proved?** That would settle the polynomial counting question. The ideas might inspire a proof for ordinary integer twins, but even a proof for every finite field would not by itself show that infinitely many integer pairs `p` and `p + 2` are prime.

## Technical checkpoints

- [Full monic problem and current obstruction](full-gap/README.md) · [Offline builds and boundary tests](full-gap/CHECKS.md) · [Source records](full-gap/SOURCES.tsv)
- [Original release](PROVENANCE.md) · [Update file list](full-gap/FILES.txt) · [Whole-tree checksums](SHA256SUMS)

**19 December update:** A [joint-averaging working estimate](full-gap/notes/joint-moment-2026-12-19.md) makes the signed Fourier contribution from denominators of degree up to $0.45n$ exponentially small in the two-Möbius branch when both short factors have degrees between $0.14n$ and $0.50n$. The higher-frequency remainder and the full gap-one asymptotic over $\mathbb F_{729}$ remain open. The calculation is not independently reviewed or formalized in Lean.

**Endpoint checkpoint:** The [inverse-phase note](full-gap/notes/inverse-phase-endpoint-2026-12-19.md) records exact cancellation in the top even-degree layer and a fixed-witness averaging interval below it. The proposed bounds cover only provisional subranges; the endpoint remains open.

**20 December working checkpoint:** The [signed remainders note](full-gap/notes/q729-signed-remainders-2026-12-20.md) records a provisional mixed Fourier bound below the critical line and exact cancellation in the expanded even-degree benchmark. The remaining signed estimates are open. The new estimates are not independently reviewed or formalized in Lean.

Inspired by the Lean formalization accompanying [OpenAI’s Birch and Swinnerton-Dyer preprint](https://github.com/openai/math/blob/main/lean/docs/386.md), we isolated and [machine-checked two algebraic steps](full-gap/lean/extra/adjacent-degree/README.md) in the q=729 reduction: the primitive-triple reduction and the adjacent-degree cancellation. The BSD argument did not supply a new bound, and the main signed estimate remains open.

## What remains over 2,187

The [2187 reduction note](manuscripts/f2187/central-triangle-reduction.md) keeps the two divisor degrees separate. Using two cited estimates, it bounds the contribution outside a narrow triangle near two-thirds of the polynomial degree. The remaining signed sum in that triangle is the missing step. This is not a proof of the full asymptotic or a change to the status at 729 or 6,561.

## Separate analytic review draft over $\mathbb F_{6561}$

The [v2 shift-one draft](manuscripts/f6561/shift-one-review-draft-v2.md) is the current version for specialist review. It gives a straight-through argument from Sawin’s Proposition 8.16 and Sawin–Shusterman’s Theorem 2.1, with the singular-series calculation and the large-modulus deduction written out in the draft.

This is not independent verification, a Lean certificate, or a novelty claim. The [review checklist](manuscripts/f6561/README.md) lists what to check first. The [previous integrated draft](manuscripts/f6561/q6561-integrated-review.md) and earlier drafts remain available. The $q=729$ status is unchanged.

## Fixed gaps in quadratic compositions over $\mathbb F_{729}$

For **each nonzero constant gap** $h$ in $\mathbb F_{729}$, a positive limiting fraction of the distinct compositions of $k$ monic quadratics give an irreducible pair $F,F+h$. One can even prescribe an outer prefix that works for six output shifts at once, whatever comes after it. The formal statements and proofs for this field were checked in Lean 4.

**Scope.** At degree $n=2^k$ this family contains $729^{k+1}$ of the $729^n$ monic polynomials. Its share tends to zero. **Neither of the existing F729 manuscripts proves an asymptotic count of all monic $P$ of degree $n$ for which $P$ and $P+1$ are irreducible.** The separate general odd-field note is **UNVERIFIED**. This is a research snapshot dated 16 December 2026. No peer review, novelty or priority is claimed.

| Start here | What it covers |
| --- | --- |
| [F729 manuscript, v2](manuscripts/f729/simultaneous-fixed-gaps-729-quadratic-compositions-2026-12-16-unverified-draft-v2.md) | Reading copy with expanded scope and prior work. The original UNVERIFIED label is preserved. |
| [F729 audit target](manuscripts/f729/simultaneous-fixed-gaps-729-quadratic-compositions-2026-12-16-unverified-draft.md) | The exact draft used for the formal correspondence checks. The mathematical proof sections agree byte for byte with v2. |
| [Formal statement](lean/src/Main729.lean#L33) · [deterministic construction](lean/src/LexMain.lean#L51) · [literal certificate](lean/src/TracePaper.lean#L67) | Precise quantifiers, the specified selector, and its full trace. Lean checks the formal statements. Relating them to prose requires mathematical judgment. |
| [General note, v4](manuscripts/general-unverified/quadratic-extension-synchronization-lifting-section-9-2026-12-16-UNVERIFIED-v4.md) | **UNVERIFIED**, informal review only. No part is needed to prove the F729 theorem. |
| [Provenance and reproduction](PROVENANCE.md) · [SHA-256 manifest](SHA256SUMS) | File identities, audit boundaries, assumptions and local build requirements. |

## The F729 theorem

Let $K=\mathbb F_{729}$ and $f_c(X)=X^2+c$. Each member of the family $\mathcal D_k$ has a unique expression

$$
F(T)=(f_{c_1}\circ\cdots\circ f_{c_k})(T+z),\qquad (c_1,\ldots,c_k,z)\in K^{k+1},\quad k\ge1.
$$

The word runs from outermost to innermost. The free input translation $z$ is part of the count. For $0\in H\subseteq K$, count each base polynomial once in $N_k(H)$ if every $F+h$ with $h\in H$ is irreducible over $K$. One rational-valued function $\delta$ satisfies, for all such $H$ and $k\ge1$,

$$
0\le\delta(H)\le1,\qquad
0\le \frac{N_k(H)}{729^{k+1}}-\delta(H)
\le (728/729)^k.
$$

**When is positivity guaranteed?** Choose $i^2=-1$ in $K$. For $w^{91}=1$ and $j\in\{i,-i\}$, put

$$
H_{w,j}=w\big(\mathbb F_3\cup(j+\mathbb F_3)\big).
$$

For example, $w=1$ and $j=i$ give $\{0,1,-1,i,i+1,i-1\}$. For each pattern, **one length-49 prefix** works for all six shifts, every finite inner word over $K$ (including the empty word), and every $z$. Thus whenever $0\in H\subseteq H_{w,j}$,

$$
\delta(H)\ge729^{-49},\qquad N_k(H)\ge729^{k+1-49}\quad(k\ge49).
$$

Every prescribed nonzero $h$ belongs to some pattern with zero. The pattern and prefix may depend on $h$. Positivity for arbitrary sets of shifts would be false. Taking the entire field already fails the first test. The lower bound does not determine the optimal density or shortest prefix.

## How the proof works

1. The nonsquare tests for simultaneous irreducibility track a subset of $K$. At a proper subset at least one letter fails. The full set accepts every remaining letter. A finite rational recurrence gives the limit and the error bound.
2. Six outer letters handle the early tests and the image of $\mathbb F_{27}$. A further 43 letters send the whole field into that subfield. The construction checks the intervening tests as well. The [trace](lean/trace.txt) shows evaluation order and the reversed word used for composition.
3. Scaling transports the construction to the other patterns. Fixing 49 letters leaves $k-49$ letters and the input translation free.

## Separate general note · UNVERIFIED

For odd $q$, v4 proposes synchronization from $\mathbb F_{q^2}$ into $\mathbb F_q$ (S), a conditional lifting theorem (L), and existence over **every** $\mathbb F_q$ of an irreducible nonempty centered word with only nonsquare values (E). The all-fields argument in §9 remains open to scrutiny, especially §§9.5–9.7. The proposed pair in §10.1 has difference $2r$ with $r^q=-r\ne0$. It cannot give gap $1$ in that construction. See [the review boundaries](PROVENANCE.md#general-note).

## Prior work

- [Ferraguti, Micheli and Schnyder](https://doi.org/10.1093/qmath/hay015) established the quadratic tests, regular-language structure and translation results. Their Example 3.12 already gives arbitrary centered continuations for one output over $\mathbb F_3$.
- [Pollack, thesis §3](https://www.pollack-math.net/thesis/thesis-final.pdf#page=73) treats infinitude for nonzero constant gaps over fields of order other than two and simultaneous substitutions. The dyadic binomial examples alone have vanishing proportion here.
- [Heath-Brown and Micheli](https://doi.org/10.4171/RMI/1072) use invariant cosets and norms for dynamically irreducible sets. [Hindes, Jacobs and Ye](https://arxiv.org/pdf/2208.03856v1#page=1) give a fixed-prefix and positive-probability precedent over $\mathbb Q$.

See v2 §7 and v4 §12 for the precise hypotheses, additional precedents and source locators. These comparisons are selective.

## Reproduce the Lean results

From the repository root, with the [pinned inputs](PROVENANCE.md#offline-build) already available locally, run

```sh
shasum -a 256 -c SHA256SUMS
python3 -I lean/build.py /path/to/lean-4.24.0 /path/to/mathlib4
```

The build uses a fresh temporary object directory. It downloads nothing. The compiler, compiled libraries and package sources are external prerequisites.

No license has been selected for this snapshot.
