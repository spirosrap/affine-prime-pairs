# Affine prime pairs over finite fields

> **23–24 December 2026: the original full-count target is resolved by the external theorem of Du, Shen and Wang. Our independent Lean 4.36 replay passed all 2,224 source modules, all 24 supplemental modules, and the final exported kernel check, with no nonstandard axioms.** [Verification record and scope](full-gap/notes/du-shen-wang-v060-replay.md). The authors also corrected the bound reported in [our Issue #2](https://github.com/429349613/fq-char3-two-point-chowla/issues/2). Our own earlier cancellation route remains incomplete; the proof belongs to the authors.

## The question, in plain English

How often are a polynomial and that same polynomial **plus 1** both prime? Adding 1 changes only the constant term. Whether that tiny change preserves primality is the question behind this project.

### What makes a polynomial prime?

The connection to prime numbers is **factorization**. The number `15` splits as `3 × 5`. The polynomial `T² − 1` splits as `(T − 1)(T + 1)`. A prime polynomial is one you **cannot** split into two positive-degree polynomials using coefficients from the same field. The usual word is **irreducible**. You don’t plug in a number for `T` to turn it into an ordinary prime.

A root is a clue to a factor: if `P(a) = 0`, then `T − a` divides `P(T)`. For a quadratic, that’s enough: any split would have to produce two linear factors. For higher degrees, checking roots alone can miss a split, such as a quartic that factors into two quadratics.

### Try it with five numbers

Use the numbers `0, 1, 2, 3, 4`, with all arithmetic taken modulo 5. The modulo rule isn’t a separate trick for testing roots; **it’s the arithmetic of this example**. For instance, `3² = 9` leaves remainder `4`, so `3² + 1 = 0` in this field. That makes `3` a root of `T² + 1`.

Now try `P(T) = T² + 2` and `P(T) + 1 = T² + 3`. The only possible squares modulo 5 are `0, 1, 4`. The two equations would need a square of `3` and `2`, respectively. Neither has a root, so both are prime polynomials. That’s one pair you can check by hand.

### What does 729 count?

It counts **choices for each coefficient**, not the number of slots. In `T² + aT + b`, there are two slots to fill because the leading coefficient is fixed at 1. Each has 729 choices, and repeats are allowed. A degree-`n` polynomial with leading coefficient 1 (called **monic**) has `n` free slots. The field has 729 elements and is built from arithmetic modulo 3; it is **not** ordinary arithmetic modulo 729.

### What makes the count interesting to me?

I can check a pair by hand in the toy example. At 729, there are exactly **132,678 pairs among 531,441 monic quadratics**, about one in four. But I want to know what happens as the degree grows while those 729 coefficient choices stay fixed. The prediction says the fraction is asymptotic to **a specific constant divided by `n²`**: the ratio of the actual fraction to that prediction should tend to 1.

The part I find fascinating is why the prediction should work. The two tests share almost the entire polynomial, so treating them as independent misses something. For instance, modulo any prime polynomial `R`, the remainders `0` and `−1` make one side or the other divisible by `R`. These local restrictions explain where the predicted constant comes from, but they don’t prove that the errors from the two tests cancel at large degrees. That’s what I explored with Astra, using Lean to check selected algebraic steps. The external proof now establishes the predicted asymptotic for this field.

**Where things stand:** [Du–Shen–Wang, v0.6.0](https://github.com/429349613/fq-char3-two-point-chowla/releases/tag/v0.6.0) gives the full asymptotic for fixed fields of characteristic three, including 729. Our independent replay checked the authors’ formal theorem and explicit shift-one specialization. This goes beyond the earlier [infinitude result](https://www.pollack-math.net/hyph8.pdf#page=2) at 729 and the [Sawin–Shusterman](https://annals.math.princeton.edu/2022/196-2/p01) counting theorem for much larger fields. It is not a proof of integer twin primes.

**Go deeper:** [The full problem and what would settle it](full-gap/README.md#what-would-settle-the-question) · [Working checkpoint](full-gap/notes/q729-signed-remainders-2026-12-20.md) · [Lean certificates](full-gap/lean/extra/adjacent-degree/README.md)

## Where the different field sizes stand

These are versions of the same counting question, not rungs that a proof has to climb in order.

| Field size | What’s known or being explored |
| --- | --- |
| **Below 729** | The external theorem covers all powers of 3, including 3, 9, 27, 81 and 243. Some small odd fields of other characteristics have bounds rather than exact asymptotics. |
| **729 = 3⁶** | Original target. The authors’ exact shift-one asymptotic was independently replayed in Lean; the original cancellation route here is still incomplete. |
| **2,187 = 3⁷** | [Reduction to a central triangle](manuscripts/f2187/central-triangle-reduction.md). The note bounds the contribution outside the triangle; that route remains incomplete. The external theorem covers this field. |
| **6,561 = 3⁸** | [v2 draft ready for specialist review](manuscripts/f6561/shift-one-review-draft-v2.md). Our separate analytic draft is not independently verified. The external theorem covers this field. |
| **4,782,969 = 3¹⁴** | A larger test case for adapting the existing proof. The project explored a different split in the argument; this is not a published result of this project. |
| **14,348,907 = 3¹⁵ and higher powers of 3** | Covered by the [published Sawin–Shusterman theorem](https://annals.math.princeton.edu/2022/196-2/p01). This is the first power of 3 in [their theorem’s range](https://arxiv.org/html/1808.04001#S1.SS1), not the first field where the formula could be true. |

A [2026 preprint](https://hexagonmath.org/pdf/2612.01293) claims a broader range: odd field sizes of at least 50,000. In characteristic 3, that starts at 59,049. I list it separately from the peer-reviewed theorem; it would cover 3¹⁴ but not 729, 2,187, or 6,561.

### Historical audit of the earlier preprint

**External preprint and 21 December audit (superseded by the revised release).** [Du, Shen, and Wang’s Theorem 1.1(2)](https://github.com/429349613/fq-char3-two-point-chowla/blob/cd60063b8fe9579b0aba6f0d2b992882d8637dd3/paper/all-finite-fields-twin-goldbach/main.tex#L141-L156) claims the full count for every fixed field of characteristic three, including 729. **At the time, we had not independently verified that claim.** The issue below is in the general characteristic-three argument in the pinned v1 source, not specific to 729 or to the shift $+1$.

#### Where the original preprint's argument stopped

[In Lemma 3.2](https://github.com/429349613/fq-char3-two-point-chowla/blob/cd60063b8fe9579b0aba6f0d2b992882d8637dd3/paper/all-finite-fields-twin-goldbach/main.tex#L885-L907), the printed second-moment bound does not imply the exponential saving claimed in the following Cauchy–Schwarz step. Write $S$ for the unnormalized weighted second-moment sum, using the paper's parameters. The lemma prints $q^{-w-2z+a_*}S \ll q^{-j-\Omega_\kappa(n)}$. On the full-rank fibers, normalizing by the fiber size $q^{z-a_*}$ and averaging over the $q^w$-scale normal box makes the relevant squared relative deviation $q^{-w-2z+2a_*}S$. Thus the printed bound gives, at best, a relative $L^1$ bound on the scale $q^{(a_*-j)/2-\Omega_\kappa(n)}$, not the saving asserted in the paper. This is an error in the deduction as written, not just a missing reference or a build that hasn't run.

**What we tested to repair it.** [Shen’s longer companion draft](https://github.com/429349613/fq-char3-two-point-chowla/blob/cd60063b8fe9579b0aba6f0d2b992882d8637dd3/paper/all-finite-fields-twin-goldbach/szh/Shen_Prime_Pairs_Characteristic_Three_and_Large_Odd_Fields.tex#L450-L470) uses the stronger normalization $q^{-2z}S$. A bound of the claimed strength at that normalization would give the intended Cauchy–Schwarz saving, since $w=2a_*-j+O(1)$. We checked the proportional-pair count and rederived the low-degree-normal tail in this approach. We also checked where a congruence argument stops: in the affine slices used in the reconstruction, compatibility modulo common factors does not by itself ensure that solutions lie in the required degree boxes. The cutoffs can depend on an inverse residue and leading coefficients. We did not verify the needed bound for the remaining weighted pairs with all those restrictions in place. The [companion Lean second-moment split](https://github.com/429349613/fq-char3-two-point-chowla/blob/6dda866e5cf5748dc58e8f738143605e8f1e0dbe/lean/OddTwin/Core/Char3Prop33EndToEnd.lean#L2873-L2894) takes its high-normal estimate as a hypothesis. Correcting the normalization is not a proof of that estimate.

**Separate checks.** The monic Fourier test also needs its leading-term contribution: for a monic polynomial $D^*=T^S+d$, the equations on $d$ are affine, not homogeneous. The longer draft's formulation on $V_{S+1}$ retains that term. On the reflection branch, we checked the unsigned sieve remainder in the paper's setting and [machine-checked the full-period count](full-gap/lean/extra/char3-external-audit/ReflectionSievePeriod.lean). Neither proves the signed reflection sum or the final theorem. See the [conditional shift-one reconstruction](full-gap/lean/extra/char3-external-audit/Q729-verification-draft.md) and the [audit and reproduction notes](full-gap/lean/extra/char3-external-audit/README.md).

**What would change the status (21 December).** A proof of the stronger weighted estimate, or a replacement argument giving the same saving in Proposition 3.3, would repair this step. The remaining signed reflection and smallest-prime removal estimates would still need to be verified before calling the characteristic-three branch complete. We have not shown that the gap cannot be repaired, and we have not found a counterexample to the theorem.

**23 December outcome:** The [author’s response](https://github.com/429349613/fq-char3-two-point-chowla/issues/2#issuecomment-7984464876) acknowledged that the printed bound did not justify the saving. The [revised source](https://github.com/429349613/fq-char3-two-point-chowla/tree/0067966c1d5da5fc120c44c781298c73e64e5f6c/paper/all-finite-fields-twin-goldbach) supplies a stronger averaged estimate and a separate Lean supplement. The [independent verification record](full-gap/notes/du-shen-wang-v060-replay.md) supersedes the earlier unresolved status for the external theorem.

**What if every polynomial case were proved?** That would settle the polynomial counting question. The ideas might inspire a proof for ordinary integer twins, but even a proof for every finite field would not by itself show that infinitely many integer pairs `p` and `p + 2` are prime.

## Technical checkpoints

- [Full monic problem and current obstruction](full-gap/README.md) · [Offline builds and boundary tests](full-gap/CHECKS.md) · [Source records](full-gap/SOURCES.tsv)
- [Original release](PROVENANCE.md) · [Update file list](full-gap/FILES.txt) · [Whole-tree checksums](SHA256SUMS)

**19 December update:** A [joint-averaging working estimate](full-gap/notes/joint-moment-2026-12-19.md) makes the signed Fourier contribution from denominators of degree up to $0.45n$ exponentially small in the two-Möbius branch when both short factors have degrees between $0.14n$ and $0.50n$. The higher-frequency remainder remained unproved in our own route; the external theorem now resolves the target. The calculation is not independently reviewed or formalized in Lean.

**Endpoint checkpoint:** The [inverse-phase note](full-gap/notes/inverse-phase-endpoint-2026-12-19.md) records exact cancellation in the top even-degree layer and a fixed-witness averaging interval below it. The proposed bounds cover only provisional subranges; the endpoint remains open.

**20 December working checkpoint:** The [signed remainders note](full-gap/notes/q729-signed-remainders-2026-12-20.md) records a provisional mixed Fourier bound below the critical line and exact cancellation in the expanded even-degree benchmark. The remaining signed estimates are open. The new estimates are not independently reviewed or formalized in Lean.

Inspired by the Lean formalization accompanying [OpenAI’s Birch and Swinnerton-Dyer preprint](https://github.com/openai/math/blob/main/lean/docs/386.md), we isolated and [machine-checked two algebraic steps](full-gap/lean/extra/adjacent-degree/README.md) in the q=729 reduction: the primitive-triple reduction and the adjacent-degree cancellation. The BSD argument did not supply a new bound, and the main signed estimate remains open.

## What remains over 2,187

The [2187 reduction note](manuscripts/f2187/central-triangle-reduction.md) keeps the two divisor degrees separate. Using two cited estimates, it bounds the contribution outside a narrow triangle near two-thirds of the polynomial degree. The remaining signed sum in that triangle is the missing step. This local reduction is not a proof of the full asymptotic; the external theorem covers all three field sizes.

## Separate analytic review draft over $\mathbb F_{6561}$

The [v2 shift-one draft](manuscripts/f6561/shift-one-review-draft-v2.md) is the current version for specialist review. It gives a straight-through argument from Sawin’s Proposition 8.16 and Sawin–Shusterman’s Theorem 2.1, with the singular-series calculation and the large-modulus deduction written out in the draft.

This is not independent verification, a Lean certificate, or a novelty claim. The [review checklist](manuscripts/f6561/README.md) lists what to check first. The [previous integrated draft](manuscripts/f6561/q6561-integrated-review.md) and earlier drafts remain available. This remains a separate draft, not the external theorem.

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
