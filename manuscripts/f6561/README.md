# Specialist review request: shift one over F₆₅₆₁

Start with the [v2 review draft](shift-one-review-draft-v2.md). It gives the proposed fixed-field counting asymptotic for monic irreducible pairs with shift +1 in one document, using two external analytic inputs from the cited arXiv versions. The deduction has not been independently verified, the journal versions have not been checked, and no novelty is claimed. This is not a Lean certificate and does not change the status at 729.

## What to check first

1. **Small moduli (§2):** Sawin’s Proposition 8.16 at the 7/10 cutoff for squarefree moduli, the separate degree-one calculation, and the singular-series truncation.
2. **Linear forms (§3):** whether every surviving character sum satisfies Sawin–Shusterman’s Theorem 2.1. Check the discriminant and resultant reduction, the derivative congruence count, and the square-counting lemma when the parameters share primes.
3. **Large moduli and the final count (§§4–5):** whether both divisor ranges, the auxiliary-prime split and its exceptional residues, and the removal of proper prime powers preserve the stated error bound.

**Specific source check for §3.** [Theorem 2.1 in arXiv v2](https://arxiv.org/pdf/1808.04001v2#page=8) requires a nontrivial character on the squarefree modulus, not a primitive one. Regime 2 can include factors where the local character is trivial and the factor only enforces coprimality. Check the exceptional-point calculation in [Lemma 2.6](https://arxiv.org/pdf/1808.04001v2#page=12), which invokes Lemma 2.5 for the generic-fiber Euler characteristic, when the character restricts trivially to the exceptional divisor. Compare it with the [published version](https://annals.math.princeton.edu/2022/196-2/p01). This is a source-level review question, not a claim that the theorem is false.

The [previous integrated draft](q6561-integrated-review.md), [original review draft](shift-one-review-draft.md), and [intermediate checkpoint](primitive-bypass-checkpoint.md) are preserved for comparison.

This is a request for mathematical review, not for endorsement or priority.
