# Specialist review request: shift one over F₆₅₆₁

**Ready for specialist review; not independently verified.** The [integrated review draft](q6561-integrated-review.md) gives a deduction of the fixed-field counting asymptotic from the cited analytic estimates. An AI-assisted end-to-end audit found no gap in that deduction. It checked the small-modulus progression range (including degree one), both large-modulus ranges, the total error, and the removal of proper prime powers. The audit did not independently reprove the geometric inputs or establish novelty. This is not a Lean certificate and does not change the status at 729.

## What to check first

1. **Small moduli:** Sawin’s Proposition 8.16 at the $7/10$ cutoff, uniformity in the squarefree modulus, and the exact degree-one calculation.
2. **Large moduli:** the coprime cases of Sawin–Shusterman’s Proposition 4.3, especially the auxiliary-prime split that separates the two shift derivatives and the treatment of its at most two exceptional residues. Check the restricted principal-character count in the appendix.
3. **From weighted counts to prime pairs:** both degree weights, the singular series, and the error after removing proper prime powers.

The [original draft](shift-one-review-draft.md) used Theorem 4.5. The [intermediate checkpoint](primitive-bypass-checkpoint.md) developed the replacement. Both are preserved; start with the integrated draft.

This is a request for mathematical review, not for endorsement or priority.
