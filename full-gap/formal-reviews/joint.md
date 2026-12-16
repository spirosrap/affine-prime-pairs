> **Independent mathematical audit or extension · fixed snapshot.** Selected original passages. [Source and line ranges](../SOURCES.tsv) · [Checks and limitations](../CHECKS.md) · [Open problem](../README.md).

# Revision 6 joint comparison · independent audit

**16 December 2026, UTC.** The comparison and its finite bound passed independent checking. The value to which either individual sum tends has not been determined. No proof of `Twin.Full` or of the required signed cancellation was found. I found no mathematical mismatch in the sealed comparison.
## Exact mathematical scope

[Space](../lean/src/Space.lean) and [Constant](../lean/src/Constant.lean) retain all monics M(n) of exact degree n over K = GaloisField 3 6, cardinality 729. Q(d)=729ᵈ. N(n) counts each F once if F and F+1 are irreducible. The shift is the constant one. At n>0 it preserves M(n). Full is n²N(n)/Q(n) → S. S is the infimum and proved limit of the partial products through prime degree m of 1−1/(Q(deg P)−1)² for all monic irreducibles P. Positivity is proved.

Write L=j+k−n in the integers. Indices are ordered. B(n,j,k) is the mean on M(n) of bⱼ(F)bₖ(F+1), where bⱼ sums polynomial Möbius over monic degree-j divisors. R(j,k) is the signed coprime sum of μ(D)μ(E)/Q(j+k) on M(j)×M(k). T(n,j,k)=twoSigns is the corresponding μ(D)μ(E) sum of

**1{∃ A∈M(n−j), B′∈M(n−k), B′E−AD=1}/Q(n) − 1{IsCoprime D E}/Q(j+k).**

The sign follows from F=AD and F+1=B′E. [CRT](../lean/src/CRT.lean) gives the coprime fiber size Q(n−j−k) on L≤0, including equality, and zero for noncoprime pairs. On L>0 there is at most one hit. [Marginal](../lean/src/Marginal.lean) proves for n>0, j,k≤n that onHigh equals B−R everywhere. It equals T for L>0 and zero elsewhere. The hit indicator alone would lose multiplicity on low fibers.

| Sum | Exact range inside 0≤j,k≤n | Summand |
|---|---|---|
| Twin.allSigned | L>0 | (j−0.73n)(k−0.73n) T |
| Twin.terminalTotal | L>0 | (j−n)(k−n) T |
| Audit.remainder | L>0 | (j−n)(k−n) B |
| Edge.bulk | L>0, 3≤j,k<n | (j−n)(k−n) B |
| Twin.excessTotal | L>0 | L²T/2 |
| Twin.deepTotal | L≥3 | (L−1)(L−2)T/2 |

The center 0.73 is an exact real rational numeral. AllSigned includes terminal degrees. Centering at n kills both terminal weights exactly. Edge.bulk still includes L=1 and L=2 when the other conditions allow. DeepTotal keeps j=n or k=n whenever the other index is at least three, including (n,n) for n≥3. For example the shifted coefficient at (n,3) is 1. At n=3 the deep sum can have the (3,3) entry while Edge.bulk is empty.

### Direct comparison

`Compare729.bridge_limit : Tendsto (fun n => Twin.allSigned n - Edge.bulk n) atTop (𝓝 0)` has no hypotheses. For every ε>0 there exists N such that for all natural n≥N the absolute difference is <ε. Only n tends to infinity, with no sieve parameter, subsequence, moving mesh or exchange of limits.

1. [Marginal](../lean/src/Marginal.lean) gives complete B row and column sums zero for n>0. Subtracting the exact reference gives signed T margins bounded by (101/200)ⁿ for each fixed index ≤n. [Bridge](../lean/src/Bridge.lean) additionally gives 42/6^(n+i) in either orientation, and for n≥2, j,k≤n, L>0, min(j,k)≤2, |T|≤31886502ρⁿ+294/6^(j+k), ρ=1−1/1062882. No B symmetry is assumed. The margins control absolute values after summation.
2. [Excess](../lean/src/Excess.lean) uses the change of weights a(j)+a(k) with a(i)=0.27ni−0.23355n². The margins give |allSigned−terminalTotal|≤4n³(101/200)ⁿ for n>0. The sharper centered margins are independent supporting results.
3. `Compare729.terminal_identity` for n>0 gives terminalTotal = Audit.remainder − Audit.high n refCoeff. For n≥4, [Edge.two_missing](../lean/src/Bulk.lean) gives Audit.remainder − Edge.bulk = (n−2)(B(n,2,n−1)+B(n,n−1,2)). At n=3 these two pairs coincide. This is the reason for the finite lower threshold.
4. `Compare729.bridge_exact` therefore has the signs **(allSigned−terminalTotal) − Audit.high n refCoeff + Edge.cost n**. `Compare729.bridge_bound` proves for all n≥4
   **|allSigned−Edge.bulk| ≤ 4n³(101/200)ⁿ + 1176n⁴/6ⁿ + 63773004nρⁿ.**
   The last term uses actual quadratic-edge cancellation via Edge.oscillation. Its rate is close to one. It gives no control over the common interior sum.
5. The proof of bridge_limit combines Twin.terminal_vanish applied to terminal_bound, Audit.high_reference_limit and Edge.bulk_approx using terminal_identity eventually for n>0. The finite inequality is a separate theorem. The 389-declaration closure contains 246 named declarations, with no Full, normalized, S, corr, HighDeletion, SmallFactorTail, RoughCancellation, parity, rectangle, mixed or all-signed cancellation premise, and no asymptotic equivalence. All 12 root closures agree with both the independent Lean traversal and the worker's table. Twin.Rough occurs through support_count → supp_budget at z=1. Positivity of prime degrees supplies that condition for every monic polynomial, imposing no roughness cutoff on the sum. The 84 theorems checked for dependencies passed exclusions of the target and open predicates.

### Boundary layers and distinct logical routes

[Shifted](../lean/src/Shifted.lean) reweights the **whole** high region by adding a(j)+a(k) to terminalWeight, where a(i)=i²/2−n²/4−3i/2+3n/4+1/2. The resulting weight vanishes at L=1,2. `Twin.deep_eq` holds for all n, and `Twin.deep_bound` costs ≤4n³(101/200)ⁿ for n>0 relative to terminalTotal. These are the first two layers above the exact CRT boundary. Neither original layer is individually proved small. `Twin.deep_difference` gives allSigned−deepTotal→0. `Compare729.deep_bulk_limit` subtracts this from bridge_limit. Its 402-declaration closure excludes the target and equivalences.

`Twin.full_iff_deep` uses full_iff_allSigned and deep_difference. Its proof has no auditor or Compare729 dependency. `Edge.full_iff_bulk` uses Audit.full_iff_high and Edge.bulk_approx. Both are equivalences. Neither supplies convergence of the sum on its right. Separately `Twin.full_iff_mixed_high` retains deleted + mixedTotal, while `Twin.full_iff_mixed` takes HighDeletion. The sealed short-block and short-total bounds require n≥100, t,s∈J(n) for the block, with natural quotient n/50 in the exponent. They do not settle the mixed contribution. Earlier sieve routes retain their own fixed-δ then small-δ quantifiers. None is used by bridge_limit.

**Open at the freeze.** No theorem here proves allSigned, Edge.bulk or deepTotal tends to zero. In particular comparison to within o(1) cannot determine a common value or imply that either sequence converges. The separate mathematical directory records additional estimates and the precise remaining signed sum. Its contents are outside this sealed revision.
