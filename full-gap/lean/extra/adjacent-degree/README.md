# Lean verification: adjacent-degree finite cancellation

**Scope.** These are standalone certificates for the polynomial and finite-sum steps of the [20 December working checkpoint](../../../notes/q729-signed-remainders-2026-12-20.md#even-degree-primitive-determinant-benchmark). They start **after** the signed Ramanujan-sum divisor expansion, not at the original Fourier expression.

- [PrimitiveBridge.lean](PrimitiveBridge.lean) starts with the two fixed-label polynomial congruences, with opposite signs on the two numerator legs. Under the stated degree and prime-center hypotheses, the cross differences are zero, and every solution in a nonempty capped family is a unique monic multiple of its primitive triple. The fiber is equivalent to the monic polynomials of the prescribed multiplier degree. The count is \(729^f\) over \(\mathbb F_{729}\) when the caps fit; the total slice theorem also covers empty slices. The paired-count theorem preserves the primitive upper term.
- [AdjacentDegree.lean](AdjacentDegree.lean) checks the two simultaneous cap shifts, the weighted cancellation \(q^f-q\,q^{f-1}=0\) for \(f>0\), finite assembly over common signed labels, and the final positive term in the truncated inversion sum. Its centered cap weights are rescaled by a common factor, as documented in the file.

Neither file checks the original Fourier/Ramanujan expansion, a sieve or signed correlation estimate, the physical positive-multiplier classes of the earlier kernel, or the full twin-prime asymptotic. The result is an exact checked reduction, not a stronger asymptotic bound. These standalone files do not change the existing frozen build profiles.

## Reproduce

The two files were checked with Lean **4.24.0** and, for the polynomial file, mathlib **v4.24.0** (commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`). No `sorry` or `sorryAx`; the printed axiom lists use only standard Lean axioms.

From an initialized mathlib v4.24.0 checkout, point `cert` to this directory in your clone:

```sh
cert=/absolute/path/to/affine-prime-pairs/full-gap/lean/extra/adjacent-degree
lean "$cert/AdjacentDegree.lean"
lake env lean "$cert/PrimitiveBridge.lean"
```
