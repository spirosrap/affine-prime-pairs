# Independent replay of the revised finite-field twin-prime theorem

This record concerns the proof by **Changlong Du, Zihao Shen and Haoyu Wang**, *On Twin Primes and Goldbach Representations over Finite Fields*, not a new proof of our own. The original goal of this repository was the asymptotic count of all monic irreducible pairs at shift one over the field of order 729.

## What was checked

- Source revision: [`0067966c1d5da5fc120c44c781298c73e64e5f6c`](https://github.com/429349613/fq-char3-two-point-chowla/tree/0067966c1d5da5fc120c44c781298c73e64e5f6c), [release v0.6.0](https://github.com/429349613/fq-char3-two-point-chowla/releases/tag/v0.6.0), [preprint](https://hexagonmath.org/abs/2612.03481).
- Source bundle `FullPaper11.zip`: SHA-256 `84ce9321e07aa0f2b26f4df4f87c77d8fd8946d7f01fa5f6eb586ae0406d94dd`.
- Module graph `modules.json`: SHA-256 `44f6840df211effd58c79d23856048880ae9f1e628daf1d487df5b728a652d24`.
- Lean 4.36.0, compiler commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`; Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- 23 December 2026: all 2,224 project source modules passed in a fresh replay (1,767 on the ARM64 Mac mini, 457 on the x86-64 ThinkBook). The two machines used the same compiler commit and dependency pins. No precompiled proof objects from the authors were reused. Completed local objects were transferred between machines with checksums.
- The final source audit reported **77,539 declarations checked; zero nonstandard axioms**. The permitted axioms were `propext`, `Classical.choice`, and `Quot.sound`. Archived upstream source warnings were allowed; local proof and audit modules treated warnings as errors.
- The independent Lemma 3.2 supplement replay passed all 24 modules at 23:59 Athens time on 23 December. Its audit checked 237 declarations with zero nonstandard axioms; `PaperThree.Lattice.fixed_product_selection` depends only on the three standard axioms.
- The exported terms from both machines agreed byte-for-byte according to their SHA-256 digest `de06b736d75f150c46ee4f825b9c14502a5cbaf42b4e9941e9776785bf7a7ce2`. Both report 40,743,646 expressions and 111,199 theorem records, with the three permitted axioms. At **00:17:49 Athens time on 24 December 2026**, the Mac rechecked the exported proof from an empty kernel environment. The export contains 2,267,527,034 bytes and 41,756,178 lines; the four requested roots were present, and `leanchecker --from-export` returned exit code 0: “Lean default kernel accepts the solution.” The redundant Linux kernel run was stopped after the Mac result. See the [machine-readable verification evidence](du-shen-wang-v060-replay-evidence.json).

## Exact original target

Let $q=729$, and let $N_n$ count all monic irreducible polynomials $P$ of degree $n$ such that $P+1$ is also irreducible, over the fixed field $\mathbb F_q$. The checked result is

$$
\lim_{n\to\infty} \frac{n^2 N_n}{q^n S_q(1)}=1,\qquad
S_q(1)=\prod_{\pi\ \mathrm{monic\ irreducible}}
\left(1-\frac{1}{(q^{\deg \pi}-1)^2}\right).
$$

The specific theorem `Article.Verified.shift_one_729` in the supplied `example729/ShiftOne729.lean.txt` was replayed on 23 December at 20:38 Athens time. It asserts the eventual relative error is less than every positive real epsilon for **any** finite field of order 729. Its axiom list is exactly the three standard axioms above. The proof uses the characteristic-three theorem from `RealThree`. Since no prime polynomial divides 1, its singular series is this repository's product. This is the full all-monic count, not the earlier sparse quadratic-composition family.

The main entry point `Article.theorem_1_1` assumes only a finite field; `Readback11.lean` restates all counts, local conditions and normalizations explicitly. `Article.theorem_1_1_with_orders` also proves the exceptional-order count. Its scope includes exact uniform twin-prime asymptotics in characteristic two (with admissible shifts, including the local restrictions at order two), characteristic three, and odd fields of order at least 1087 or order 625. For odd field sizes outside the 189 exceptional orders the uniform relative error tends to zero; for exceptional orders there are quantitative error and existence bounds, not a proof of exact asymptotics in every one. The characteristic-two Goldbach asymptotic and the uniform existence assertions for admissible representations are also included. This does not resolve integer twin primes, nor does it independently verify every auxiliary numbered theorem of the paper.

## The reported issue and correction

On 21 December our audit found a concrete deficiency in the printed normalizing factor of Lemma 3.2, not a counterexample to the theorem. With the paper's notation, the displayed second-moment bound did not imply the claimed saving after Cauchy–Schwarz. See [the issue](https://github.com/429349613/fq-char3-two-point-chowla/issues/2) and [Du's response](https://github.com/429349613/fq-char3-two-point-chowla/issues/2#issuecomment-7984464876) acknowledging the problem. The [revised manuscript](https://github.com/429349613/fq-char3-two-point-chowla/blob/0067966c1d5da5fc120c44c781298c73e64e5f6c/paper/all-finite-fields-twin-goldbach/main.tex) states a strengthened averaged bound. The [dedicated Lemma 3.2 supplement](https://github.com/429349613/fq-char3-two-point-chowla/tree/0067966c1d5da5fc120c44c781298c73e64e5f6c/paper/all-finite-fields-twin-goldbach/lemma32) checks the fixed-product estimates separately. This was an error in the deduction as printed; it is not evidence that the earlier weaker inequality was false. The revised formal main theorem does not depend on importing this separate supplement. This distinguishes the full formal proof from verification of the repair to the written argument.

Our contribution was reporting the specific normalization deficiency and performing an independent machine replay. The correction and theorem are the authors' work. Our earlier signed cancellation approach and candidate drafts are preserved as research history, not claimed as proofs of this result.

## Reproduction

Follow the pinned [verification guide](https://github.com/429349613/fq-char3-two-point-chowla/blob/0067966c1d5da5fc120c44c781298c73e64e5f6c/paper/all-finite-fields-twin-goldbach/VERIFICATION.md) and source-bundle README. Download the release asset and verify the checksum; use the pinned toolchain and exact dependency manifest. With fresh output and the pinned dependency packages already installed, run from the unpacked source bundle (POSIX shell; substitute local absolute paths):

```sh
python3 -B parallel_recheck.py --lean "$LEAN" --packages "$PACKAGES" --build "$BUILD" --jobs 3
python3 -B check_example729.py --lean "$LEAN" --packages "$PACKAGES" --build "$BUILD"
python3 -B check_export23.py --lean "$LEAN" --packages "$PACKAGES" --build "$BUILD"
# From the unpacked supplemental bundle's folder:
python3 -B check.py --lean "$LEAN" --packages "$PACKAGES" --build "$BUILD" --out "$SUPPLEMENT_BUILD"
```

The distributed replay used the same source hash and dependency graph checks as the upstream replay, scheduling dependency-ready modules and retaining the recorded build provenance. The exported kernel replay is the additional check from a fresh environment with the proof terms and named roots. The note records computational verification of the formal statement, not journal peer review or a claim that every line of the prose has been audited.

Acknowledgment: the ThinkBook assisted with the distributed Lean replay.
