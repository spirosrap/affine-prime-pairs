# Snapshot provenance and reproduction

## Full monic problem · 16 December 2026

The base is the 48-file release on `main`, commit `1fda66e5b1fcbf70f5aa703116852f71e5eb8797`, tree `2fb1630e5f8686488e2e2d1e5d7540918d5467d9`. The update adds [full-gap/](full-gap/README.md), extends the two root guides and replaces the checksum list. The original manuscripts, code, pins, trace and Git text settings are unchanged. The [file list](full-gap/FILES.txt) is the complete change from that commit. [SHA256SUMS](SHA256SUMS) covers the entire resulting checkout except itself.

The [revision fingerprints](full-gap/REVISIONS.tsv) identify seven frozen Lean trees. The [source ledger](full-gap/SOURCES.tsv) identifies imported files, shared sources and editorial transformations. See [checks and provenance](full-gap/CHECKS.md) for exact build profiles, dependency requirements, audit boundaries and exclusions. The formal reductions preserve open limit statements. Informal estimates depend on the cited mathematics. In particular the proposed final regrouping has no independent verification. No peer review or novelty claim is implied.

## Original 48-file release

The counts and build instructions below describe the original thin-family project and separate general note.

The [README](README.md) gives the theorem and links to the three manuscripts. [SHA256SUMS](SHA256SUMS) lists every distributed file except itself, with paths relative to this directory. The 42 research and build inputs retain their original basenames and file bytes. The README, this document, the checksum list, Git configuration files for text and exclusions, and [build driver](lean/build.py) were prepared for this snapshot.

## Manuscript identities

| Text dated 16 December 2026 | SHA-256 |
| --- | --- |
| [F729, unversioned simultaneous fixed gaps draft](manuscripts/f729/simultaneous-fixed-gaps-729-quadratic-compositions-2026-12-16-unverified-draft.md) | `73fec7cac0d09362a5382bc09eeff8641327186e74d249a4e2703adf3a3672ed` |
| [F729, v2 reading copy](manuscripts/f729/simultaneous-fixed-gaps-729-quadratic-compositions-2026-12-16-unverified-draft-v2.md) | `4ebab78885ddef1800ef1680d0572bfcc75febd03233277c6f9538a51cfa5711` |
| [Odd fields, UNVERIFIED v4](manuscripts/general-unverified/quadratic-extension-synchronization-lifting-section-9-2026-12-16-UNVERIFIED-v4.md) | `ceed6919c1ca56ddd820f92eb510b06480e49f6d0f36015165657f0fa8050dce` |

The F729 reports identify the **unversioned** draft as their target. A local diff against v2 shows changes in the header, §1 scope paragraph, §§7.1 and 7.3 comparisons, and §8 provenance. The theorem, bounds and proofs agree. The bytes from the start of the §2 heading up to the start of §7 hash to `ca14027c3a195c47d40d1a12a56c12c56615685d4e37d88cd71d46174c930680` in both. The reports do not assess the v2 literature edits.

Both §8 sections retain a historical link to `fixed-gap-729-quadratic-compositions-2026-12-16-unverified.md`. Its “Input SHA-256” is `4d9d2a2711af87544b7ca6ebbbb27d7fce14a9ecc0a4408f63e3edd4777ecb41`. That earlier note uses a different subfield argument, contains local paths and treats other questions. It is omitted, so this link is intentionally unresolved. Neither the formal proofs nor the reading copy require it. No earlier unrestricted-count drafts, pasted referee material, comparison diffs, archives or private logs are included.

## What the F729 reports establish

The three stages use the same base Lean sources. The distinctions below explain why earlier reports describe narrower results. Each theorem link goes to the source for the corresponding claim.

1. **Base theorem.** The main project report and the independent audit's final capture H identify 15 proof modules plus `Audit.lean`. An earlier failed capture was superseded. [`Gaps.main729`](lean/src/Main729.lean#L82) proves the existence of a root of $i^2=-1$ in `GaloisField 3 6` and [`Statement i`](lean/src/Main729.lean#L33) for every such root. The generic theorem assumes a finite field of characteristic 3, cardinality 729 and that root. The closed theorem supplies the field and root existence internally. [Normal](lean/src/Normal.lean) counts distinct polynomials. [Criterion](lean/src/Criterion.lean) and [Polynomials](lean/src/Polynomials.lean) connect the tests to irreducibility. [Density](lean/src/Density.lean), [Counting](lean/src/Counting.lean) and [Bounds](lean/src/Bounds.lean) prove the rational limit, error and bounds. [Consequences](lean/src/Consequences.lean) includes positivity iff a successful prefix reaches the full state, and the vanishing ambient proportion.
2. **Specified word.** The base [reduction](lean/src/Reduction.lean) proves existence. The deterministic extension and the separate selector audit cover the lexicographic choice on the *entire* current image. [`Gaps.Deterministic.concrete`](lean/src/LexMain.lean#L51) supplies roots $a^3-a=1$ and $i^2=-1$ and works for every such pair. The coordinates use $(1,a,a^2,i,ia,ia^2)$ in that order. Three squarings leave 39 conjugate pairs outside $\mathbb F_{27}\cup i\mathbb F_{27}$. After 39 selector applications and a final square, the reversed list gives a length-43 word into $\mathbb F_{27}$. [LexFinish](lean/src/LexFinish.lean) proves the intermediate tests, the scaled 49-letter prefix and irreducibility for arbitrary tails. [LexMain](lean/src/LexMain.lean) uses this word for the lower bounds. The limit and error apply independently of this choice.
3. **Literal trace.** The selector audit originally treated the displayed digits and the stopping time as execution evidence. The later nine-module certificate proves [`Exact.certificate`](lean/src/TraceResult.lean), [`Exact.paper_trace` and `Exact.whole_trace`](lean/src/TracePaper.lean) and [`Exact.literal_prefix`](lean/src/TraceField.lean). The first empty exceptional set is **after 19 applications**. Round 9 chooses `022011` and emits zero while still active. Rounds 20–39 are padding. The final image has nine points. These facts leave the stated length and lower bound unchanged.

In [trace.txt](lean/trace.txt) a triple `xyz` means $x+ya+za^2$, and a six-digit pick concatenates two triples. Each row describes the state *before* that application. The 1,321 bytes match the recorded executable output and independent model. [`Exact.exact_text`](lean/src/TraceResult.lean) proves equality for the pure [renderer](lean/src/TraceFormat.lean). The executable's printing, file contents and SHA-256 computations are ordinary runtime checks.

### Audit record identifiers

These are SHA-256 identifiers of the **historical reports** used to select the snapshot. The reports contain machine-specific references and are not distributed. The identifiers are for comparison with retained originals. They are neither signatures nor evidence of peer review.

| Local record | SHA-256 |
| --- | --- |
| Lean check of simultaneous fixed gaps, `REPORT.md` | `c73b8ee147cbbd38834ae84cbb4da250714a521094b5ff8888fff1ecc21983a9` |
| Independent F729 formalization audit, `REPORT.md` | `8bd652388d24459dfa83574e414b74450af5f0e8c0afc6d3c2525f7d458305fc` |
| Deterministic reduction, `REPORT.md` | `eb4fd1b982b99a17f8bf8d53242e01a245a2a54427f1956bd28189ec3189305f` |
| Independent selector audit, `AUDIT.md` | `01029b44c57af6015904a3845994f49a460eaebb92395f4471183622345cf3ff` |
| Literal selector certificate, `REPORT.md` | `e0642491d0e06ef3962e24f40ee0bfec867a3e13f44a0acf0930cc10ba6719de` |

The following source manifests can be reconstructed from `lean/src/`. Sort the indicated basenames in ASCII order. For each, write its lowercase SHA-256, two spaces, the historical prefix followed by the basename, and LF. Hash the concatenation. The rows overlap.

| Historical manifest and selection | Prefix | Manifest SHA-256 |
| --- | --- | --- |
| Capture H `proofs.sha256`, 16 files excluding `Lex*`, `Trace*`, `Inspect.lean` | `lean4-fixed-gaps-729-2026-12-16/proofs/` | `db471d2851f3e0230ad454a9a61c9f5b3ba9424835634f6def96d70e9fc79652` |
| Selector `CORE.sha256`, seven `Lex*` excluding `LexAudit` and `LexTrace` | `proofs/` | `6dc534f059a3f1c65e6b400bc1be15d5dc6867baaef9072652d6cc335ccb252e` |
| Selector audit `sources.sha256`, 25 files excluding `Trace*` and `Inspect.lean` | `src/` | `351818bebf53d0dff0dbf20662101ed2f1bcdc98ce4463f886caeaab0daf3a3c` |
| Certificate `PROOFS.sha256`, nine `Trace*` files | `src/` | `ba731d5180d8641f6e8a8963c9b20d137569f11bc4313df37293d0ac83169876` |

The certificate's broader `SOURCES.sha256` (`9b56200a67a39178c73fd24c6ab0b6fc19392401fd603ad96ced01d645d74b30`) also identifies `Inspect.lean`, the frozen 25 files, the audit-target draft, the trace and the executable. Only one copy of `LexTrace.lean` is needed. `TraceData.lean` and the finite checks are part of the proof sources.

### Logical and computational limits

The principal statements report only `propext`, `Classical.choice` and `Quot.sound`. The reports found no project axioms, admitted steps, native decision oracle or assumed positive density. The proof uses rational linear algebra for the recurrence and a polynomial identity for the orbit calculation. It does not certify the English exposition, every signed table entry, a numerical value for the limiting density, optimality, or the bibliography.

The historical audits used the same Lean kernel for compilation and replay. An experimental broader elaborator replay in the selector audit emitted private-name panics and was rejected. The direct kernel replay succeeded. The later certificate also rejected preliminary replay diagnostics and records successful final project and direct replays. The direct checks covered reachable declarations over `Init.Prelude`. They did not rebuild every external library or verify the compiler, runtime or hardware. The release driver below builds sources and checks printed queries and output. It does not reproduce those forensic replays.

## General note

**UNVERIFIED.** The v4 review is informal. Its §13 records a model recheck, finite examples and outstanding proof obligations. The local comparison with v3 confirms the same §9 text. The F729 audits do not certify any general odd-field claim.

Write $L=\mathbb F_q$ and $K=\mathbb F_{q^2}$ with $q$ an odd prime power. Words here use the centered letters $X^2+c$.

- **S (§2)** proposes that every allowed run produces a word $W$ over $L$ with $W(K)\subseteq L$. This condition alone gives no irreducibility.
- **L (§7)** assumes a common nonempty word $U$ over $L$ and distinct $a_j\in L$ with $U^2+a_j$ irreducible and everywhere nonzero nonsquare on $L$. With $W$ over $L$ as above and $r_j^2=-a_j$, it proposes simultaneous irreducibility of $U\circ W\circ H\pm r_j$ over $K$ for every centered inner word $H$ over $K$.
- **E (§9)** proposes existence over each $L$ of a nonempty irreducible centered word with everywhere nonsquare image. It is logically separate from S and conditional L. The general pair and tower deductions in §10 use E. The moment argument across maximizing sets, especially the exceptional index $j=D-1$ in §9.7, merits further review. The field changes at each doubling. There is no arbitrary prescribed-gap conclusion here.

The note credits Černý and Cameron for synchronization methods, Lucas for the digit congruence, Mans, Sha, Shparlinski and Sutantyo for related shift counts, and Bober, Du, Fretwell, Kopp and Wooley for the unrestricted 2-superirreducible setting. The unrestricted counts alone do not establish E within the centered family. See §12 and the [README](README.md#prior-work) for the sources used. No new literature search was made for this snapshot.

## Offline build

Use Python 3.9 or later with the standard library on a Unix-like system and **already prepared** local inputs. The recorded platform was Apple Silicon macOS. Other platforms have not been tested here.

| Input | Pin |
| --- | --- |
| Lean 4.24.0 release | `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`, target `arm64-apple-darwin23.6.0` |
| Recorded `bin/lean` SHA-256 on that platform | `9544be237d91099efe1db8cb97d0c359fa13aa94f565e9972bfb8b63abbcb437` |
| Mathlib v4.24.0 | `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` |
| Eight transitive packages | Use `rev` in [lake-manifest.json](lean/pins/lake-manifest.json) for `Cli`, `LeanSearchClient`, `Qq`, `aesop`, `batteries`, `importGraph`, `plausible` and `proofwidgets`. |

[lean-toolchain](lean/pins/lean-toolchain) and the Lake manifest are the original pin files from Mathlib. [SOURCES.json](lean/pins/SOURCES.json) lists the original archive URLs and hashes, including the historical cache extraction utility. These are reference data. No archive, package code, toolchain, compiled object or cache ships here.

1. Set `LEAN_ROOT` to the unpacked **distribution** containing `bin/lean` and `lib/lean/Init.olean`. Set `MATHLIB_ROOT` to the pinned Mathlib tree containing the two pin files and prebuilt imports under `.lake/build/lib/lean`. Keep its packages under `.lake/packages/<name>/` with their required objects in the same relative build layout. A source-only checkout is insufficient.
2. From a writable checkout of this repository run the commands below. Substitute the two existing absolute paths. Use paths without a colon. No Lake update, installer, network access or global Lean configuration is required.

```sh
export LEAN_ROOT=/path/to/lean-4.24.0
export MATHLIB_ROOT=/path/to/mathlib4
shasum -a 256 -c SHA256SUMS &&
  python3 -I lean/build.py "$LEAN_ROOT" "$MATHLIB_ROOT"
```

3. Expect the compiler version, 32 compiled modules, checks of 92, 98 and 34 axiom reports, and an exact match with [trace.txt](lean/trace.txt). Add `--verbose` to display all inspector output. Use `sha256sum -c SHA256SUMS` where appropriate.

The driver checks the compiler version and commit and compares the two Mathlib pin files byte for byte. Supply trusted local libraries at the indicated revisions. Matching pin files alone cannot authenticate the source tree or compiled imports. The driver creates a temporary directory under `lean/`, places it first in `LEAN_PATH`, then adds only Mathlib and its declared package library paths. It calls the distribution binary from `lean/src/` with `-t0 -j2 -DwarningAsError=true`, builds in the listed dependency order, runs the inspectors and executes `--run LexTrace.lean`. Temporary outputs are removed on normal exit. Missing objects require a prepared dependency tree. No pre-existing project objects are used.
