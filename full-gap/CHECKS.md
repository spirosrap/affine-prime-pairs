# Offline reproduction and provenance

[Mathematical scope](README.md) · [Exact change from the base](FILES.txt) · [Original source digests](SOURCES.tsv) · [Revision identities](REVISIONS.tsv) · [Released file digests](../SHA256SUMS)

## Run from the repository root

Use a writable local checkout, Python 3.9 or later with its standard library, and a local C++17 compiler for the probe. The proof build needs the [original pinned dependencies](../PROVENANCE.md#offline-build). Set `LEAN_ROOT` to the unpacked Lean 4.24.0 distribution and `MATHLIB_ROOT` to the corresponding Mathlib tree with the declared packages and **prebuilt imports**. The [archive references](../lean/pins/SOURCES.json), [toolchain](../lean/pins/lean-toolchain) and [Lake manifest](../lean/pins/lake-manifest.json) identify those inputs. Missing libraries must already be prepared before an offline run. Nothing here installs, fetches or invokes Lake.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -I -B full-gap/lean/build.py "$LEAN_ROOT" "$MATHLIB_ROOT"
python3 -I -B full-gap/lean/build.py "$LEAN_ROOT" "$MATHLIB_ROOT" --extra low
python3 -I -B full-gap/lean/build.py "$LEAN_ROOT" "$MATHLIB_ROOT" --extra mesh
python3 -I -B full-gap/checks/run.py
~~~

`sha256sum -c SHA256SUMS` is an alternative for the first line. For the original quadratic project alone, run `python3 -I -B lean/build.py "$LEAN_ROOT" "$MATHLIB_ROOT"`. Use absolute dependency paths without colons. Temporary files under the respective build or test directory are removed on normal exit. Wait for a run to exit before staging files.

### Lean profiles

[build.py](lean/build.py) verifies the compiler version and commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b` and compares the two Mathlib pin files byte for byte. Each run starts with empty project object storage, compiles with two threads and warnings as errors, and prints each object SHA-256. The project object directory comes first in `LEAN_PATH`, followed by Mathlib and its package libraries. The default build traverses [modules.json](lean/modules.json) in order, sharing a module only when its source bytes agree. These are the observed clean offline results on Apple silicon.

| Command option | Modules | Declarations replayed | Excluded |
| --- | ---: | ---: | ---: |
| default, union of both branches and compatible extensions | 107 | 1,833 / 1,833 | 0 |
| `--extra low`, r2 plus the independent comparison | 28 | 543 / 543 | 0 |
| `--extra mesh`, r4 plus the separated-cell argument | 37 | 687 / 687 | 0 |

The profiles overlap. Do not add their declaration counts. All 107 default objects matched archived objects for r6, r7 and the separate extensions. Both extra builds also matched their respective archived objects. Object byte identity is an observation for these inputs and platform. Other installations may produce different bytes. The original release rebuilt separately with 32 modules, 92 + 98 + 34 axiom reports and the exact expected trace.

To isolate one frozen source tree, append e.g. `--revision r7-capped` to the default command. Choose one of the first seven keys in [modules.json](lean/modules.json). The original module orders are retained. The historical counts below come from the frozen builds. The clean combined run above checks the release sources together.

| Key | Modules | Original replay | Coverage of independent work |
| --- | ---: | ---: | --- |
| `r1-det` | 10 | 200 | An earlier independent 153-declaration run covered a smaller precursor. The determinant review replayed 200 and reconciled 87 named queries. |
| `r2-low` | 17 | 341 | [Low comparison](formal-reviews/low.md) and [high edge extension](formal-reviews/high.md). The two low arguments share field, divisor and CRT infrastructure. |
| `r3-sieve` | 26 | 493 | [Sieve review](formal-reviews/sieve.md) plus `Uniform`. |
| `r4-signed` | 34 | 640 | [Signed review](formal-reviews/signed.md) plus [mesh](formal-reviews/mesh.md). |
| `r5-centered` | 44 | 791 | [Centered review](formal-reviews/centered.md) plus three [Refine](formal-reviews/refine.md) modules. |
| `r6-joint` | 72 | 1,235 | [Independent comparison](formal-reviews/joint.md) and six [additional modules](formal-reviews/interior.md) using Refine. The latter are outside r6. |
| `r7-capped` | 75 | 1,322 | [Author's summary](formal-reviews/capped.md) and [precursor](formal-reviews/precursor.md). The sealed source build finished. The independent reassessment was paused. |

For r1 alone the driver compiles the ten files. Its original replay count is historical. The included [replay helper](lean/ReviewReplay.lean) starts at r2's 17 modules. It imports the external library base separately, checks module membership and replays the selected project declarations with `Lean.Environment.replay`. It rejects project axioms, admitted terms, unsafe or partial declarations and unexpected axiom dependencies. Each clean replay above reported only `propext`, `Classical.choice`, `Quot.sound` in the union. The helper itself runs as a tool. This uses the same Lean kernel and trusts the compiler, runtime, prebuilt imports and host. It does not certify the prose, external analytic inputs or unproved premises.

The original dependency inventory had 9,764 entries for the compiler, runtime, pin files, import objects and sidecars. Its SHA-256 was `d22f8e4a9f0d0485b0b31805b1b55ca30fb57ba6cacf85ba57654f5ffa120c8f` across all seven snapshots. The local entries were rehashed successfully for this update. The driver checks pins and version only. Those checks cannot authenticate a prebuilt third-party library. No dependency binaries or library sources are redistributed.

### Finite diagnostics

[run.py](checks/run.py) copies only the four test groups into a temporary directory. It runs the ordered [cases](checks/cases.json), checking each complete standard output against the digest of its original result. The `research` group supplies the main derivations, `early` and `late` contain independent implementations and `caps` contains the separate cap enumeration. Some programs require their sibling arithmetic code. The runner recreates the two prerequisite outputs for `late` from `negative_tests.py` and `check_paired.py`. It uses Python with `-E -S -B` for the individual scripts and `clang++` or `g++` with `-std=c++17 -O2` for the probe.

Use `--show` to see the values. Use `--skip-cpp` for the 38 Python checks alone. The full run with Python 3.9.6 and a C++17 compiler matched **39 of 39** archived outputs. Formatting or floating-point differences can change an output digest on another platform. Inspect any differences before interpreting the result. The C++ probe and displayed decimal margins are diagnostics. Even complete agreement on these finite grids supplies no limiting estimate.

| Test | Observations and failed shortcuts |
| --- | --- |
| [Balanced negative tests](checks/research/negative_tests.py) and [independent check](checks/late/independent.py) | Replacing the full density by the shorter one failed in 216 of 729 cases. Forcing a separated tail to vanish on nonsquarefrees failed in 501 of 3,144. The complete `negatives.tsv` described in the note is this first program's stdout. |
| [Conditional switch](checks/research/check_conditional.py), [counterexample](checks/research/counterexample.py), [partner rows](checks/research/partners.tsv) and [corrections](checks/late/correction-terms.tsv) | 564 kernels included 180 repeated moduli. There were 38,124 phased reconstructions and 12,450 failures without the phase. The [row verifier](checks/late/check_rows.py) reconstructs all 28 rows. The [false short-class inference](reviews/conditional.md) already fails at length zero. |
| [Joint edges](checks/late/check_edges.py), [paired check](checks/late/verify_paired.py) and [coefficients](checks/late/verify_coefficients.py) | The paired grid over $\mathbb F_3$ had 4,596 cases, 1,206 repeated moduli, 1,911 omitted-phase failures and 828 density differences. The [probe](checks/research/probe.cpp) is also over $\mathbb F_3$. |
| [Strict and relaxed caps](checks/caps/compare.py) | Through degree 6 over $\mathbb F_3$, the changed cap failed in 1,325 of 2,052 cases with $r/2<c<r$, and all 1,092 with $c=r$. At $2c=r$ the strict formula itself failed in 321 of 819. See the [separate Lean counterexamples](lean/src/CapExamples.lean) over $\mathbb F_{729}$. |
| [Regrouping](checks/research/check_regrouping.py) and [field arithmetic](checks/research/field.py) | 1,579 factorization types and 8,556 type/cap tests through degree 12. All 694 squarefree even cases vanished. With powers, 3,069 cases with an even distinct-prime count were nonzero. Over $\mathbb F_{729}$ the cubic $T^3-T$ and its translate split simultaneously. The negative quintic search concerns only $T^5-T+c$. |

## Reading the records

- [REVISIONS.tsv](REVISIONS.tsv) records each original archive's `SHA256SUMS` digest, its ordered `modules` file digest and a separate digest for the proof sources. To reconstruct `modules`, write one module name per line with a final LF. To reconstruct the source list, use that revision's filenames sorted in byte order, each row containing the lowercase SHA-256, two spaces, `src/Name.lean` and LF. Archive digests identify the originals, which also contained material omitted here.
- [SOURCES.tsv](SOURCES.tsv) uses paths relative to this directory for distributed files. Each origin identifies the source collection and relative path. Multiple rows for a file record sharing or a derived list. The first seven keys refer to frozen Lean projects. `audit-low` refers to the low review, `audit-high` to its separate edge extension and `audit-mesh` to the signed review's mesh extension. `uniform`, `refine` and `interior` refer to the sieve, centered-proof and joint-math extensions. `audit-` followed by the report group labels a formal review origin. Random local directory suffixes are omitted. The two independent r6 manifest hashes were `39dc3024c1cea010758da61e16c2d1f1d77ed03e915db532451e3704f720c647` and `77e1dfc193d82e04c78dc07f19f0ef56b68bae851d4adf8f2064efd1e87010ed` for the audit and separate mathematics respectively.
- All imported Lean files retain their bytes. The seven revisions share 97 distinct modules. Ten compatible extension modules bring the total to 107. [Extra profiles](lean/extra/profiles.json) map the two separate import graphs. For example the high proof's `Decay` later appears as `EdgeDecay` with a corresponding import change in `AuditReference`. The low profile retains the earlier names and the original `Bridge`. The signed project has a different `Decay`. Each build uses only its selected sources.
- The research inventory includes ten v1 packages from rough transfer through regrouping. All 80 entries of their original manifests were checked. The earlier smooth base and inverse derivation are shared with later packages. The Markdown documents are reading copies. Headers give status, links use distributed targets or become plain text, whitespace is normalized and empty TeX groups separate bracketed coefficients from parentheses that Markdown could parse as links. Recorded line numbers refer to the source before editing. Excerpts omit build transcripts, local instructions and evidence lists. Original first-person statements, draft names, digests and dates refer to their respective snapshots. Some reviews explicitly examined earlier captures. Their conclusions apply only to the stated passages.
- The imported programs retain the mathematical calculations. Thirty test sources lost trailing blank lines. The adapted `check_rows.py` drops a local manifest check, reads the included partner table, compares the supplied correction rows and avoids writing results. The runner supplies the historical directory dependencies. [cases.json](checks/cases.json) records result digests instead of shipping transcripts. The two drivers, profile maps, ledgers, file list and guides are release infrastructure.
- Excluded material comprises live workspaces, duplicate captures and archives, local automation, private logs, rejected source drafts, unrelated investigations, credentials, caches and third-party distributions. The earlier short-class mistake is documented with its correction. In Lean, the low review narrowed an overbroad power rewrite. The signed review reproduced a rejected cutoff proof and a redundant tactic after the goal had closed. Only the corrected modules enter these builds. Failed build attempts are distinct from mathematical counterexamples.

The cutoff is the sealed seventh revision and the regrouping draft as of 16 December 2026. The paired review is incomplete and the adaptive and regrouping arguments await verification. Nothing from a changing working directory is treated as a finished proof. See the [status guide](README.md) for the assumptions and the outstanding coupled limit.
