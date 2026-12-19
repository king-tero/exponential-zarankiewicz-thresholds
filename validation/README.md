# External proof checks for R24.3

**Bernardo Quintero** · 19 December 2026 · [Español](LEEME.md)

Three external checkers accepted the proof export. It covers the [501 named theorems](targets.txt) in the axiom checks of R24.3 and their dependencies, including the statements corresponding to the twelve numbered results of the article. The export contains proof bodies for every target. The only declared axioms are `propext`, `Classical.choice` and `Quot.sound`. The [printed statements](report/statements.txt) and the article's guide on page 18 are useful for checking what these theorems say.

| Check | Input | Outcome |
| --- | --- | --- |
| [con-leche](report/con-leche.log) | NDJSON | 81,420 declarations accepted |
| [con-ron](report/con-ron.log) | Same NDJSON | 81,420 declarations accepted |
| [Nanoda](report/nanoda.log) | Same NDJSON | 84,103 declarations checked without errors |
| [con-ron](report/olean.log) | Compiled modules, 501 selected roots | 81,420 declarations accepted |

The checkers have different counting conventions. The independent [coverage check](report/coverage.log) uses theorem names. Of the 501 targets, 499 have namespace `Thresholds` and two have namespace `PNT`. Examples in the verification files are checked separately by Lean. The dependency closure excludes unrelated library declarations.

## Fastest route from the supplied proof export

Extract the validation archive beside `Quintero-R24.3-proof-export.ndjson.zst`. On Linux with Bash, Git, Elan, Python 3, zstd and standard build tools, run these commands from their parent directory. The first build downloads the pinned [con-leche source](https://github.com/leanprover/con-leche/tree/2605918cd2ebcb897eb357b29d3a3b7f8298a31e) and uses its own Lean 4.37.0 toolchain. This route works without a local Mathlib installation.

~~~sh
(cd r24.3-validation && sha256sum -c SHA256SUMS)
mkdir -p received
sed -n '2p' r24.3-validation/release.sha256 | sha256sum -c -
zstd -dc Quintero-R24.3-proof-export.ndjson.zst > received/r24.3.ndjson
bash r24.3-validation/model.sh tools received --export-only
~~~

This checks the distributed proof object. Use the next route to connect it to the released source and repeat the three negative controls.

## Rebuild from the article archive

Start in a separate empty directory with the two ZIP files. Install a current stable Rust toolchain with Cargo in addition to the prerequisites above. Shell scripts use different toolchains in their own directories. Leave Elan in charge of picking the version. The article, its proofs and the exporter all use Lean 4.34.1. The other toolchain compiles the third checker and its metatheorem.

~~~sh
unzip -q Quintero-R24.3-validation.zip
(cd r24.3-validation && sha256sum -c SHA256SUMS)
head -1 r24.3-validation/release.sha256 | sha256sum -c -
unzip -q Quintero-R24.3.zip
(cd r24.3/lean && lake exe cache get)
bash r24.3-validation/build.sh r24.3 tools
bash r24.3-validation/check.sh r24.3 tools results
bash r24.3-validation/model.sh tools results
(cd results && sed -n '3p' ../r24.3-validation/release.sha256 | sha256sum -c -)
~~~

[build.sh](build.sh) pins [lean4export](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680), [con-ron](https://github.com/leanprover/con-ron/tree/204009c7a601a060ccbbfb5c823013f36bf48591) and [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25). [check.sh](check.sh) checks the pinned source manifest, rebuilds the library, runs the axiom tests, compares the target inventory, exports the proofs and checks them twice in Rust. It also checks the selected roots directly from the compiled modules. [model.sh](model.sh) uses the exact one-file invocation `con-leche -- r24.3.ndjson`. [Model.lean](Model.lean) checks the dependencies of [the corresponding model theorem](https://github.com/leanprover/con-leche/blob/2605918cd2ebcb897eb357b29d3a3b7f8298a31e/ConLeche/MainTheorem.lean#L47-L51).

Two builds, including a clean project build from the distributed ZIP using cached Mathlib, produced identical 705,561,540-byte exports. [release.sha256](release.sha256) records the hashes. The archive includes [the clean build log](report/build.log) and [the verification summary](report/summary.log). Machine-specific timing and worker counts may vary.

## Negative controls and limits

[negative.py](negative.py) copies the export of `Thresholds.Paper.extension_size` and replaces just the final proof term by its type. The original and the altered file are syntactically well formed. All three checkers accepted the original and rejected the alteration. The recorded failures were a type mismatch in [con-ron](report/wrong-ron.log) and [con-leche](report/wrong-leche.log) and a failed definitional equality in [Nanoda](report/wrong-nano.log). The altered object is never imported into the source project.

The [Lean reference](https://lean-lang.org/doc/reference/latest/External-Kernels/) describes the relationship among these implementations. Con-ron is a Rust port of con-leche. Their results are correlated. The [model theorem](report/model-proof.log) is conditional on a set-theoretic model and formalized execution assumptions. These checks provide evidence about the formal proofs. Human review still has to compare definitions and quantifiers with the intended mathematics, check the prose and evaluate priority.

AI assisted with the mathematics, formalization and preparation of the materials.
