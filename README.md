# Smaller exponential thresholds for Zarankiewicz, Turán and multicolour Ramsey numbers

**Bernardo Quintero** · 19 December 2026

[![Verify proofs and checks](https://github.com/king-tero/exponential-zarankiewicz-thresholds/actions/workflows/verify.yml/badge.svg)](https://github.com/king-tero/exponential-zarankiewicz-thresholds/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25502630.svg)](https://doi.org/10.5281/zenodo.25502630)

**DOI:** [`10.5281/zenodo.25502630`](https://doi.org/10.5281/zenodo.25502630) · **certXiv:** [certxiv:2612.00154](https://certxiv.org/abs/certxiv:2612.00154) · **AIRR:** [`ARR-2026-7HMACE4EYZ8CK9DM`](https://airr.science/papers/ARR-2026-7HMACE4EYZ8CK9DM/) · **Author:** Bernardo Quintero ([ORCID: 0009-0001-4667-150X](https://orcid.org/0009-0001-4667-150X))

[Paper](thresholds.pdf) · [LaTeX source](thresholds.tex) · [Integer comparisons](finite.py) · [Algebraic checks](verify24.py)

[Lean proofs](lean/README.md) · [Mathematical supplement](lean/supplement.pdf) · [External kernel validation](validation/README.md)

## Results

How large must the forbidden part of size $t$ be to attain the Kővári–Sós–Turán power? The paper gives two sufficient bounds for $s\ge 2$, with errors tending to zero uniformly as $n^{1/s}\to\infty$.

* With prescribed sides, for $a\ge1$, $1\le m\le n^a$ and $t>2^{s+40\sqrt{as}}$, we have $z(m,n;s,t)\ge (1-o(1))mn^{1-1/s}$.
* For ordinary graphs, $t>\Lambda^s2^{84\sqrt{s}}$ gives $\mathrm{ex}(n,K_{s,t})\ge(1/2-o(1))n^{2-1/s}$, where $\Lambda=4(135/16)^{1/16}=4.57033835\ldots$.

The leading exponential bases improve on [Bukh's bounds](https://arxiv.org/abs/2107.04167) for sufficiently large $s$ at balance. The paper also treats colouring and counting problems studied by [Chen, Liu, Yang and Ye](https://arxiv.org/abs/2510.07997v3). The diagonal problem for $K_{4,4}$ remains open. The obstruction in Theorem 12 applies to a particular class of weighted degree certificates.

## Formal verification

All twelve numbered results have proofs in Lean 4. The [statement index](lean/Statements.lean) prints the main declarations in article order. For example, [Theorems 1–3](lean/Thresholds/PaperMain.lean) expose the two different forbidden patterns, the order of all uniform quantifiers and the exact degree product. The [supplement](lean/supplement.pdf) gives alternative arguments where the formal proofs differ from the paper. Its last section explains the translation of definitions. The Python programs are optional numerical checks.

## Finite thresholds

The degree products of Sections 3 and 6 give sharper sufficient bounds. The table compares these products with the factorial and the pure exponential terms. The actual minimum sufficient $t$ is unknown.

| Product at balance | Below $(s-1)!$ | Below the reference power |
| --- | --- | --- |
| Prescribed sides | $s\ge51$ | $s\ge1318$ for $3^s$ |
| Ordinary graphs | $s\ge252$ | $4649\le s\le4656$ or $s\ge4659$ for $9^s$ |

Rounding reverses the ordinary comparison at $4657$ and $4658$. The simpler bounds displayed in Theorems 1 and 2 cross $3^s$ and $9^s$ at $4676$ and $7383$, respectively. The paper explains the scale of the lower-order terms.

## Reproduction

Use Python 3.8 or later with the standard library. Run the following commands in the extracted directory. On macOS replace the first line with `shasum -a 256 -c SHA256SUMS`.

~~~sh
sha256sum -c SHA256SUMS
python3 -B -O verify24.py
python3 -B -O finite.py
~~~

Compare the output with [verify24.log](verify24.log) and [finite.log](finite.log). The algebraic checks include a separate sweep at the least admissible $L_0$ and an exact rational bound for the sum in Lemma 10. For the crossover calculations, `finite.py` uses integer arithmetic and bisection. On each branch it normalises both sequences by $2^s$ or $4^s$ and uses monotonicity to decide whole intervals from endpoint bounds. It handles the change of formula at $s=32$ separately. The analytic estimates in Section 1 cover the infinite tails.

To rebuild the paper, use pdfLaTeX with the packages listed in the preamble. The bibliography is included in the source. The following commands keep the distributed PDF intact.

~~~sh
mkdir -p build
export SOURCE_DATE_EPOCH=1797638400
for pass in 1 2 3
do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=build thresholds.tex
done
~~~

## Research disclosure

AI was used extensively for mathematical exploration, proof development, literature searches, critical review, formalization, computation and writing. The mathematical proofs do not depend on the Python checks.
