# Formal proofs for smaller exponential thresholds

**Bernardo Quintero** · 19 December 2026 · [Article](../thresholds.pdf) · [Mathematical supplement](supplement.pdf) · [Spanish guide](LEEME.md)

Lean proves **Theorems 1–3 and 12, Lemmas 5, 6 and 8–11 and Corollaries 4 and 7** of the article, together with the numerical estimates described below. It proves the affine component bound and weighted finite-set bound in Lemma 6 over an algebraically closed field of any characteristic. The supplement explains the changes of argument. In particular the flag count holds in arbitrary characteristic under $q>2\ell$ and the error for $\ell\ge100$ can be reduced from $9.6\ell^{3/2}$ to $9.05\ell^{3/2}$. This strengthening applies to the flag count. The random intersection estimate holds for fields of size $q\ge5$, including fields of characteristic two and three.

## Reproduce the checks

Use [Lean](https://lean-lang.org/install/) with its toolchain manager and run these commands from this directory. The toolchain file selects Lean 4.34.1. The Lake manifest pins Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612` and records its dependencies. Initial dependency downloads need a network connection and several GB of disk space.

~~~sh
lake exe cache get
lake build
lake env lean Statements.lean
lake env lean -DautoImplicit=false -DwarningAsError=true Checks.lean
lake env lean -DautoImplicit=false -DwarningAsError=true FlagExamples.lean
lake env leanchecker --fresh -v Thresholds
~~~

The library builds with automatic implicit parameters disabled and warnings treated as errors. [Checks.lean](Checks.lean) checks the axiom reports for 501 library declarations and thirty-three examples and tests both sides of the rounding gap. A changed degree, a changed root, a wrong comparison direction and a missing endpoint are each rejected. Successful guards are silent. The allowed dependencies are `propext`, `Classical.choice` and `Quot.sound`. The development uses no proof placeholders, custom axioms or `native_decide`. [FlagExamples.lean](FlagExamples.lean) constructs nonempty families over the field of 32,768 elements at lengths 4 and 10,000 and checks the odd-dimensional exponent at length 101. It guards the dependencies of the two examples separately. The last command replays the declarations with the Lean kernel from a fresh environment, including imports. It takes longer than checking the guards and uses the same kernel implementation.

## Scope and entry points

Names below are in the namespace `Thresholds`. The root import is [Thresholds.lean](Thresholds.lean). [Statements.lean](Statements.lean) prints the principal statements in order. Start with these five files to inspect their quantifiers and definitions.

| Article | Formal statements |
| --- | --- |
| Theorems 1–3 | [PaperMain.lean](Thresholds/PaperMain.lean) gives the literal witnesses, the two forbidden orientations for graphs and the explicit piecewise integer threshold. |
| Corollary 4 | [PaperApplications.lean](Thresholds/PaperApplications.lean) gives uniform hosts, image counts, the clique maximum and both Ramsey numbers. The diagonal number is proved to be the least forcing order. |
| Lemmas 5–6 and Theorem 12 | [PaperGeometry.lean](Thresholds/PaperGeometry.lean) treats unions of zero sets of prime ideals, exact cone dimension and the minimal-prime condition over the algebraic closure. |
| Corollary 7 | [PaperPartite.lean](Thresholds/PaperPartite.lean) specifies the base and the injection of each part. |
| Lemmas 9–10 | [PaperFlags.lean](Thresholds/PaperFlags.lean) writes out the weighted forms, covers every positive length, and gives a single field-size cutoff for the probability and retained size. |

### Proofs and further results

| Article | Lean statement | What the proof establishes |
| --- | --- | --- |
| §§1, 3, Theorem 1 | [Sided.sided_array, Sided.sided_finite](Thresholds/SidedArray.lean), [Sided.sided_product, Sided.sided_uniform](Thresholds/SidedUniform.lean), [Sided.zarankiewicz_uniform](Thresholds/SidedNumber.lean) | All prescribed values for all ordered row lists, binary matrix with fixed row and column roles, and lower bound for the sided maximum |
| §3, Corollary 7 | [Sided.partite_local, Sided.partite_uniform](Thresholds/SidedLocalBounds.lean), [Sided.pinned_card](Thresholds/SidedPinned.lean) | Part-respecting embeddings of any given base, with one bound on the last-part degree of each transversal tuple |
| §7 and Supplement §21 | [App.counting_at, App.flexible_counting, App.pattern_bound, App.subcubic_level](Thresholds/FlexCounting.lean), [App.flex_room](Thresholds/FlexBudget.lean) | Arbitrary fixed edge budget with an adjusted threshold and the sufficient base for subcubic budgets |
| Supplement §22 | [App.cubic_counting, App.base_eight_counting](Thresholds/CubicCounting.lean), [App.cubic_room](Thresholds/CubicCost.lean), [App.fine_width](Thresholds/CubicWidth.lean) | Sufficient base $\Lambda\,2^{6\sqrt{6c}}$ with strict slack when $E/S^3\to c$, including $384e\le S^3$ and $t\ge8^S$ |
| Supplement §§37–40 | [Window.dense_bound](Thresholds/WindowDense.lean), [Window.low_bound](Thresholds/WindowSparse.lean), [Window.split_sharp, Window.upper](Thresholds/WindowUpper.lean), [Multi.middle_bound](Thresholds/WindowLink.lean), [Multi.matched_window](Thresholds/WindowTheorem.lean) | Leading coefficient throughout the transition for complete bipartite graphs and arbitrary fixed matched middle classes in uniform hypergraphs |
| Supplement §§34–36 | [Multi.transition_lower](Thresholds/MultiCentres.lean), [Multi.aut_eq](Thresholds/MultiAut.lean), [Multi.envelope](Thresholds/MultiEnvelope.lean), [Multi.critical, Multi.below](Thresholds/MultiTransition.lean) | Uniform lower bound from two constructions, a family of upper bounds at the first transition and the leading coefficient below it |
| Supplement §§31–33 | [Multi.sharp_count](Thresholds/MultiSharp.lean), [Multi.leading, Multi.logarithmic](Thresholds/MultiAsymptotic.lean), [Multi.fixed_factorial](Thresholds/MultiFixed.lean), [App.random_lower](Thresholds/AppRandom.lean) | Leading coefficients for growing $t$, the successive test at polynomial scales and the refined upper coefficient for fixed $t$ |
| Supplement §§29–30 | [App.prune](Thresholds/AppPrune.lean), [App.growing_palette, App.growing_lower](Thresholds/AppGrowing.lean), [Partite.counting_uniform](Thresholds/PartUniform.lean), [Multi.uniform_order](Thresholds/MultiUniform.lean) | No edge budget for a fixed counted pattern with a growing palette. Matching $t^{e/S}n^{v-e/S}$ orders for complete patterns of §25, uniformly from the partite threshold through $t=n$. |
| Supplement §§27–28 | [App.palette_lower](Thresholds/AppPalette.lean), [Partite.partite_counting](Thresholds/PartCount.lean), [Multi.partite_order](Thresholds/PartOrder.lean) | Counting any fixed partite pattern with at most $S^2$ edges in the main range. Matching orders at the class-size threshold for the complete patterns of §25. |
| §7 and Supplement §§25–26 | [Multi.moment](Thresholds/MultiMoment.lean), [Multi.inductive_bound](Thresholds/MultiInduction.lean), [Multi.box_order, Multi.matched_order](Thresholds/MultiOrder.lean) | Matching orders for complete multipartite patterns, including the equality case and the more general successive inequalities |
| §7 and Supplement §§23–24 | [Partite.tensor](Thresholds/PartTensor.lean), [Partite.part_possible](Thresholds/PartMain.lean), [Partite.excludes](Thresholds/PartExclude.lean), [Partite.smaller, Partite.complete_lower](Thresholds/PartBounds.lean), [Partite.level_rate](Thresholds/PartLimit.lean) | Unrestricted embeddings, one retained label set in every part, multiplier $h$ and interpolation as the largest colour class varies |
| Supplement §§19–20 | [Sided.local_lemma](Thresholds/LocalLemma.lean), [Sided.local_array](Thresholds/LocalArray.lean), [Sided.local_uniform](Thresholds/LocalDensity.lean), [Sided.local_z](Thresholds/SidedLocalBounds.lean) | Lists with few completions through a row, arbitrary row weights and the range $m^{s-1}\le n^{as}$ for matrices |
| §§1, 7, Theorem 2 | [Colour.ordinary_product, Colour.ordinary_uniform, Colour.ordinary_sharp, Colour.ordinary_4571](Thresholds/Ordinary.lean), [Colour.kst_graph, Sided.kst](Thresholds/KST.lean) | Uniform lower bound with Mathlib's extremal number, fixed-parameter exponent and matching upper bound |
| §§1, 6, Theorem 3 | [Colour.simultaneous_colouring, Colour.main_vertices](Thresholds/ColourTheorem.lean), [Colour.level_upper, Colour.level_lower](Thresholds/ColourLevel.lean) | One field size cutoff for all list lengths, the size error $2/\sqrt q$, explicit threshold and exponential bound |
| §6, Theorem 3 | [Colour.ambient](Thresholds/ColourAmbient.lean), [Colour.main_probability](Thresholds/ColourMain.lean), [Colour.fallback_probability](Thresholds/ColourFallback.lean), [Colour.random_small_finite](Thresholds/ColourRandom.lean) | Conditional failure on all eligible subsets, bounded exceptional list sizes, and small alphabets |
| §§3, 7 | [prime_near](Thresholds/PrimeNear.lean), [prime_above](Thresholds/SidedUniform.lean) | Primes in proportional intervals, with a cutoff independent of the changing extremal parameters |
| §2, Lemma 5 | [Quad.quadratic_rank_of_krullDim](Thresholds/QuadBasis.lean), [Quad.jet_rank](Thresholds/Jets.lean) | Quadratic rank from prime vanishing ideals and Krull dimension over an infinite field |
| §2 | [terminal_product_bound](Thresholds/Terminal.lean) | Definition by the least admissible degree, Vandermonde estimate, terminal product and logarithm |
| §7, Corollary 4(1) | [App.extremal_lower, App.diagonal_lower](Thresholds/AppExtremal.lean), [App.excludes_cone, App.ramsey_excludes](Thresholds/AppCone.lean), [App.ramsey_upper](Thresholds/AppRamsey.lean) | Grouped colours, exclusion of all bases, lower bounds with leading constants, matching exponent for diagonal graph Ramsey numbers |
| §7, Corollary 4(2) | [App.copies_equiv](Thresholds/AppCopies.lean), [App.many_injections](Thresholds/AppPaint.lean), [App.counting_lower](Thresholds/AppCounting.lean), [App.clique_order](Thresholds/AppCliqueBounds.lean) | Actual images, averaging over linear functionals and both bounds for cliques up to $s+1$ |
| §8, Corollary 4(3) | [Off.ramsey_order, Off.below_number](Thresholds/OffRamsey.lean), [Off.witness_iff](Thresholds/OffColouring.lean) | The least forcing order with $K+1$ colours and both constant-factor bounds for $K\ge3$, $s\ge2$ |
| Supplement §§16–17 | [Off.controlled_graph](Thresholds/OffFinite.lean), [Off.moment_bound](Thresholds/OffMoment.lean), [Off.container_count](Thresholds/OffContainer.lean), [Off.lower](Thresholds/OffLower.lean) | Sixteenth moment on a fixed vertex set, greedy encoding and relabelling of three copies, interpolation at all large clique sizes |
| Supplement §18 | [Hard.local_bound](Thresholds/HardLocal.lean), [Hard.independence_bound, Hard.upper](Thresholds/HardBound.lean) | Hard-core weights and an explicit lower bound for the independence number under a hereditary edge bound |
| Supplement §15 | [App.budget_lower, App.budget_limit](Thresholds/AppBudget.lean), [App.four_squares, App.large_cliques, App.graph_budget_limit](Thresholds/AppConsequences.lean) | At the same threshold every fixed pattern with $e\le4S^2$ is covered. For graphs the full allowance divided by $s^2$ tends to $143/16$. The lower bound includes cliques up to $2s$. |
| §2, Lemma 6 | [Bezout.affine_bezout](Thresholds/Bezout.lean), [Bezout.weighted_bezout](Thresholds/BezoutWeighted.lean), [Geo.cut_width](Thresholds/CutWidth.lean) | Number of minimal primes, distinct solutions when finite, weighted substitution and the resulting inequality for the three polynomial spaces |
| §2, Lemma 6 | [Geo.stage_components](Thresholds/CutComponents.lean), [Geo.trace_many, Geo.finite_failure](Thresholds/CutTrace.lean), [Geo.extra_slices](Thresholds/CoordSlices.lean) | Prefix bounds, sequential incidences conditional on the per-component estimates, and homogeneous slices of a cone |
| §2, Lemma 6 | [Geo.aux_failure](Thresholds/AuxChance.lean), [Geo.leading_failure](Thresholds/LeadUnion.lean) | Bilinear cuts, cubic and quadratic ranks and the union over rational subspaces |
| §2, Lemma 6 | [Geo.filtered_finite](Thresholds/FilteredFinite.lean), [Geo.fibre_projection](Thresholds/FibreProjection.lean), [Geo.prefix_indep](Thresholds/FibreSteps.lean) | Weighted reduction, finite modules, independent coordinates before the next cut |
| §2, Lemma 6 | [Geo.random_intersection](Thresholds/CutFailure.lean), [Geo.intersection, Geo.locus_width, Geo.excess_probability](Thresholds/Intersection.lean) | Probability of an infinite geometric zero set, bound on geometric points when finite, and probability of exceeding that bound on rational points |
| §2 | [weighted_degree_ratio, containment_rank, cut_absorption, leading_cut_failure, cut_failure](Thresholds/Cuts.lean) | Arithmetic of the intersection argument and combination of the input component bounds |
| §§3, 5, 6 | [sided_width_bound, construction_sizes, construction_count_bound, construction_union, ordinary_width_bound](Thresholds/Bounds.lean) | Parameter conditions, uniform sum, ambient union bound and the constants 40 and 84 |
| §4, Lemma 8 | [compression, compression_algebra](Thresholds/Compression.lean) | One finite list for all pairs, both inclusions and both codimensions, including equal factors |
| §4, Lemma 9 | [Flag.flag_count, Flag.flag_long](Thresholds/FlagCount.lean) | Count of the actual pairs of subspaces for each dimension triple, including the two error regimes |
| §5 | [circuit_bound](Thresholds/Circuit.lean), [count_uniform](Thresholds/Counting.lean), [uniform_length_bound](Thresholds/Uniform.lean) | The unshortened exponent, the sum over dimension triples and all lengths, and the uniform bound on every finite truncation |
| §5, Lemma 10 | [Clean.clean, Clean.clean_short, Clean.clean_success, Clean.clean_decay](Thresholds/Clean.lean) | Independent uniform formal polynomials, expectation of minimal dependencies, deletion and a finite probability bound |
| §6, Lemma 11 | [symmetric_polynomial_uniform, symmetric_event_count](Thresholds/Symmetric.lean) | Evaluation identity, affine image, codimension and equal fibres for overlapping edges, plus a fixed-event comparison |
| §6 | [ordinary_divisible and four comparisons](Thresholds/Exact.lean), [ordinary_width_lower, ordinary_overlap](Thresholds/Overlap.lean) | Integrality, the exact ranges including the infinite tails and the comparison with the full polynomial construction |
| §§1, 8 | [graphScaleBase_digits](Thresholds/Scale.lean), [displayed bounds and ramsey_eta](Thresholds/Comparisons.lean) | Enclosure of the base, exact crossings at 4676 and 7383, and the numerical Ramsey inequality |
| §9, Theorem 12 | [local_product_barrier](Thresholds/LocalBarrier.lean), [geometric_iff_minimal](Thresholds/IsolationCriterion.lean), [Examples.concrete](Thresholds/Witness.lean) | Weighted degree obstruction, geometric isolation over the algebraic closure and an instance with $q=2,s=4,N=b=25$ |

**Boundary of the formalization.** All numbered theorems, lemmas and corollaries are covered. The order estimate in Section 7 follows from factorial moments. Section 31 of the supplement gives a refined leading upper coefficient under the hypotheses of [Ma, Yuan and Zhang, Lemma 3.1](https://arxiv.org/pdf/1612.01363#page=8) with $t>a$. Theorem 12 concerns a class of local certificates. Its product bound does not lower-bound the true extremal threshold.

The proof of the prime number theorem uses five files adapted from [Prime Number Theorem and More](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), organized by Alex Kontorovich and Terence Tao. [Source notes](PNT/README.md), [citation](PNT/CITATION.cff) and [Apache 2.0 license](PNT/LICENSE) are included. This argument gives existence of a cutoff for each positive relative error.

Corollary 4(1) supplies explicit existence statements for the extremal and diagonal Ramsey lower bounds. Both Ramsey results also give bounds for the least order forcing a copy. A colouring with $q$ colours takes values in a palette of size $q$. Corollary 7 chooses a host for the prescribed partite base.

## Tests of the statements

`Verification.window_graph` treats every $1\le b<s<a$ for graphs. `Verification.window_repeated` takes two middle classes of size four. `Verification.window_three` gives the lower witness and matching upper bound with the explicit divisor 12 and exponent $1/3$ for the three-part example of Section 37. `Verification.critical_three`, `Verification.critical_symmetry` and `Verification.below_three` check the earlier bounds and the automorphism count.

`Verification.logarithmic_balanced` tests the logarithmic range. `Verification.power_range` requires the extended test at exponent $1/3$. `Verification.fixed_boundary` uses a pair of equal sizes at the boundary.

`Verification.uniform_balanced` and `Verification.uniform_unmatched` check the two examples with variable $t$, including both powers of $t$.

`Verification.balanced_three` proves the exponent $2m$ for all $m\ge2$ in the balanced three-part case. `Verification.repeated_coordinate` tests a rank-deficient linear map with two identical outputs.

`Verification.matching_endpoint` tests three classes of size two. `Verification.unmatched` checks that the count for sizes $2,4,3$ against $2,6,t$ has exponent seven at the sufficient threshold.

`Verification.square_classes` checks the largest colour class for the four-cycle. `Verification.square_cone` applies the unrestricted bound to this base and every multiplier $h$.

`Verification.zero_cubic` checks the base at $c=0$. `Verification.cubic_graphs` takes $e=\lfloor S^3/384\rfloor$ and $t=8^S$ for ordinary graphs.

`Verification.enlarged_parts` applies the local bound to a square with two host parts of size $n^2$ and a last part of size $n$. `Verification.square_many_rows` tests the matrix bound with $s=2$ and $m=n^2$.

Theorem 3 holds for all sufficiently large prime powers. The test `Verification.even_order` gives success probability at least $55/64$ in Lemma 10 over the field of order $65536$ for $32\le S\le32767$. The test `Verification.one_colour` verifies that when the clique colour is the only colour present in the palette, the Ramsey number is exactly the clique order. `Verification.first_off_diagonal` specializes the result to $K=3$, $s=2$, $t=1025$.

`Verification.empty_image` and `Verification.isolated_vertex` check the conventions for copies. `Verification.first_budget` checks that $L_2(2)=1024$ and $E(2,2)=20$.

The tests `Verification.sided_orientation` and `Verification.ordinary_edges` distinguish the two matrix orientations and check the ordinary extremal number on two vertices. In particular $z(2,1;1,2)=2$ and $z(2,1;2,1)=1$. The sided theorem uses `Sided.z` because Mathlib's `SimpleGraph.zarankiewicz` rules out both orientations.

In [Checks.lean](Checks.lean), `Verification.repeated_coordinates` proves a rank bound for subspaces with repeated coordinates, including diagonal subspaces that contain none of the standard basis vectors. `Verification.positive_probability` proves that for $q=65537$, each $32\le S\le32768$ and $d\ge2$, the probability of the conclusion of Lemma 10 with relative size error at most $2/\sqrt q$ exceeds $55/64$. The general failure bound is $36/\sqrt q$, uniform for prime powers $q>2S$ and $S\ge32$. It can be vacuous for small $q$.

The example `Verification.sharp_width` checks a finite system attaining the deterministic bound in characteristic two. It works over the algebraic closure and proves the cardinality separately using fifth roots of unity. It tests the inequality without imposing the asymptotic parameters of the random construction.

`Verification.field_failure` checks the entire probability estimate for $q=65536$, $S=B=N=2$, $P=R=0$ and $T=8$. The probability of more than 939,524,096 rational points is less than $10^{-24}$.

## The interval data

[Exact.lean](Thresholds/Exact.lean) proves all four comparisons for every integer $s\ge2$. [CrossoverData.lean](Thresholds/CrossoverData.lean) supplies short lists of integers. [BlockProduct.lean](Thresholds/BlockProduct.lean) and [CrossoverProof.lean](Thresholds/CrossoverProof.lean) justify the checker. The kernel evaluates the tests using `decide +kernel`. The code checks the roots, the minimal degrees, the endpoints, the inequalities and interval coverage. The remaining infinite ranges use analytic inequalities.

Python is optional. To reproduce the 75 interval certificates for the main comparisons and six for the overlap, run `python3 -B -O crossover.py`. It imports the accompanying `../finite.py` and compares the regenerated lists byte for byte in memory. The article's Python checks are retained as a second implementation.

To rebuild the supplement from this directory, run the following commands using pdfLaTeX.

~~~sh
mkdir -p build
export SOURCE_DATE_EPOCH=1797638400
for pass in 1 2 3
do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=build supplement.tex
done
~~~

AI assisted the mathematical work, formalization and writing.

