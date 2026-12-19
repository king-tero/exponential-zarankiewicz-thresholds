import Thresholds

/-! Entry points in article order. Use “go to definition” for the definitions
and proofs, or run “lake env lean Statements.lean” to display the statements. -/

set_option autoImplicit false
set_option warningAsError true
open Thresholds

-- Theorems 1–3 and the degree products
#check Paper.matrix
#check Paper.sided_product
#check Sided.zarankiewicz_uniform
#check Paper.ordinary
#check Colour.ordinary_sharp
#check Colour.ordinary_4571
#print Paper.base
#print Paper.productBound
#check Paper.terminal
#check Paper.graph_level
#check Paper.colouring
#check Colour.simultaneous_colouring

-- Corollary 4
#check Paper.extremal
#print Paper.forces
#check Paper.diagonal_least
#check Paper.diagonal
#check Paper.copies
#print Paper.cliqueMaximum
#check Paper.clique_order
#check Paper.off_diagonal

-- Lemmas 5 and 6
#check Paper.rank_union
#check Paper.good_iff_exact
#check Paper.aux_thesis
#check Paper.intersection_exact

-- Corollary 7
#check Paper.partite

-- Lemmas 8–11
#check compression_algebra
#check Paper.flag_count
#check Clean.clean
#check Clean.clean_decay
#check Paper.clean_uniform
#check symmetric_polynomial_uniform

-- Theorem 12
#check Paper.barrier_literal

-- Comparisons of the actual degree products
#check balanced_below_factorial
#check balanced_below_three
#check ordinary_below_factorial
#check ordinary_below_nine
#check ordinary_overlap

