module

import Solution

open IBWS

#print IBWS.FurtherA
#print IBWS.ProductsA
#print IBWS.FibreAlgebra
#print IBWS.NoFibreCompact
#print IBWS.NoCompact
example : FurtherA := theoremCompact
example {P A B : ℤ → FibreOp} {T R : ShiftOp} (h : SystemA P A B T R)
    (D : ShiftOp) (hD : IsCompactOperator D) (hc : D ∘L T = T ∘L D) : D = 0 :=
  noCompactA h D hD hc
#print axioms IBWS.theoremCompact
#print axioms IBWS.compression_bound
#print axioms IBWS.MidFamily.weak
#print axioms IBWS.noFibreCompact
#print axioms IBWS.noCompactA
#print axioms IBWS.fibre_finiteRank_zero
#print axioms IBWS.commutant_finiteRank_zero
#print axioms IBWS.diagonal
#print axioms IBWS.noStrongA
#print axioms IBWS.noStrongA_neg
