module

import Solution

#print IBWS.TheoremA
#print IBWS.TwoPointExample
#print IBWS.TrivialHyperlat
#check IBWS.theoremA
example : IBWS.TheoremA := IBWS.theoremA
#print axioms IBWS.theoremA
#print IBWS.SystemA
#print IBWS.TwoPointData
#print IBWS.Separates
#print IBWS.Transitive
#print IBWS.orbit
example : ∃ (P A B : ℤ → IBWS.FibreOp) (T R : IBWS.ShiftOp),
    IBWS.SystemA P A B T R := IBWS.theoremA_full
#print axioms IBWS.theoremA_full
#print axioms IBWS.trivialHyperlat_iff_transitive
#print axioms IBWS.trivialHyperlat_iff_separates
#print axioms IBWS.uniqueA
#print axioms IBWS.overlap
#print axioms IBWS.localized
#print axioms IBWS.separatesA
