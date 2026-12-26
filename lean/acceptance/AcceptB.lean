module

import Solution

#print IBWS.TheoremB
#print IBWS.NearIdExample
#print IBWS.StronglyStable
#print IBWS.LogGrowth
#print IBWS.SystemB
example : IBWS.TheoremB := IBWS.theoremB
example {ε : ℝ} (h : 0 < ε) (h₁ : ε ≤ 1) : IBWS.NearIdExample ε IBWS.Fibre :=
  IBWS.witnessB h h₁
#print axioms IBWS.theoremB
#print axioms IBWS.modelB
#print axioms IBWS.SystemB.log_eq
#print axioms IBWS.SystemB.bounds
#print axioms IBWS.spectrum_shift
#print axioms IBWS.stable_pair
#print axioms IBWS.uniqueB
