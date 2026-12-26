module

import Solution

open IBWS IBWS.Interp
#print IBWS.Interp.PostEV
#print IBWS.Interp.Regular
#print IBWS.Interp.Front
#print IBWS.Interp.d
#print IBWS.Interp.Rapid
#print IBWS.Interp.Major
#print IBWS.Interp.Annihilates
example : PostEV := theoremTruncation
example (a : ℕ → ℝ) (F : ℤ → ℂ) (h : ℕ → ℂ)
    (ha : Regular a) (hf : Front F) (hr : Rapid a F) (hn : ∃ j, h j ≠ 0)
    (hm : ∃ C, Major a h C) (hz : Annihilates h F) (k : ℤ) : F k = 0 :=
  theoremTruncation a F h ha hf hr hn hm hz k
#print axioms IBWS.theoremTruncation
#print axioms IBWS.Interp.tail_cut
#print axioms IBWS.Interp.Major.good
#print axioms IBWS.disk_division
#print axioms IBWS.Interp.extract
