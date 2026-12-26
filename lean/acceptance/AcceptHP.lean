module

import Solution

open IBWS

#print IBWS.HP44
#print IBWS.HPData
#print IBWS.PointInside
#print IBWS.hpWeights
#print IBWS.Oriented
#print IBWS.HasHyper
example : HP44 := theoremHP44
example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {θ : ℝ} {P : ℤ → Op H} {p m : Op H} {T : Op (Seq H)}
    (h : HPData θ P p m)
    (ht : ∀ (x : Seq H) (i : ℤ), T x (i-1) = hpWeights P i (x i)) :
    HasHyper T :=
  h.hyper (by simpa only [Oriented, sub_eq_add_neg] using ht)
#print axioms IBWS.theoremHP44
#print axioms IBWS.hp_matrix
#print axioms IBWS.HPData.hyper
#print axioms IBWS.hasHyper_unitary
