module

import Solution

open IBWS Filter
open scoped Topology

#print IBWS.StrongCriterion
#print IBWS.rootPower
#print IBWS.SOT
#print IBWS.Nonscalar
#print IBWS.HasHyper
#print IBWS.Oriented
#print IBWS.InBand
example : StrongCriterion := theoremStrong
example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (V : Op E) (n : ℕ → ℕ) (X : Op E)
    (hn : Tendsto n atTop atTop) (hl : SOT (fun j => rootPower V (n j)) X)
    (hns : ∀ z : ℂ, X ≠ z • (1 : Op E)) : HasHyper V :=
  theoremStrong E V n X hn hl hns
example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a b : ℝ} {W : ℤ → Op H} {T : Op (Seq H)} {X : Op H}
    (ha : 0 < a) (hw : ∀ i, InBand a b (W i)) (hc : ∀ i j, Commute (W i) (W j))
    (ht : Oriented 1 W T) (hl : ∀ v, Tendsto (fun i : ℤ => W i v) atTop (𝓝 (X v))) :
    ∃ Y : Op (Seq H), (∀ (f : Seq H) (i : ℤ), Y f i = X (f i)) ∧ SOT (rootPower T) Y :=
  right_root_limit ha hw hc ht hl
#print axioms IBWS.theoremStrong
#print axioms IBWS.oriented_hyper
#print axioms IBWS.shift_pos_hyper
#print axioms IBWS.shift_neg_hyper
#print axioms IBWS.root_on_single
#print axioms IBWS.full_root_limit
#print axioms IBWS.right_root_limit
