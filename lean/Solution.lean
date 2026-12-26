module

public import IBWS.RegistryShifts
public import IBWS.RegistryCriteria
public import IBWS.RegistryCurve
public import IBWS.Interpolated
public import IBWS.CurveSeparation
public import IBWS.PostEV
public import IBWS.StrongLimit
public import IBWS.FullShift
public import IBWS.HamidPearcy
public import IBWS.ConsequencesA
public import IBWS.ConstructionB
public import IBWS

@[expose] public section

/-! # Invertible bilateral shifts with transitive commutant -/

namespace IBWS

/-- Theorem A. No assumptions are imposed on a caller. -/
theorem theoremA : TheoremA :=
  ⟨Fibre, inferInstance, inferInstance, inferInstance, separable_fibre, infinite_fibre, witnessA⟩

/-- Theorem B. A different system of weights for every allowed scale. -/
theorem theoremB : TheoremB := by
  intro ε hε hε1
  exact ⟨Fibre, inferInstance, inferInstance, inferInstance, separable_fibre, infinite_fibre,
    witnessB hε hε1⟩

/-- Compact and finite-rank exclusions, and failure of both strong limits,
on the very same system as in Theorem A. -/
theorem theoremCompact : FurtherA := furtherA

/-- The strong-limit criterion, for arbitrary bounded operators. -/
theorem theoremStrong : StrongCriterion := strongCriterion

/-- The class with a left shift, both central identities and unitary equivalence. -/
theorem theoremHP44 : HP44 := hamidPearcy

/-- The analytic implication of §5.4, without assumptions on the zero set. -/
theorem theoremTruncation : Interp.PostEV := Interp.postEV

/-- The concrete interpolation shift, including unconditional transitivity. -/
theorem theoremInterpolation : Interp.Interpolated := Interp.interpolated

end IBWS
