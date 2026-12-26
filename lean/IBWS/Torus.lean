module

public import IBWS.Curve
public import IBWS.Common
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

/-! # The continuous product model of the interpolation example -/

noncomputable section
open MeasureTheory Set
namespace IBWS.Interp

abbrev Y := ℕ → UnitAddCircle
def whole : TopologicalSpace.PositiveCompacts Y :=
  ⟨⟨univ, isCompact_univ⟩, by simp⟩

def ν : Measure Y := Measure.addHaarMeasure whole
instance : ν.IsAddHaarMeasure := by unfold ν; infer_instance
instance : IsProbabilityMeasure ν := ⟨Measure.addHaarMeasure_self (K₀ := whole)⟩

def digit (y : Y) (j : ℕ) : ℝ :=
  2 * ((AddCircle.equivIco (1:ℝ) 0 (y j)).val) - 1

theorem digit_bounded (y : Y) : Bounded (digit y) := by
  intro j
  obtain ⟨hl,hu⟩ := (AddCircle.equivIco (1:ℝ) 0 (y j)).property
  unfold digit
  rw [abs_le]
  constructor <;> linarith

theorem digit_measurable (j : ℕ) : Measurable (fun y : Y => digit y j) :=
  (measurable_const.mul (measurable_subtypeVal.comp
    ((AddCircle.measurableEquivIco 1 0).measurable.comp (measurable_pi_apply j)))).sub
    measurable_const

def weights (y : Y) : ℤ → ℝ := rho (amp (digit y)) d
def edge (i : ℤ) (y : Y) : ℝ := weights y (i+1) / weights y i

end IBWS.Interp
