module

public import IBWS.Torus
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.PSeries

@[expose] public section

/-! # A summable exceptional set for the coordinate translations

Each coordinate has normalized Haar law. The upper arc of length δ is the
only place where adding δ can wrap the chosen representative around zero.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace IBWS.Interp

theorem torus_marginal (j : ℕ) :
    MeasurePreserving (fun y : Y => y j) ν (volume : Measure UnitAddCircle) := by
  let p : Y →+ UnitAddCircle :=
    { toFun := fun y => y j
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact AddMonoidHom.measurePreserving (f := p) (continuous_apply j)
    (fun x => ⟨fun _ => x, rfl⟩) (by simp [UnitAddCircle])

private def upperArc (j : ℕ) : Set UnitAddCircle :=
  {u | 1 - delta j ≤ (AddCircle.equivIco (1:ℝ) 0 u).val}

private theorem upperArc_measurable (j : ℕ) : MeasurableSet (upperArc j) :=
  measurableSet_le measurable_const
    (measurable_subtypeVal.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable)

private theorem upperArc_le (j : ℕ) :
    ν ((fun y : Y => y j) ⁻¹' upperArc j) ≤ ENNReal.ofReal (delta j) := by
  rw [(torus_marginal j).measure_preimage (upperArc_measurable j).nullMeasurableSet,
    AddCircle.add_projection_respects_measure 1 0 (upperArc_measurable j)]
  have hd : 0 ≤ delta j := by unfold delta; positivity
  refine le_trans (b := volume (Icc (1 - delta j) 1)) (measure_mono ?_) ?_
  · rintro x ⟨hx,h₁,h₂⟩
    refine ⟨?_, by linarith⟩
    rcases h₂.eq_or_lt with he | h
    · linarith
    change 1 - delta j ≤ (AddCircle.equivIco (1:ℝ) 0 (x : UnitAddCircle)).val at hx
    rw [AddCircle.equivIco_coe_eq ⟨h₁.le,h⟩] at hx
    exact hx
  · rw [Real.volume_Icc, sub_sub_cancel]

private theorem delta_summable : Summable delta := by
  have h := (summable_nat_add_iff 2).mpr
    (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2))
  unfold delta
  simpa [one_div] using h

theorem torus_tail : ∀ᵐ y ∂ν, ∀ᶠ j : ℕ in atTop,
    digit ((fun k => (delta k : UnitAddCircle)) + y) j = digit y j + 2*delta j := by
  have h := ae_eventually_notMem (μ := ν)
    (s := fun j => (fun y : Y => y j) ⁻¹' upperArc j)
    (ne_top_of_le_ne_top delta_summable.tsum_ofReal_ne_top (tsum_le_tsum (fun j => upperArc_le j)))
  filter_upwards [h] with y hy
  filter_upwards [hy] with j hj
  let u := (AddCircle.equivIco (1 : ℝ) 0 (y j)).val
  have hu : u < 1 - delta j := lt_of_not_ge hj
  have hv : 0 ≤ u := (AddCircle.equivIco (1:ℝ) 0 (y j)).property.1
  have hd : 0 ≤ delta j := by unfold delta; positivity
  have hi : delta j + u ∈ Ico 0 (0 + (1 : ℝ)) := ⟨by linarith, by linarith⟩
  have he : ((delta j + u : ℝ) : UnitAddCircle) = (delta j : UnitAddCircle) + y j := by
    rw [AddCircle.coe_add]
    exact congrArg ((delta j : UnitAddCircle) + ·) AddCircle.coe_equivIco
  change 2 * (AddCircle.equivIco (1 : ℝ) 0 ((delta j : UnitAddCircle) + y j)).val - 1 =
    2 * u - 1 + 2 * delta j
  rw [← he, AddCircle.equivIco_coe_eq hi]
  dsimp only
  ring

end IBWS.Interp
