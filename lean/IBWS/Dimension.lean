module

public import IBWS.Measure
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section

/-! Separability and dimensions of the fibre used in both examples. -/
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace IBWS

abbrev Fibre := H₂ μX
abbrev Space := Seq Fibre

/-- Countable generation of the product Borel structure gives separability of L². -/
theorem separable_fibre : TopologicalSpace.SeparableSpace (H₂ μX) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  infer_instance

/-- Every function on a single alphabet gives a continuous cylinder function. -/
private def cylinder (k : ℕ) : (ZMod (q k) → ℂ) →ₗ[ℂ] C(X, ℂ) where
  toFun f := ⟨fun x => f (x k), (continuous_of_discreteTopology (f := f)).comp
    (continuous_apply k)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem cylinder_injective (k : ℕ) : Function.Injective (cylinder k) := by
  intro f g h
  funext a
  obtain ⟨x, rfl⟩ := Function.surjective_eval (β := fun i => ZMod (q i)) k a
  exact DFunLike.congr_fun h x

/-- Full support keeps every cylinder space injective in L². Their dimensions
grow without bound, since the alphabet in the kth coordinate has size 2^(k+1). -/
theorem infinite_fibre : ¬ FiniteDimensional ℂ (H₂ μX) := by
  intro h
  let k := Module.finrank ℂ (H₂ μX)
  let j : C(X, ℂ) →L[ℂ] H₂ μX := ContinuousMap.toLp 2 μX ℂ
  have hj : Function.Injective j := ContinuousMap.toLp_injective μX
  have hdim : Module.finrank ℂ (ZMod (q k) → ℂ) ≤ k :=
    LinearMap.finrank_le_finrank_of_injective (f := j.toLinearMap.comp (cylinder k))
      (hj.comp (cylinder_injective k))
  rw [Module.finrank_pi, ZMod.card] at hdim
  exact (Nat.lt_succ_self k |>.trans (Nat.lt_two_pow_self (n := k + 1))).not_ge hdim

end IBWS
