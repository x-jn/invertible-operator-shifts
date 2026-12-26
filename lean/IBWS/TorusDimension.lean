module

public import IBWS.Torus
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section

/-! # Dimension of the continuous product fibre -/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace IBWS.Interp

theorem torus_separable : TopologicalSpace.SeparableSpace (H₂ ν) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have : MeasurableSpace.CountablyGenerated Y := inferInstance
  have : IsSeparable ν := inferInstance
  have : SecondCountableTopology (H₂ ν) := Lp.SecondCountableTopology
  infer_instance

/-- The norms of the first n coordinates are independent continuous functions.
Each can be tested on a point with only one nonzero coordinate. -/
private def cylinders (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] C(Y, ℂ) where
  toFun f := ⟨fun x => ∑ j : Fin n, f j * (‖x j.val‖ : ℂ), by fun_prop⟩
  map_add' f g := by
    ext x
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    ext x
    simp [mul_assoc, Finset.mul_sum]

private theorem eval_single (n : ℕ) (f : Fin n → ℂ) (i : Fin n) (z : UnitAddCircle) :
    cylinders n f (Pi.single i.val z) = f i * (‖z‖ : ℂ) := by
  change (∑ j : Fin n, f j * (‖(Pi.single i.val z : Y) j.val‖ : ℂ)) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne (mt Fin.ext hji)]
  · simp

private theorem cylinders_injective (n : ℕ) : Function.Injective (cylinders n) := by
  intro f g h
  obtain ⟨z, hz⟩ := exists_ne (0 : UnitAddCircle)
  funext i
  have he := DFunLike.congr_fun h (Pi.single i.val z)
  rw [eval_single, eval_single] at he
  exact mul_right_cancel₀ (by simpa using hz) he

/-- The Haar probability has full support, so the same independent families
survive passage to equivalence classes in the Hilbert space. -/
theorem torus_infinite : ¬ FiniteDimensional ℂ (H₂ ν) := by
  intro h
  let k := Module.finrank ℂ (H₂ ν)
  let j : C(Y, ℂ) →L[ℂ] H₂ ν := ContinuousMap.toLp 2 ν ℂ
  have hj : Function.Injective j := ContinuousMap.toLp_injective ν
  have hdim : Module.finrank ℂ (Fin (k+1) → ℂ) ≤ k :=
    LinearMap.finrank_le_finrank_of_injective (f := j.toLinearMap.comp (cylinders (k+1)))
      (hj.comp (cylinders_injective (k+1)))
  rw [Module.finrank_pi, Fintype.card_fin] at hdim
  exact (Nat.lt_succ_self k).not_ge hdim

end IBWS.Interp
