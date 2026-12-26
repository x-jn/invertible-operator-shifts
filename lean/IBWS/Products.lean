module

public import IBWS.FibreSpec
public import IBWS.ConstructionA

@[expose] public section

/-! # Products of the two-point weights

For each integer coordinate separately, the two diagonal multipliers are
bounded. Their bounds may grow with the coordinate.
-/

noncomputable section
open MeasureTheory
namespace IBWS

theorem diagonalA_pos (i : ℤ) (x : X) : 0 < diagonalA i x := by
  unfold diagonalA
  positivity

theorem diagonalA_measurable (i : ℤ) : Measurable (diagonalA i) :=
  (measurable_of_countable (fun n : ℤ => (256 : ℝ) ^ (n-i))).comp (measurable_hA i)

theorem diagonalA_bounds (i : ℤ) (x : X) :
    |diagonalA i x| ≤ (256 : ℝ)^(2*|i|) ∧ |(diagonalA i x)⁻¹| ≤ (256 : ℝ)^(2*|i|) := by
  have hp := hA_lip x i 0
  have hn := hA_lip x 0 i
  simp only [hA_zero, sub_zero, zero_sub, abs_neg] at hp hn
  have hi := le_abs_self i
  have hi' := neg_le_abs i
  rw [abs_inv, abs_of_pos (diagonalA_pos i x), diagonalA, ← zpow_neg]
  constructor <;> exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- At one step the ratio of the two scalar products is the actual weight. -/
theorem diagonalA_succ (i : ℤ) (x : X) :
    diagonalA (i+1) x = aA i x * diagonalA i x := by
  have h : (256 : ℝ) ≠ 0 := by norm_num
  rw [aA_eq, diagonalA, diagonalA, ← zpow_neg_one, ← zpow_add₀ h, ← zpow_add₀ h]
  congr 1
  omega

/-- Simultaneous two-sided product and inverse product families on the fibre. -/
theorem productsA : ∃ W V, ProductsA W V := by
  choose W _ hW using fun i : ℤ =>
    exists_mult (μ := μX) (diagonalA i) ((256 : ℝ)^(2*|i|))
      (diagonalA_measurable i) (by positivity) (fun x => (diagonalA_bounds i x).1)
  choose V _ hV using fun i : ℤ =>
    exists_mult (μ := μX) (fun x => (diagonalA i x)⁻¹) ((256 : ℝ)^(2*|i|))
      (diagonalA_measurable i).inv (by positivity) (fun x => (diagonalA_bounds i x).2)
  have hwv (i : ℤ) : W i ∘L V i = 1 := by
    apply mult_ext (mult_comp (hW i) (hV i))
    intro v
    filter_upwards with x
    simp [(diagonalA_pos i x).ne']
  refine ⟨W, V, hW, hV, ?_, ?_, hwv,
    fun i => (mult_comm (hV i) (hW i)).trans (hwv i)⟩
  · apply mult_ext (hW 0)
    intro v
    filter_upwards with x
    simp [diagonalA]
  · apply mult_ext (hV 0)
    intro v
    filter_upwards with x
    simp [diagonalA]

variable {P A B W V : ℤ → FibreOp} {T R : ShiftOp}

/-- These are the products of the very same weights used in Theorem A. -/
theorem ProductsA.succ (h : ProductsA W V) (hs : SystemA P A B T R) (i : ℤ) :
    W (i+1) = A i ∘L W i := by
  have he : diagonalA (i+1) = fun x => aA i x * diagonalA i x :=
    funext (diagonalA_succ i)
  apply mult_ext (h.mulW (i+1))
  rw [he]
  exact mult_comp (hs.mult i) (h.mulW i)

end IBWS
