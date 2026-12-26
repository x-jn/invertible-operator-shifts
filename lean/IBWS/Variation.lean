module

public import IBWS.EdgesB

@[expose] public section

/-! # Variation of the second potential on intervals

At opposite radii the signed parts cancel exactly. An interval containing
the origin lies in the corresponding symmetric interval. On either half-line
one can remove the endpoint farthest from the origin and induct on length.
-/

open Finset
namespace IBWS

variable {ε : ℝ}

/-- The total cost across opposite radii is independent of the fibre. -/
theorem logB_symmetric (ε : ℝ) (n : ℕ) (x : X) :
    logB ε x (-(n:ℤ)) - logB ε x n = 2 * ∑ s ∈ range n, costB ε s := by
  rw [logB_of_nonpos ε x (show -(n:ℤ) ≤ 0 by omega),
    logB_of_nonneg ε x (Int.natCast_nonneg n), Int.natAbs_neg, Int.natAbs_natCast,
    radialB, radialB, ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- The bound by twice the initial cost also holds on intervals that cross
the origin, since the potential is antitone. -/
theorem logB_interval_sharp (hε : 0 < ε) (n : ℕ) (x : X) (i : ℤ) :
    logB ε x i - logB ε x (i+n) ≤ 2 * ∑ s ∈ range n, costB ε s := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    have step (k : ℤ) (hk : n ≤ radiusB k) :
        logB ε x k - logB ε x (k+1) ≤ 2 * costB ε n := by
      have h : costB ε (radiusB k) ≤ costB ε n :=
        cB_anti ε (block_mono edgeB_strict hk)
      linarith only [h, (logB_step_bound hε x k).1]
    by_cases hi : 0 ≤ i
    · have h := step (i+n) (by rw [radiusB, ite_eq_left (by omega)]; omega)
      rw [Int.natCast_succ, ← add_assoc, sum_range_succ]
      linarith only [ih i, h]
    by_cases hj : i + ↑(n+1) ≤ (0:ℤ)
    · have h := step i (by rw [radiusB, ite_eq_right hi]; omega)
      rw [show i + ↑(n+1) = i + 1 + (n:ℤ) by omega, sum_range_succ]
      linarith only [ih (i+1), h]
    · rw [← logB_symmetric]
      exact sub_le_sub (logB_anti hε x (by omega)) (logB_anti hε x (by omega))

/-- Uniform interval estimate in the form used for the inverse powers. -/
theorem logB_interval (hε : 0 < ε) (n : ℕ) (x : X) (i : ℤ) :
    logB ε x i - logB ε x (i+n) ≤ 4 * ∑ s ∈ range n, costB ε s := by
  refine (logB_interval_sharp hε n x i).trans (mul_le_mul_of_nonneg_right (by norm_num) ?_)
  exact sum_nonneg fun _ _ => (cB_pos hε _).le

end IBWS
