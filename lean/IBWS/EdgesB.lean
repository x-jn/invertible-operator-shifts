module

public import IBWS.Rates
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Edge increments and comparison estimates for the second potential

An increase by one in the integer coordinate adds a radial summand on the
positive side and removes one on the negative side. At the origin either
choice of drift gives the empty sum.
-/

noncomputable section
open Finset
namespace IBWS

variable {ε : ℝ}

@[simp] theorem radialB_zero (ε : ℝ) (x : X) (d : ℝ) : radialB ε x d 0 = 0 := by
  simp [radialB]

@[simp] theorem logB_zero (ε : ℝ) (x : X) : logB ε x 0 = 0 := by
  simp [logB]

theorem radialB_succ (ε : ℝ) (x : X) (d : ℝ) (s : ℕ) :
    radialB ε x d (s+1) = radialB ε x d s +
      costB ε s * ((sigma (block edgeB_strict s) x : ℝ) + d) :=
  sum_range_succ _ _

theorem logB_of_nonneg (ε : ℝ) (x : X) {i : ℤ} (hi : 0 ≤ i) :
    logB ε x i = radialB ε x (-1) i.natAbs := by
  rw [logB, ite_eq_left hi]

theorem logB_of_nonpos (ε : ℝ) (x : X) {i : ℤ} (hi : i ≤ 0) :
    logB ε x i = radialB ε x 1 i.natAbs := by
  rcases hi.eq_or_lt with rfl | h
  · simp
  · rw [logB, ite_eq_right (not_le.mpr h)]

theorem logB_step (ε : ℝ) (x : X) (i : ℤ) :
    logB ε x (i+1) - logB ε x i =
      costB ε (radiusB i) * ((if 0 ≤ i then (sigma (block edgeB_strict (radiusB i)) x : ℝ)
        else -(sigma (block edgeB_strict (radiusB i)) x : ℝ)) - 1) := by
  rcases le_or_gt 0 i with hi | hi
  · rw [logB_of_nonneg ε x (show 0 ≤ i+1 by omega), logB_of_nonneg ε x hi, radiusB,
      ite_eq_left hi, ite_eq_left hi, show (i+1).natAbs = i.natAbs + 1 by omega,
      radialB_succ]
    ring
  · rw [logB_of_nonpos ε x (show i+1 ≤ 0 by omega), logB_of_nonpos ε x hi.le, radiusB,
      ite_eq_right (not_le.mpr hi), ite_eq_right (not_le.mpr hi),
      show i.natAbs = (i+1).natAbs + 1 by omega, radialB_succ]
    ring

theorem logB_step_bound (hε : 0 < ε) (x : X) (i : ℤ) :
    -2 * costB ε (radiusB i) ≤ logB ε x (i+1) - logB ε x i ∧
    logB ε x (i+1) - logB ε x i ≤ 0 := by
  have hp : 0 < costB ε (radiusB i) := cB_pos hε _
  rw [logB_step]
  rcases sigma_cases (block edgeB_strict (radiusB i)) x with h | h <;>
    rw [h] <;> split <;> push_cast <;> constructor <;> linarith

theorem logB_anti (hε : 0 < ε) (x : X) : Antitone (logB ε x) :=
  antitone_int_of_succ_le fun i => sub_nonpos.mp (logB_step_bound hε x i).2

theorem logB_continuous (ε : ℝ) (i : ℤ) : Continuous (fun x => logB ε x i) := by
  unfold logB radialB
  have hc : Continuous (fun n : ℤ => (n : ℝ)) := continuous_of_discreteTopology
  exact continuous_finsetSum _ fun s _ =>
    continuous_const.mul ((hc.comp (continuous_sigma (block edgeB_strict s))).add continuous_const)

theorem radialB_in_block (ε : ℝ) (x : X) (d : ℝ) {j n : ℕ}
    (hl : edgeB j ≤ n) (hr : n ≤ edgeB (j+1)) :
    radialB ε x d n = radialB ε x d (edgeB j) +
      ((n : ℝ) - edgeB j) * (cB ε j * ((sigma j x : ℝ) + d)) := by
  simpa only [radialB, costB, nsmul_eq_mul, Nat.cast_sub hl] using
    sum_block edgeB_strict (fun k => cB ε k * ((sigma k x : ℝ) + d)) hl hr

theorem radialB_bound (hε : 0 < ε) (hε1 : ε ≤ 1) (x : X) (d : ℝ)
    (hd : |d| ≤ 1) (n : ℕ) : |radialB ε x d n| ≤ 2 * (n:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0 < costB ε n := cB_pos hε _
    have hu : costB ε n ≤ 1 := (cB_le ε _).trans hε1
    have hs : |(sigma (block edgeB_strict n) x : ℝ) + d| ≤ 2 := by
      have ht : |(sigma (block edgeB_strict n) x : ℝ)| = 1 := by
        rcases sigma_cases (block edgeB_strict n) x with h | h <;> simp [h]
      exact (abs_add_le _ _).trans (by linarith)
    rw [radialB_succ, Nat.cast_succ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hp]
    have := mul_le_mul hu hs (abs_nonneg _) zero_le_one
    linarith

/-- The drift cancels in the difference of two radial sums. -/
theorem radialB_gap (hε : 0 < ε) {x y : X} {J a b : ℕ} (d : ℝ)
    (ht : ∀ j ≥ J, sigma j y ≤ sigma j x) (ha : edgeB J ≤ a) (hab : a ≤ b) :
    radialB ε x d a - radialB ε y d a ≤ radialB ε x d b - radialB ε y d b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih =>
    have hc : 0 < costB ε b := cB_pos hε _
    have hs : (sigma (block edgeB_strict b) y : ℝ) ≤ sigma (block edgeB_strict b) x := by
      exact_mod_cast ht _ (le_block edgeB_strict (ha.trans hb))
    rw [radialB_succ ε x d b, radialB_succ ε y d b]
    linarith only [ih, mul_le_mul_of_nonneg_left (add_le_add_left hs d) hc.le]

end IBWS
