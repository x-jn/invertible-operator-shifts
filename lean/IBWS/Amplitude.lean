module

public import IBWS.CurveSlope
public import IBWS.Regular
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Growth bounds for the interpolated amplitude

Lipschitz control of the curve on the logarithmic axis gives relative power
bounds, including for intervals that cross dyadic nodes. -/

open Real
namespace IBWS.Interp

variable {x : ℕ → ℝ}

private theorem amp_one : amp x 1 = exp (1/1000 * x 0) := by
  norm_num [amp, curve, level, line, node]

theorem amp_bounds (hx : Bounded x) : 1/2 ≤ amp x 1 ∧ amp x 1 ≤ 2 := by
  rw [amp_one]
  obtain ⟨hl, hu⟩ := abs_le.mp (hx 0)
  constructor
  · linarith only [hl, add_one_le_exp (1/1000 * x 0)]
  · apply (le_log_iff_exp_le (by norm_num : (0 : ℝ) < 2)).mp
    linarith only [hu, one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem amp_regular (hx : Bounded x) : Regular (amp x) := by
  refine ⟨by simp [amp], (amp_bounds hx).1, ?_, ?_⟩
  · intro n m hn hnm
    have hm := hn.trans_le hnm
    have h := curve_lipschitz hx
      (log_le_log (by positivity : (0 : ℝ) < n) (by exact_mod_cast hnm : (n : ℝ) ≤ m))
    rw [amp, ite_eq_right hn.ne', amp, ite_eq_right hm.ne', rpow_def_of_pos (by positivity),
      log_div (by positivity) (by positivity), ← exp_add, exp_le_exp]
    linarith only [(abs_le.mp h).1]
  · intro n m hn hnm
    have hm := hn.trans_le hnm
    have h := curve_lipschitz hx
      (log_le_log (by positivity : (0 : ℝ) < n) (by exact_mod_cast hnm : (n : ℝ) ≤ m))
    rw [amp, ite_eq_right hm.ne', amp, ite_eq_right hn.ne', rpow_def_of_pos (by positivity),
      log_div (by positivity) (by positivity), ← exp_add, exp_le_exp]
    linarith only [(abs_le.mp h).2]

/-- The absolute two-sided bounds, with the original node scale. -/
theorem amp_power (hx : Bounded x) {n : ℕ} (hn : 0 < n) :
    exp (-(1/1000)) * (n : ℝ) ^ (0.95 : ℝ) ≤ amp x n ∧
    amp x n ≤ exp (1/1000) * (n : ℝ) ^ (0.99 : ℝ) := by
  have ha := amp_regular hx
  have hl := ha.lower (n := 1) (by decide) hn
  have hu := ha.upper (n := 1) (by decide) hn
  rw [Nat.cast_one, div_one, amp_one] at hl hu
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp (hx 0)
  have h₁ : -(1/1000) ≤ 1/1000 * x 0 := by linarith only [hx₁]
  have h₂ : 1/1000 * x 0 ≤ 1/1000 := by linarith only [hx₂]
  constructor
  · refine le_trans ?_ hl
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr h₁) (by positivity)
  · exact hu.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr h₂) (by positivity))

theorem amp_profile (hx : Bounded x) : Profile (amp x) := by
  have ha := amp_regular hx
  refine ⟨ha.zero, ha.mono, ha.add, (amp_bounds hx).2, ha.grows, ha.sublinear, ?_⟩
  intro n hn
  have hn' : (0 : ℝ) < n := by positivity
  have h := (div_le_iff₀ (by positivity : (0 : ℝ) < ↑(n+1 : ℕ))).mp
    (ha.ratio hn (Nat.le_succ n))
  rw [Nat.cast_add, Nat.cast_one, mul_add, div_mul_cancel₀ _ hn'.ne', mul_one] at h
  linarith only [h]

theorem amp_uniform (hx : Bounded x) {n : ℕ} (hn : 0 < n) :
    amp x n ≤ 2 * (n:ℝ) ^ (0.99:ℝ) := by
  have h := (amp_regular hx).upper (n := 1) (by decide) hn
  rw [Nat.cast_one, div_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right (amp_bounds hx).2 (by positivity))

end IBWS.Interp
