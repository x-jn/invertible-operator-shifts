module

public import IBWS.EVSpec
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Divergence and eventual monotonicity on the growing half-axis

The logarithmic series dominates successive differences of a double logarithm.
For monotonicity we compare the increments of the logarithm over intervals
of the same length. -/

open Real Filter
namespace IBWS.Interp

variable {a : ℕ → ℝ}

private theorem negative_moment (ha : a 0 = 0) (n : ℕ) : moment (v a) n = d n := by
  simp [moment, v, rho, ha]

private theorem log_increment {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log y - log x ≤ (y-x)/x := by
  rw [← log_div hy.ne' hx.ne', sub_div, div_self hx.ne']
  exact log_le_sub_one_of_pos (div_pos hy hx)

private theorem double_log_step {x : ℝ} (hx : 0 < x) :
    log (log (x + 1 + 2)) - log (log (x + 2)) ≤ x / log (x + 2) / x^2 := by
  have hp : 0 < log (x + 2) := log_pos (by linarith)
  refine (log_increment hp (log_pos (by linarith))).trans ?_
  calc
    _ ≤ (1 / (x + 2)) / log (x + 2) := by
      apply div_le_div_of_nonneg_right _ hp.le
      apply (log_increment (by positivity) (by positivity)).trans
      rw [show x + 1 + 2 - (x + 2) = 1 by ring]
    _ ≤ (1/x) / log (x + 2) :=
      div_le_div_of_nonneg_right (one_div_le_one_div_of_le hx (by linarith)) hp.le
    _ = _ := by field_simp

private theorem double_log_bound (n : ℕ) (hn : 0 < n) :
    log (log (n + 2)) ≤ (∑ j ∈ Finset.range n, d j / j^2) + log (log 3) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [d]
  | succ n hn ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h := double_log_step (show 0 < (n:ℝ) by exact_mod_cast hn)
    unfold d at *
    linarith

theorem v_diverges (ha : a 0 = 0) : Diverges (v a) := by
  unfold Diverges
  simp only [negative_moment ha]
  have ht : Tendsto (fun n : ℕ => (n:ℝ) + 2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => log (log (n + 2))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp ht)
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_gt_atTop 0, hl.eventually_ge_atTop (b + log (log 3))] with n hn hb
  exact le_of_add_le_add_right (hb.trans (double_log_bound n hn))

private theorem log_ratio_mono {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) :
    log x / log (x+2) ≤ log y / log (y+2) := by
  have hx' := zero_lt_one.trans_le hx
  have hy' := hx'.trans_le hy
  have h : log (y+2) - log y ≤ log (x+2) - log x := by
    rw [← log_div (by positivity) hy'.ne', ← log_div (by positivity) hx'.ne']
    apply log_le_log (by positivity)
    rw [div_le_div_iff₀ hy' hx']
    linarith
  rw [div_le_div_iff₀ (log_pos (by linarith)) (log_pos (by linarith))]
  have hb := mul_le_mul (log_le_log hx' hy) h
    (sub_nonneg.mpr (log_le_log hy' (by linarith))) (log_nonneg (hx.trans hy))
  linarith

theorem v_monotone (ha : a 0 = 0) : LogMonotone (v a) := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs (y : ℝ) (hy : 1 ≤ y) :
      y / log (y+2) / y * (log y)^2 = log y / log (y+2) * log y := by
    have hp := zero_lt_one.trans_le hy
    have hl : 0 < log (y+2) := log_pos (by linarith)
    field_simp
  simp only [negative_moment ha, d, Nat.cast_succ]
  rw [hs n hx, hs _ (by linarith)]
  exact mul_le_mul (log_ratio_mono hx (by linarith))
    (log_le_log (by linarith) (by linarith)) (log_nonneg hx)
    (div_nonneg (log_nonneg (by linarith)) (log_nonneg (by linarith)))

end IBWS.Interp
