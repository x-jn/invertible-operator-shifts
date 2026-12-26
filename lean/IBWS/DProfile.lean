module

public import IBWS.Curve
public import IBWS.Slow
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! # The logarithmic profile on the positive half-line -/

open Filter Real
open scoped Topology
namespace IBWS.Interp

private theorem log_d_pos (n : ℕ) : 0 < log ((n:ℝ) + 2) :=
  log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem d_mono : Monotone d := by
  apply monotone_nat_of_le_succ
  intro n
  rcases n.eq_zero_or_pos with rfl | hn
  · simp only [d, Nat.cast_zero, zero_div]
    exact div_nonneg (by positivity) (log_d_pos _).le
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hl : 1 ≤ log ((n:ℝ)+2) :=
    (le_log_iff_exp_le (by positivity)).mpr (exp_one_lt_three.le.trans (by linarith))
  have hd : log ((n:ℝ)+1+2) - log ((n:ℝ)+2) ≤ 1/((n:ℝ)+2) := by
    rw [← log_div (by positivity) (by positivity)]
    refine (log_le_sub_one_of_pos (by positivity)).trans_eq ?_
    field_simp
    ring
  have hstep := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n)
  rw [← mul_div_assoc, mul_one] at hstep
  have ht : (n : ℝ) / (n+2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  rw [d, d, div_le_div_iff₀ (log_d_pos _) (log_d_pos _), Nat.cast_succ]
  linarith only [hl, hstep, ht]

private theorem d_add (n m : ℕ) : d (n + m) ≤ d n + d m := by
  unfold d
  rw [Nat.cast_add, add_div]
  refine add_le_add (div_le_div_of_nonneg_left (by positivity) (log_d_pos _) ?_)
    (div_le_div_of_nonneg_left (by positivity) (log_d_pos _) ?_)
  · exact log_le_log (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  · exact log_le_log (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem d_grows : Tendsto d atTop atTop := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun n : ℕ => log ((n:ℝ) + 2) / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 one_ne_zero).comp ht
  have hp : Tendsto (fun n : ℕ => log ((n:ℝ) + 2) / n) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hz, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_pos (log_d_pos n) (Nat.cast_pos.mpr hn)
  unfold d
  simpa [Pi.inv_def] using hp.inv_tendsto_nhdsGT_zero

theorem d_one : 1/2 ≤ d 1 := by
  rw [d, Nat.cast_one]
  exact div_le_div_of_nonneg_left zero_le_one (by simpa using log_d_pos 1)
    ((log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))

theorem d_profile : Profile d := by
  refine ⟨by simp [d], d_mono, d_add, ?_, d_grows, d_sublinear, ?_⟩
  · rw [d, Nat.cast_one, div_le_iff₀ (by simpa using log_d_pos 1)]
    have h : 1 ≤ log (1+2) :=
      (le_log_iff_exp_le (by norm_num)).mpr (by linarith [exp_one_lt_three])
    linarith
  · intro n hn
    rw [d, d, Nat.cast_succ, div_right_comm (n:ℝ), div_self (by positivity : (n:ℝ) ≠ 0),
      sub_le_iff_le_add, ← add_div, add_comm (1:ℝ)]
    exact div_le_div_of_nonneg_left (by positivity) (log_d_pos _)
      (log_le_log (by positivity) (by linarith))

end IBWS.Interp
