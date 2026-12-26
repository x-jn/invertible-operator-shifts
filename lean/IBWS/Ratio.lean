module

public import IBWS.EVSpec
public import IBWS.Regular

@[expose] public section

/-! # Positive-side quotient in the Esterle–Volberg criterion

Subadditivity gives the maximum at the origin, so the ratio in the
criterion is exactly the interpolated exponent divided by the front rate. -/

open Real Filter
open scoped Topology
namespace IBWS.Interp

variable {a : ℕ → ℝ}

theorem Regular.small (ha : Regular a) : Tendsto (fun n : ℕ => a n / d n) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => (2 * a 1) * (log n / (n : ℝ) ^ (0.01 : ℝ))) atTop
      (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 0.01)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).const_mul (2 * a 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hg : 0 < log ((n : ℝ) + 2) := log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact div_nonneg (ha.pos hn).le (div_nonneg (by positivity) hg.le)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 0 < (n : ℝ) := by linarith
  have hh : log ((n : ℝ) + 2) ≤ 2 * log n := by
    have hh' := log_le_log (by positivity : (0:ℝ) < n + 2)
      (show (n:ℝ) + 2 ≤ (n:ℝ)^2 by nlinarith)
    rwa [log_pow, Nat.cast_ofNat] at hh'
  have hu := ha.upper (n := 1) (m := n) (by decide) (by omega)
  rw [Nat.cast_one, div_one] at hu
  rw [d, div_div_eq_mul_div]
  refine (div_le_div_of_nonneg_right (mul_le_mul hu hh
    (log_nonneg (by linarith)) (mul_nonneg (ha.pos (by decide : 0 < 1)).le (by positivity)))
    hn'.le).trans_eq ?_
  have he : (n:ℝ) ^ (0.99:ℝ) * (n:ℝ) ^ (0.01:ℝ) = n := by
    rw [← rpow_add hn', show (0.99:ℝ) + 0.01 = 1 by norm_num, rpow_one]
  field_simp
  linear_combination a 1 * log n * he

theorem Regular.quotient_max (ha : Regular a) (n : ℕ) :
    IsGreatest (Set.range (quotient (v a) n)) (exp (a n)) := by
  have h (k : ℕ) : quotient (v a) n k = exp (a (n+k) - a k) := by
    unfold quotient v rho
    rw [← Nat.cast_add, ← exp_sub]
    simp only [Int.toNat_natCast, Int.toNat_neg_natCast]
    congr 1
    ring
  refine ⟨⟨0, by rw [h, add_zero, ha.zero, sub_zero]⟩, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [h, exp_le_exp, sub_le_iff_le_add]
  exact ha.add n k

theorem v_ratio (ha : Regular a) : RatioZero (v a) := by
  refine ⟨fun n => ⟨_, (ha.quotient_max n).2⟩, ?_⟩
  apply ha.small.congr'
  filter_upwards with n
  rw [(ha.quotient_max n).csSup_eq, log_exp]
  simp [moment, v, rho, ha.zero]

end IBWS.Interp
