module

public import IBWS.CurveWeights
public import IBWS.Ratio
public import IBWS.InversePowers
public import IBWS.Spectrum

@[expose] public section

/-! # The inverse of the interpolated shift

The positive tail supplies the leading term exactly at coordinate zero.
The negative tail contributes at most a uniformly smaller order. -/

noncomputable section
open Real Filter MeasureTheory
open scoped Topology
namespace IBWS.Interp

private theorem power_majorant : Regular (fun n : ℕ => 2 * (n:ℝ) ^ (0.99:ℝ)) := by
  have h (n m : ℕ) (hn : 0 < n) : 2 * (n:ℝ) ^ (0.99:ℝ) * ((m:ℝ) / n) ^ (0.99:ℝ) =
      2 * (m:ℝ) ^ (0.99:ℝ) := by
    rw [mul_assoc, ← mul_rpow (by positivity) (by positivity),
      mul_div_cancel₀ _ (by positivity)]
  refine ⟨by simp [zero_rpow (by norm_num : (0.99:ℝ) ≠ 0)], by norm_num, ?_, ?_⟩
  · intro n m hn hnm
    have h1 : 1 ≤ (m:ℝ) / n := (one_le_div (by positivity)).mpr (by exact_mod_cast hnm)
    exact (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le h1 (by norm_num : (0.95:ℝ) ≤ 0.99))
      (by positivity)).trans_eq (h n m hn)
  · intro n m hn _
    exact (h n m hn).ge

variable (R : V₂ ν →L[ℂ] V₂ ν)
    (hR : ∀ (f : V₂ ν) (i : ℤ), ∀ᵐ y ∂ν, (R f i) y =
      ((weights y i / weights y (i+1) : ℝ) : ℂ) * (f (i+1)) y)

include hR in
theorem curve_inverse_bounds (n : ℕ) :
    d n ≤ log ‖R ^ n‖ ∧ log ‖R ^ n‖ ≤ d n + 2*(n:ℝ)^(0.99:ℝ) := by
  obtain ⟨hw,hm,_⟩ := weights_uniform
  have he : 0 < ν {y : Y | weights y 0 / weights y (0+n) = exp (d n)} := by
    have h (y : Y) : weights y 0 / weights y n = exp (d n) := by
      simp [weights, rho, (amp_profile (digit_bounded y)).zero, d_profile.zero, exp_neg]
    simp [h]
  obtain ⟨A,hA,hf⟩ := inverse_power_blocks hw hR n
  have h := mult_eigen_le_norm (hA 0) ((hm 0).div (hm (0+n))) he
  rw [abs_of_pos (exp_pos _)] at h
  have hl := h.trans (norm_block_le (R ^ n) (A 0) (0+n) 0 (fun f => hf f 0))
  have hp := (exp_pos _).trans_le hl
  refine ⟨(le_log_iff_exp_le hp).mpr hl,(log_le_iff_le_exp hp).mpr ?_⟩
  apply inverse_power_norm_le hw hR n _ (exp_pos _).le
  intro y i
  refine (rho_ratio (amp_profile (digit_bounded y)) d_profile n i).trans
    (exp_le_exp.mpr ?_)
  rw [add_comm]
  apply add_le_add_right
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [(amp_profile (digit_bounded y)).zero]
    positivity
  · exact amp_uniform (digit_bounded y) hn

include hR in
theorem curve_inverse_asymptotic :
    Tendsto (fun n : ℕ => log ‖R ^ n‖ / d n) atTop (𝓝 1) := by
  have hu := power_majorant.small.const_add 1
  rw [add_zero] at hu
  have hd := d_profile.grows.eventually (eventually_gt_atTop 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [hd] with n hn
    exact (one_le_div hn).mpr (curve_inverse_bounds R hR n).1
  · filter_upwards [hd] with n hn
    have he := div_le_div_of_nonneg_right (curve_inverse_bounds R hR n).2 hn.le
    rwa [add_div, div_self hn.ne'] at he

include hR in
theorem curve_growth : LogGrowth R := by
  refine ⟨1,2,one_pos,two_pos,?_⟩
  filter_upwards [d_profile.grows.eventually (eventually_gt_atTop 0),
    (curve_inverse_asymptotic R hR).eventually_lt_const one_lt_two] with n hn hu
  rw [one_mul, mul_div_assoc]
  exact ⟨(curve_inverse_bounds R hR n).1, ((div_lt_iff₀ hn).mp hu).le⟩

end IBWS.Interp
