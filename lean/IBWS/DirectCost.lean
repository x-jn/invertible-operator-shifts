module

public import IBWS.DirectScale

@[expose] public section

/-! # Exponential estimates for the angular propagation step -/

noncomputable section
open Real Filter Metric
open scoped Topology
namespace IBWS.Interp.Direct

private theorem reciprocal_top : Tendsto (fun t : ℝ => 1/t) (𝓝[>] 0) atTop := by
  simpa only [one_div] using (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))

private theorem poly_le_exp (D : ℝ) (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, D * (1/t)^n ≤ exp (b * (1/t)) := by
  have h := (tendsto_exp_mul_div_rpow_atTop (n : ℝ) b hb).comp reciprocal_top
  filter_upwards [self_mem_nhdsWithin, h.eventually (eventually_ge_atTop D)] with t ht hd
  change 0 < t at ht
  change D ≤ exp (b * (1/t)) / (1/t)^(n : ℝ) at hd
  rw [rpow_natCast] at hd
  exact (le_div_iff₀ (by positivity)).mp hd

private theorem exp_with_factor (D : ℝ) {b c : ℝ} (h : b < c) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, D * exp (b * (1/t)) ≤ exp (c * (1/t)) := by
  filter_upwards [poly_le_exp D 0 (sub_pos.mpr h)] with t ht
  rw [pow_zero, mul_one, sub_mul, exp_sub] at ht
  exact (le_div_iff₀ (exp_pos _)).mp ht

/-- The gap between the two exponential rates covers the growth from the
angular steps as well as the polynomial contribution from the scale. -/
theorem cost_step (a : ℕ → ℝ) (ha : Regular a) (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, cost (2*t) + 2 ≤ margin t ∧
      exp (3 + 1/(10000*t)) * (A * scale a t + 2401*(A * scale a t + cost (2*t) + 1))
        ≤ cost t := by
  filter_upwards [self_mem_nhdsWithin, scale_polynomial ha,
    poly_le_exp A 105 (by norm_num : (0:ℝ) < 1/2048),
    exp_with_factor 3 (by norm_num : (1:ℝ)/2048 < 1/256),
    exp_with_factor (exp 3 * 7204) (by norm_num : (1:ℝ)/10000 + 1/2048 < 1/1024)]
      with t ht hs hp hm hc
  change 0 < t at ht
  have he : cost (2*t) = exp (1/2048 * (1/t)) := by
    rw [cost, mul_one_div, div_div, ← mul_assoc, show (1024:ℝ)*2 = 2048 by norm_num]
  have h1 : 1 ≤ cost (2*t) := one_le_exp (by positivity)
  have hB : A * scale a t ≤ cost (2*t) :=
    (mul_le_mul_of_nonneg_left hs hA).trans (hp.trans_eq he.symm)
  constructor
  · rw [← he, mul_one_div, div_div] at hm
    unfold margin
    linarith only [hm, h1]
  calc
    _ ≤ exp (3 + 1/(10000*t)) * (7204 * cost (2*t)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hB, h1]) (exp_pos _).le
    _ = exp 3 * 7204 * exp ((1/10000 + 1/2048) * (1/t)) := by
      rw [he, add_mul, exp_add, exp_add, mul_one_div (1/10000), div_div]
      ring
    _ ≤ exp (1/1024 * (1/t)) := hc
    _ = cost t := by rw [cost, mul_one_div, div_div]

theorem margin_poly (D : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, D * (1/t)^110 + 2 ≤ margin t := by
  filter_upwards [reciprocal_top.eventually (eventually_ge_atTop 1),
    poly_le_exp (D + 2) 110 (by norm_num : (0:ℝ) < 1/256)] with t ht h
  have h1 : 1 ≤ (1/t)^110 := one_le_pow₀ ht
  rw [mul_one_div, div_div] at h
  unfold margin
  linarith only [h1, h]

end IBWS.Interp.Direct
