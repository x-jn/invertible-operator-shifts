module

public import IBWS.DirectSpec

@[expose] public section

/-! # Improved coefficient growth from the circle estimates -/

open Real Filter Metric
open scoped Topology
namespace IBWS.Interp.Direct

private theorem log_arg_atTop :
    Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop

/-- At a distance inversely proportional to the logarithm, the circle
bound costs a vanishing fraction of the logarithmic profile. -/
private theorem circle_cost (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, D * (32768 * log ((n : ℝ) + 2))^110 ≤ d n / 8192 := by
  have h : Tendsto (fun n : ℕ => log ((n : ℝ) + 2)^111 / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 (-2) 111 one_ne_zero).comp log_arg_atTop
  have h' : Tendsto (fun n : ℕ => D * 32768^110 * (log ((n : ℝ) + 2)^111 / n))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using h.const_mul (D * 32768^110)
  filter_upwards [h'.eventually_lt_const (by norm_num : (0 : ℝ) < 1/8192),
    eventually_gt_atTop (0 : ℕ)] with n hn hn'
  have hp : 0 < (n : ℝ) := by positivity
  have hl : 0 < log ((n : ℝ) + 2) := log_pos (by linarith)
  rw [← mul_div_assoc, div_lt_iff₀ hp] at hn
  rw [d, div_right_comm, le_div_iff₀ hl, mul_pow, ← mul_assoc D,
    mul_assoc (D * 32768^110), ← pow_succ]
  exact hn.le.trans_eq (by ring)

/-- Removing the Cauchy radius costs at most twice the boundary distance
per degree. -/
private theorem coeff_bound {F : ℤ → ℂ} (hf : Front F) (n : ℕ) {t : ℝ}
    (ht : 0 < t) (hu : t < 1/2) (he : t * n = d n / 32768)
    (hb : ∀ z : ℂ, ‖z‖ = 1-t → ‖series (cut F 0) z‖ ≤ exp (d n / 8192)) :
    ‖F n‖ ≤ exp (d n / 4096) := by
  have hr : 0 < 1-t := by linarith
  have hl : -2*t ≤ log (1-t) := by
    have hi : (1-t)⁻¹ ≤ 1 + 2*t := by
      rw [inv_le_iff_one_le_mul₀ hr]
      nlinarith
    linarith [one_sub_inv_le_log_of_pos hr]
  have hc := (hf.cut_slow 0).coeff hr (sub_lt_self _ ht) hb n
  simp only [cut, Nat.cast_zero, sub_zero] at hc
  apply (mul_le_mul_iff_left₀ (pow_pos hr n)).mp
  refine hc.trans ?_
  rw [← exp_log hr, ← exp_mul_natCast, ← exp_add, exp_le_exp]
  linarith only [he, mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) n)]

private theorem eventually_improved {F : ℤ → ℂ} (hf : Front F) (hg : PolynomialGrowth F) :
    ∀ᶠ n : ℕ in atTop, ‖F n‖ ≤ exp (d n / 4096) := by
  obtain ⟨D, _, hD⟩ := hg
  let t (n : ℕ) := 1 / (32768 * log ((n : ℝ) + 2))
  have ht (n : ℕ) : 0 < t n := by
    have : 0 < log ((n : ℝ) + 2) := log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    unfold t
    positivity
  have hz : Tendsto t atTop (𝓝 0) :=
    ((tendsto_log_atTop.comp log_arg_atTop).const_mul_atTop
      (by norm_num : (0 : ℝ) < 32768)).const_div_atTop 1
  have hp : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz, Eventually.of_forall ht⟩
  filter_upwards [hp.eventually hD, circle_cost D,
    hz.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2)] with n hb hc hu
  refine coeff_bound hf n (ht n) hu ?_ (fun z h => (hb z h).trans (exp_le_exp.mpr ?_))
  · unfold t d
    ring
  · unfold t
    rw [one_div_one_div]
    exact hc

/-- Cauchy's estimate at a logarithmically chosen radius improves the
positive tail. The original bound covers the finite initial segment. -/
theorem improve {F : ℤ → ℂ} (hf : Front F) (hg : PolynomialGrowth F) : Improved F := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_improved hf hg)
  obtain ⟨C, hC⟩ := hf
  refine ⟨max 0 (C + d N), fun n => ?_⟩
  rcases le_total N n with hn | hn
  · exact (hN n hn).trans (exp_le_exp.mpr (le_add_of_nonneg_left (le_max_left _ _)))
  have hd : 0 ≤ d n := d_profile.zero.symm.le.trans (d_profile.mono (Nat.zero_le n))
  refine (hC n).trans (exp_le_exp.mpr ?_)
  exact ((add_le_add_right (d_profile.mono hn) C).trans (le_max_right _ _)).trans
    (le_add_of_nonneg_right (by positivity))

end IBWS.Interp.Direct
