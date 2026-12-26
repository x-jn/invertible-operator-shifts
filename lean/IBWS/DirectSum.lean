module

public import IBWS.DirectSpec

@[expose] public section

/-! # Summing the truncated convolution

After division by the Laurent monomial the radial weights cancel. The
remaining exponential decay is centred at the truncation index. -/

noncomputable section
open Real Filter Metric
open scoped Topology
namespace IBWS.Interp.Direct

private theorem centered_sum (L : ℕ) {η : ℝ} (he : 0 < η) (he' : η ≤ 1) :
    ∃ S : ℝ, HasSum (fun k : ℕ => exp (-η * |(k : ℝ) - L|)) S ∧ S ≤ 4 / η := by
  have hr : exp (-η) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr he)
  have hi : (1 - exp (-η))⁻¹ ≤ 2 / η := by
    have hl : exp (-η) ≤ 1 - η / 2 := by
      rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp η) (by linarith))
      nlinarith
    rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr hr), div_mul_eq_mul_div, le_div_iff₀ he]
    linarith
  let q : ℤ → ℝ := fun i => exp (-η * |(i : ℝ)|)
  have hp : HasSum (fun k : ℕ => q k) (1 - exp (-η))⁻¹ := by
    simpa only [q, Int.cast_natCast, Nat.abs_cast, exp_mul_natCast] using
      hasSum_geometric_of_lt_one (exp_pos _).le hr
  have hn : HasSum (fun k : ℕ => q (-k)) (1 - exp (-η))⁻¹ := by
    simpa [q] using hp
  have hall := HasSum.of_nat_of_neg (f := q) hp hn
  let j : ℕ → ℤ := fun k => (k : ℤ) - L
  have hj : Function.Injective j := by
    intro i k h
    dsimp [j] at h
    omega
  have hs := hall.summable.comp_injective hj
  refine ⟨∑' k, q (j k), ?_, ?_⟩
  · simpa [Function.comp_def, q, j] using hs.hasSum
  · refine (hs.tsum_le_tsum_of_inj (g := q) j hj (fun _ _ => (exp_pos _).le)
      (fun _ => le_rfl) hall.summable).trans ?_
    rw [hall.tsum_eq]
    linarith only [hi, show 0 < q 0 from exp_pos _, show 4 / η = 2 / η + 2 / η by ring]

/-- A uniform coefficient bound for the convolution controls the product of
the Laurent truncation with the shifted power series. -/
theorem sum_product {F b : ℤ → ℂ} {N L : ℕ} {z : ℂ} {C E η : ℝ}
    (hc : 0 < C) (hf : Slow (cut F N)) (hb : Slow (cut b L))
    (hz : 0 < ‖z‖) (hz' : ‖z‖ < 1) (he : 0 < η) (he' : η ≤ 1)
    (hp : ∀ k : ℕ, ‖cauchy (cut F N) (cut b L) k‖ ≤
      C * exp (E - η * |(k : ℝ) - L| - log ‖z‖ * ((k : ℝ) - L))) :
    ‖la b L z * series (cut F N) z‖ ≤ exp (log C + E + 4 - log η) := by
  obtain ⟨S,hs,hS⟩ := centered_sum L he he'
  rw [la, div_mul_eq_mul_div, mul_comm (series (cut b L) z), hf.mul hb hz',
    series, ← tsum_div_const]
  refine (tsum_of_norm_bounded (hs.mul_left (C * exp E)) ?_).trans ?_
  · intro k
    rw [norm_div, norm_mul, norm_pow, norm_pow]
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hp k) (pow_pos hz k).le) (pow_pos hz L).le).trans_eq ?_
    rw [show ‖z‖ ^ k = exp (log ‖z‖ * k) by rw [exp_mul_natCast, exp_log hz],
      show ‖z‖ ^ L = exp (log ‖z‖ * L) by rw [exp_mul_natCast, exp_log hz],
      mul_assoc C, ← exp_add, mul_div_assoc, ← exp_sub, mul_assoc C, ← exp_add]
    congr 2
    ring
  · rw [exp_sub, exp_log he, exp_add (log C + E), exp_add (log C), exp_log hc]
    refine (mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ C * exp E)).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (4 : ℝ)]) (by positivity)) he.le

end IBWS.Interp.Direct
