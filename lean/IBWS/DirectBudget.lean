module

public import IBWS.DirectSpec

@[expose] public section

/-! # The weighted bound after improving the positive coefficients

The extra decay in the positive direction dominates an inverse square.
In the negative direction we reserve one unit of rapid decay to obtain
a summable majorant independent of the convolution index. -/

noncomputable section
open Real Filter Metric
open scoped Topology
namespace IBWS.Interp.Direct

variable {F b : ℤ → ℂ} {a : ℕ → ℝ} {C : ℝ}

private theorem d_decay : Summable (fun n : ℕ => exp (-(d n / 4096))) := by
  have hs : Summable (fun n : ℕ => (((n : ℝ) + 2)^2)⁻¹) := by
    simpa using (summable_nat_add_iff 2).mpr
      (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2))
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun n : ℕ => log ((n : ℝ) + 2)^2 / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 (-2) 2 one_ne_zero).comp ht
  refine hs.of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_gt_atTop 0,
    hz.eventually (gt_mem_nhds (show (0 : ℝ) < 1/8192 by norm_num))] with n hn h
  have hl : 0 < log ((n : ℝ) + 2) := log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hk := (div_lt_iff₀ (by positivity : (0 : ℝ) < n)).mp h
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_neg,
    inv_le_inv₀ (exp_pos _) (by positivity), ← log_le_iff_le_exp (by positivity),
    log_pow, Nat.cast_ofNat, d, le_div_iff₀ (by norm_num), le_div_iff₀ hl]
  linarith only [hk]

private theorem alt_summable (ha : Regular a) (hf : Improved F) (hr : Rapid a F) (p : ℝ) :
    Summable (fun i : ℤ => ‖F i‖ * wt (alt a p) i) := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hr (|p| + 2) (by positivity)
  apply Summable.of_nat_of_neg
  · simp only [wt, alt, Int.toNat_neg_natCast, Int.toNat_natCast, ha.zero, mul_zero, zero_sub]
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (exp_pos _).le)
      ?_ (d_decay.mul_left (exp A))
    intro n
    refine (mul_le_mul_of_nonneg_right (hA n) (exp_pos _).le).trans ?_
    rw [← exp_add, ← exp_add, exp_le_exp]
    linarith only
  · simp only [wt, alt, neg_neg, Int.toNat_neg_natCast, Int.toNat_natCast, d_profile.zero,
      zero_div, sub_zero]
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (exp_pos _).le)
      ?_ (ha.summable.mul_left (exp B))
    intro n
    have hn : 0 ≤ a n := by simpa [ha.zero] using ha.mono (Nat.zero_le n)
    refine (mul_le_mul_of_nonneg_right (hB n) (exp_pos _).le).trans ?_
    rw [← exp_add, ← exp_add, exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right (le_abs_self p) hn]

private theorem factor_ratio (ha : Regular a) (hb : Factor a b C) (i : ℤ) :
    ‖b i‖ / wt (pot a) (-i) ≤ exp C := by
  rw [wt, div_le_iff₀ (exp_pos _), ← exp_add]
  obtain ⟨n, rfl | rfl⟩ := i.eq_nat_or_neg
  · simpa [cut, pot, d_profile.zero] using hb.front n
  · simpa [pot, ha.zero, sub_eq_add_neg] using hb.back n

theorem improved_weight (ha : Regular a) (hb : Factor a b C) (hf : Improved F)
    (hr : Rapid a F) (p : ℝ) :
    ∃ D : ℝ, 0 < D ∧ WeightedBound (alt a p) (pot a) F b D := by
  let g := fun i : ℤ => ‖F i‖ * wt (alt a p) i * exp C
  have hs : Summable g := (alt_summable ha hf hr p).mul_right (exp C)
  refine ⟨max 1 (∑' i, g i), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro k
  let f := fun i : ℤ => ‖F i‖ * wt (alt a p) i * (‖b (k-i)‖ / wt (pot a) (i-k))
  have hn (i : ℤ) : 0 ≤ f i := by
    unfold f wt
    positivity
  have hd (i : ℤ) : f i ≤ g i := by
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (exp_pos _).le)
    simpa only [neg_sub] using factor_ratio ha hb (k-i)
  have hf' := Summable.of_nonneg_of_le hn hd hs
  exact ⟨hf', (hf'.tsum_le_tsum hd hs).trans (le_max_right _ _)⟩

end IBWS.Interp.Direct
