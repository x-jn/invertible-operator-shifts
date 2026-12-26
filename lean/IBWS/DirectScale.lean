module

public import IBWS.DirectSpec
public import IBWS.Ratio

@[expose] public section

/-! # Polynomial bound on the tilted scale and comparison with the logarithmic profile -/

noncomputable section
open Real Filter Metric
open scoped Topology
namespace IBWS.Interp.Direct

variable {a : ℕ → ℝ}

/-- Beyond the indicated cutoff, the linear term in the tilt dominates the
upper power bound on the weight. -/
private theorem tilt_nonpos (ha : Regular a) {t : ℝ} (ht : 0 < t) {j : ℕ}
    (hj : 0 < j) (hbig : (32 * a 1 * (1/t))^100 ≤ (j : ℝ)) :
    a j - t/32 * j ≤ 0 := by
  have h1 := ha.pos (by decide : 0 < 1)
  have hj' : 0 < (j : ℝ) := by positivity
  have h := rpow_le_rpow (by positivity) hbig (by norm_num : (0:ℝ) ≤ 0.01)
  rw [← rpow_natCast_mul (by positivity), show ((100:ℕ) : ℝ) * 0.01 = 1 by norm_num,
    rpow_one] at h
  have hfac : a 1 ≤ t/32 * (j : ℝ) ^ (0.01 : ℝ) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (by positivity))
    field_simp
  have hu := ha.upper (n := 1) (by decide) hj
  rw [Nat.cast_one, div_one] at hu
  apply sub_nonpos.mpr
  refine hu.trans ((mul_le_mul_of_nonneg_right hfac (by positivity)).trans_eq ?_)
  rw [mul_assoc, ← rpow_add hj', show (0.01:ℝ) + 0.99 = 1 by norm_num, rpow_one]

theorem scale_polynomial (ha : Regular a) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, scale a t ≤ (1/t)^105 := by
  have hinv : Tendsto (fun t : ℝ => 1/t) (𝓝[>] 0) atTop := by
    simpa only [one_div] using (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hpow : Tendsto (fun t : ℝ => (1/t)^5) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop (by decide : 5 ≠ 0)).comp hinv
  filter_upwards [self_mem_nhdsWithin,
    hpow.eventually (eventually_ge_atTop (a 1 * (32 * a 1)^100))] with t ht hc
  change 0 < t at ht
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨j, rfl⟩
  change a j - t/32 * j ≤ (1/t)^105
  rcases j.eq_zero_or_pos with rfl | hj
  · rw [ha.zero, Nat.cast_zero, mul_zero, sub_zero]
    positivity
  rcases le_total ((32 * a 1 * (1/t))^100) (j : ℝ) with h | h
  · exact (tilt_nonpos ha ht hj h).trans (by positivity)
  have hr := ha.ratio (n := 1) (by decide) hj
  rw [Nat.cast_one, div_one] at hr
  calc
    _ ≤ a j := sub_le_self _ (by positivity)
    _ ≤ a 1 * j := (div_le_iff₀ (by positivity : (0:ℝ) < j)).mp hr
    _ ≤ a 1 * (32 * a 1 * (1/t))^100 :=
      mul_le_mul_of_nonneg_left h (ha.pos (by decide : 0 < 1)).le
    _ = a 1 * (32 * a 1)^100 * (1/t)^100 := by rw [mul_pow, mul_assoc]
    _ ≤ (1/t)^5 * (1/t)^100 := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (1/t)^105 := by rw [← pow_add]

private theorem eventually_quarter (ha : Regular a) (p : ℝ) :
    ∀ᶠ n : ℕ in atTop, p * a n ≤ d n / 4 := by
  have h : Tendsto (fun n : ℕ => p * (a n / d n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ha.small.const_mul p
  filter_upwards [h.eventually_lt_const (by norm_num : (0:ℝ) < 1/4),
    d_profile.grows.eventually (eventually_gt_atTop 0)] with n hn hd
  change p * (a n / d n) < 1/4 at hn
  rw [← mul_div_assoc] at hn
  exact ((div_lt_iff₀ hd).mp hn).le.trans_eq (by ring)

theorem quarter_bound (ha : Regular a) (p : ℝ) :
    ∃ D : ℝ, ∀ n, p * a n ≤ D + d n / 4 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_quarter ha p)
  have hpos (n : ℕ) : 0 ≤ a n := ha.zero.symm.le.trans (ha.mono (Nat.zero_le n))
  refine ⟨|p| * a N, fun n => ?_⟩
  rcases le_total N n with hn | hn
  · exact (hN n hn).trans (le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) (hpos _)))
  have hd : 0 ≤ d n := d_profile.zero.symm.le.trans (d_profile.mono (Nat.zero_le n))
  exact (mul_le_mul (le_abs_self p) (ha.mono hn) (hpos n) (abs_nonneg p)).trans
    (le_add_of_nonneg_right (by positivity))

/-- At the chosen radial scale, the short truncation eventually contains the
index itself, since the weight is little-o of the logarithmic profile. -/
theorem short_quarter (ha : Regular a) (p : ℝ) :
    ∀ᶠ N : ℕ in atTop, p * a N ≤ d (short (a N / N)) / 4 := by
  filter_upwards [eventually_quarter ha p, eventually_quarter ha 16,
    eventually_gt_atTop (0 : ℕ)] with N hp hN hn
  have hn' : 0 < (N : ℝ) := by positivity
  have haN := ha.pos hn
  have hlog : 0 < log ((N:ℝ) + 2) := log_pos (by linarith)
  have hprod : 64 * a N * log ((N:ℝ) + 2) ≤ N := by
    apply (le_div_iff₀ hlog).mp
    unfold d at hN
    linarith only [hN]
  have hcut : N ≤ short (a N / N) := by
    apply Nat.le_floor
    refine (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← log_le_iff_le_exp (by positivity), ← mul_div_assoc, one_div_div,
      le_div_iff₀ (by positivity : 0 < 64 * a N), mul_comm]
    exact hprod
  exact hp.trans (div_le_div_of_nonneg_right (d_profile.mono hcut) (by norm_num))

end IBWS.Interp.Direct
