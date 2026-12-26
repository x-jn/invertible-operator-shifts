module

public import IBWS.AnalyticSpec
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.PSeries

@[expose] public section

/-! # Integer consequences of the two relative power bounds

The exponent below one gives a decreasing quotient. A square-root minorant
already suffices for the summability used in cutting the annihilator. -/

open Filter Real
open scoped Topology

namespace IBWS.Interp

variable {a : ℕ → ℝ}

theorem Regular.pos (ha : Regular a) {n : ℕ} (hn : 0 < n) : 0 < a n := by
  have h1 : 0 < a 1 := lt_of_lt_of_le (by norm_num) ha.one
  exact lt_of_lt_of_le (by positivity) (ha.lower (n := 1) (by decide) hn)

theorem Regular.mono (ha : Regular a) : Monotone a := by
  intro n m hnm
  rcases n.eq_zero_or_pos with rfl | hn
  · rcases m.eq_zero_or_pos with rfl | hm
    · exact le_rfl
    · rw [ha.zero]
      exact (ha.pos hm).le
  have h : 1 ≤ (m : ℝ) / n :=
    (one_le_div (by positivity : (0 : ℝ) < n)).mpr (by exact_mod_cast hnm)
  exact (le_mul_of_one_le_right (ha.pos hn).le (one_le_rpow h (by norm_num))).trans
    (ha.lower hn hnm)

theorem Regular.ratio (ha : Regular a) {n m : ℕ} (hn : 0 < n) (hm : n ≤ m) :
    a m / m ≤ a n / n := by
  have h : 1 ≤ (m : ℝ) / n :=
    (one_le_div (by positivity : (0 : ℝ) < n)).mpr (by exact_mod_cast hm)
  have hm' : 0 < m := hn.trans_le hm
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < m), div_mul_eq_mul_div, mul_div_assoc]
  exact (ha.upper hn hm).trans (mul_le_mul_of_nonneg_left
    (rpow_le_self_of_one_le h (by norm_num)) (ha.pos hn).le)

theorem Regular.add (ha : Regular a) (n m : ℕ) : a (n + m) ≤ a n + a m := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [ha.zero]
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [ha.zero]
  have hnr := (le_div_iff₀ (by positivity : (0 : ℝ) < n)).mp
    (ha.ratio hn (Nat.le_add_right n m))
  have hmr := (le_div_iff₀ (by positivity : (0 : ℝ) < m)).mp
    (ha.ratio hm (Nat.le_add_left m n))
  have h := add_le_add hnr hmr
  rwa [← mul_add, ← Nat.cast_add, div_mul_cancel₀ _ (by positivity)] at h

theorem Regular.sqrt (ha : Regular a) (n : ℕ) : Real.sqrt n / 2 ≤ a n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [ha.zero]
  have h := ha.lower (n := 1) (by decide) hn
  rw [Nat.cast_one, div_one] at h
  rw [Real.sqrt_eq_rpow, div_eq_inv_mul]
  exact (mul_le_mul (by simpa using ha.one)
    (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n) (by norm_num))
    (by positivity) (ha.pos (by decide : 0 < 1)).le).trans h

theorem Regular.grows (ha : Regular a) : Tendsto a atTop atTop :=
  tendsto_atTop_mono ha.sqrt ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    ).atTop_div_const (by norm_num : (0:ℝ) < 2))

theorem Regular.sublinear (ha : Regular a) :
    Tendsto (fun j : ℕ => a j / j) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => a 1 * (n : ℝ) ^ (0.99 - 1 : ℝ)) atTop (𝓝 0) := by
    rw [show (0.99 - 1 : ℝ) = -(0.01 : ℝ) by norm_num]
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 0.01)).comp
        tendsto_natCast_atTop_atTop).const_mul (a 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_nonneg (ha.pos hn).le (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h := ha.upper (n := 1) (by decide) hn
    rw [Nat.cast_one, div_one] at h
    rw [rpow_sub_one (by positivity : (n : ℝ) ≠ 0), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h (by positivity)

theorem Regular.summable (ha : Regular a) : Summable (fun n : ℕ => exp (-a n)) := by
  have hs := (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left (8^4 : ℝ)
  refine hs.of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h : Real.sqrt n / 8 ≤ exp (Real.sqrt n / 8) := by
    linarith [add_one_le_exp (Real.sqrt n / 8)]
  have hp := pow_le_pow_left₀ (by positivity) h 4
  rw [div_pow, show Real.sqrt n ^ 4 = (n : ℝ)^2 by
    rw [show 4 = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by positivity)],
    ← exp_natCast_mul, show (↑(4 : ℕ) : ℝ) * (Real.sqrt n / 8) = Real.sqrt n / 2 by
      norm_num; ring] at hp
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_neg, ← div_eq_mul_inv,
    inv_le_comm₀ (exp_pos _) (by positivity), inv_div]
  exact hp.trans (exp_le_exp.mpr (ha.sqrt n))

end IBWS.Interp
