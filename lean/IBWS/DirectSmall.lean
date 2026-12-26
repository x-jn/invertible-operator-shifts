module

public import IBWS.DirectSpec

@[expose] public section

/-! # Bounds at the shorter truncation -/

open Real Filter Metric
open scoped Topology
namespace IBWS.Interp.Direct

private theorem tendsto_short_arg {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => 1 / (c*t)) (𝓝[>] 0) atTop := by
  simpa only [one_div, mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop (inv_pos.mpr hc)

theorem tendsto_short : Tendsto short (𝓝[>] 0) atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_exp_atTop.comp
    (tendsto_short_arg (show (0 : ℝ) < 64 by norm_num)))

theorem short_double_le {t : ℝ} (ht : 0 < t) : short (2*t) ≤ short t :=
  Nat.floor_mono (exp_le_exp.mpr (one_div_le_one_div_of_le (by positivity) (by linarith)))

theorem short_le_exp {t : ℝ} (ht : 0 < t) : (short t : ℝ) ≤ exp (1/t) :=
  (Nat.floor_le (exp_pos (1/(64*t))).le).trans
    (exp_le_exp.mpr (one_div_le_one_div_of_le ht (by linarith)))

private theorem short_left {t : ℝ} (ht : 0 < t) (he : 2 ≤ exp (1/(64*t)))
    (m : ℕ) (hm : m ≤ short t) : 32*t*m ≤ d m := by
  have hm' : (m : ℝ) ≤ exp (1/(64*t)) := (Nat.le_floor_iff (exp_pos _).le).mp hm
  have hl : 0 < log ((m : ℝ) + 2) := log_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
  rw [d, div_eq_inv_mul, ← one_div]
  refine mul_le_mul_of_nonneg_right ((le_one_div (by positivity) hl).mpr ?_) (Nat.cast_nonneg m)
  apply (log_le_iff_le_exp (by positivity)).mpr
  calc
    (m : ℝ) + 2 ≤ exp (1/(64*t)) + 2 := by linarith only [hm']
    _ ≤ exp (1/(64*t)) * exp (1/(64*t)) := by nlinarith only [he]
    _ = exp (1/(32*t)) := by
      rw [← exp_add]
      congr 1
      ring

private theorem short_right {t : ℝ} (ht : 0 < t)
    (m : ℕ) (hm : short t ≤ m) : d m ≤ 64*t*m := by
  have hm' : (short t : ℝ) ≤ m := by exact_mod_cast hm
  have hl : 0 < log ((m : ℝ) + 2) := log_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
  rw [d, div_eq_inv_mul, ← one_div]
  refine mul_le_mul_of_nonneg_right ((one_div_le hl (by positivity)).mpr ?_) (Nat.cast_nonneg m)
  apply (le_log_iff_exp_le (by positivity)).mpr
  have hf : exp (1/(64*t)) < (short t : ℝ) + 1 := Nat.lt_floor_add_one _
  linarith only [hf, hm']

/-- Before taking the floor, the truncation at twice the radius parameter
is the square of the margin. -/
private theorem short_margin :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 8*margin t + 8/t ≤ t*short (2*t) := by
  have hlim := (tendsto_exp_div_pow_atTop 1).comp
    (tendsto_short_arg (show (0 : ℝ) < 256 by norm_num))
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
    hlim.eventually (eventually_ge_atTop 4096)] with t ht h
  have ht0 := ht.1
  have h16 : 16 ≤ margin t * t := by
    change 4096 ≤ margin t / (1/(256*t)) ^ 1 at h
    rw [pow_one, one_div, div_inv_eq_mul] at h
    linarith only [h]
  have h8 : 8/t ≤ margin t := (div_le_iff₀ ht0).mpr (by linarith only [h16])
  have hm : t ≤ margin t := ht.2.le.trans (one_le_exp_iff.mpr (by positivity))
  have hf : margin t * margin t ≤ (short (2*t) : ℝ) + 1 := by
    unfold margin short
    rw [← exp_add, show 1/(256*t) + 1/(256*t) = 1/(64*(2*t)) by ring]
    exact (Nat.lt_floor_add_one _).le
  linarith only [h8, hm, ht0, mul_le_mul_of_nonneg_left hf ht0.le,
    mul_le_mul_of_nonneg_right h16 (ht0.le.trans hm)]

theorem eventually_short :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (∀ m : ℕ, m ≤ short t → 32*t*m ≤ d m) ∧
      (∀ m : ℕ, short t ≤ m → d m ≤ 64*t*m) ∧
      8*margin t + 8/t ≤ t*short (2*t) := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1/64 by norm_num), short_margin] with t ht h
  have ht0 := ht.1
  have h1 : 1 ≤ 1/(64*t) := (le_div_iff₀ (by positivity)).mpr (by linarith [ht.2])
  exact ⟨short_left ht0 (by linarith only [h1, add_one_le_exp (1/(64*t))]), short_right ht0, h⟩

end IBWS.Interp.Direct
