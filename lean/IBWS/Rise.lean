module

public import IBWS.Level
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Separation of the interpolated amplitudes

An increment of size `2/(j+2)^2` gives a node gap tending to infinity.
Every interpolated gap is a convex combination of consecutive node gaps.
-/

open Real Filter
open scoped Topology
namespace IBWS.Interp

variable {x y : ℕ → ℝ} {m : ℕ}

private theorem node_gap (h : Rises x y m) {j : ℕ} (hj : m ≤ j) :
    node x j - node y j = (1/1000 * (√2)^j * 2) / ((j:ℝ)+2)^2 := by
  rw [node, node, h j hj, delta]
  ring

private theorem node_eventually (h : Rises x y m) (p : ℝ) :
    ∀ᶠ j : ℕ in atTop, p ≤ node x j - node y j := by
  have ht := ((tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_sqrt_two).comp
    (tendsto_add_atTop_nat 2)).const_mul p
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop m,
    ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1/1000 by norm_num))] with j hj hp
  change p * (((j+2 : ℕ) : ℝ)^2 / (√2)^(j+2)) < 1/1000 at hp
  rw [Nat.cast_add, Nat.cast_ofNat, ← mul_div_assoc, div_lt_iff₀ (by positivity), pow_add,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hp
  rw [node_gap h hj, le_div_iff₀ (by positivity), mul_assoc]
  exact hp.le

private theorem curve_gap {t p : ℝ}
    (hl : p ≤ node x (level t) - node y (level t))
    (hr : p ≤ node x (level t + 1) - node y (level t + 1)) :
    p ≤ curve x t - curve y t := by
  let u := (max 1 t - (2:ℝ)^level t) / 2^level t
  obtain ⟨ha,hb⟩ := level_bounds t
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr ha) (by positivity)
  have hv : 0 ≤ 1-u := by
    rw [pow_succ] at hb
    exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have h := add_le_add (mul_le_mul_of_nonneg_left hl hv) (mul_le_mul_of_nonneg_left hr hu)
  change p ≤ node x (level t) + u * (node x (level t + 1) - node x (level t)) -
    (node y (level t) + u * (node y (level t + 1) - node y (level t)))
  linarith only [h]

theorem amp_after (h : Rises x y m) {n : ℕ} (hn : (2 : ℝ)^m ≤ Real.log n) :
    amp y n ≤ amp x n := by
  have hl := level_iff.mpr (hn.trans (le_max_right 1 _))
  have hg : 0 ≤ curve x (log n) - curve y (log n) := by
    apply curve_gap
    · rw [node_gap h hl]
      positivity
    · rw [node_gap h (Nat.le_succ_of_le hl)]
      positivity
  unfold amp
  split
  · exact le_rfl
  · exact exp_le_exp.mpr (add_le_add_right (sub_nonneg.mp hg) _)

theorem amp_rises (h : Rises x y m) (p : ℝ) :
    ∀ᶠ n : ℕ in atTop, p * amp y n ≤ amp x n := by
  have ht : Tendsto (fun n : ℕ => level (log n)) atTop atTop :=
    tendsto_level.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (node_eventually h p)
  filter_upwards [ht.eventually_ge_atTop J] with n hn
  have hg := curve_gap (t := log n) (hJ _ hn) (hJ _ (Nat.le_succ_of_le hn))
  unfold amp
  split
  · simp
  · refine (mul_le_mul_of_nonneg_right (show p ≤ exp p by linarith [add_one_le_exp p])
      (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]
    linarith only [hg]

end IBWS.Interp
