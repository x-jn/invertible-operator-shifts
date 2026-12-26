module

public import IBWS.Curve

@[expose] public section

/-! # Location and monotonicity of the dyadic interpolation segment -/

open Filter
namespace IBWS.Interp

/-- The segment number passes each threshold at exactly its dyadic node. -/
theorem level_iff {m : ℕ} {t : ℝ} : m ≤ level t ↔ (2:ℝ)^m ≤ max 1 t := by
  have hp : 0 < ⌊max 1 t⌋₊ := Nat.floor_pos.mpr (le_max_left _ _)
  rw [level, Nat.le_log_iff_pow_le Nat.one_lt_two hp.ne',
    Nat.le_floor_iff' (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)), Nat.cast_pow, Nat.cast_ofNat]

theorem level_bounds (t : ℝ) :
    (2:ℝ)^(level t) ≤ max 1 t ∧ max 1 t ≤ (2:ℝ)^(level t+1) := by
  refine ⟨level_iff.mp le_rfl, le_of_not_ge ?_⟩
  exact fun h => Nat.not_succ_le_self _ (level_iff.mpr h)

theorem level_mono : Monotone level := by
  intro s t h
  exact level_iff.mpr ((level_bounds s).1.trans (max_le_max le_rfl h))

theorem tendsto_level : Tendsto level atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [eventually_ge_atTop ((2:ℝ)^m)] with t ht
  exact level_iff.mpr (ht.trans (le_max_right _ _))

end IBWS.Interp
