module

public import IBWS.BasicsB

@[expose] public section

/-! # Block lengths and slopes for the slowly varying example

After the initial block, the next endpoint is the square of the current one.
This suffices both for vanishing slopes and for unbounded cost on a single
block. -/

open Filter Topology
namespace IBWS

theorem edgeB_zero : edgeB 0 = 0 := rfl

theorem edgeB_square {j : ℕ} (hj : 1 ≤ j) : edgeB (j+1) = (edgeB j)^2 := by
  cases j with
  | zero => omega
  | succ j => rw [edgeB, edgeB, pow_succ 2 (j + 1), pow_mul]

theorem edgeB_ge_two {j : ℕ} (hj : 1 ≤ j) : 2 ≤ edgeB j :=
  (show 2 ≤ edgeB 1 by decide).trans (edgeB_strict.monotone hj)

theorem edgeB_double (j : ℕ) : 2 * edgeB j ≤ edgeB (j+1) := by
  by_cases hj : 1 ≤ j
  · rw [edgeB_square hj, sq]
    exact Nat.mul_le_mul_right _ (edgeB_ge_two hj)
  · rw [show j = 0 by omega, edgeB_zero, mul_zero]
    exact Nat.zero_le _

theorem edgeB_log_pos (j : ℕ) : 0 < Real.log (edgeB (j+1) : ℝ) := by
  apply Real.log_pos
  exact_mod_cast (show 1 < edgeB (j+1) from edgeB_ge_two (by omega))

variable {ε : ℝ}

theorem cB_pos (hε : 0 < ε) (j : ℕ) : 0 < cB ε j :=
  lt_min hε (div_pos (by norm_num) (edgeB_log_pos j))

theorem cB_le (ε : ℝ) (j : ℕ) : cB ε j ≤ ε := min_le_left _ _

theorem cB_anti (ε : ℝ) : Antitone (cB ε) := by
  intro i j hij
  refine min_le_min le_rfl (div_le_div_of_nonneg_left (by norm_num) (edgeB_log_pos i)
    (Real.log_le_log ?_ ?_))
  · exact_mod_cast (show 0 < edgeB (i+1) by have := edgeB_ge_two (j := i+1) (by omega); omega)
  · exact_mod_cast edgeB_strict.monotone (Nat.succ_le_succ hij)

private theorem rate_limit :
    Tendsto (fun j => 10000 / Real.log (edgeB (j+1) : ℝ)) atTop (𝓝 0) := by
  have he : Tendsto (fun j => (edgeB (j+1) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (edgeB_strict.tendsto_atTop.comp (tendsto_add_atTop_nat 1))
  exact (Real.tendsto_log_atTop.comp he).const_div_atTop 10000

theorem cB_eventually (hε : 0 < ε) :
    ∀ᶠ j in atTop, cB ε j = 10000 / Real.log (edgeB (j+1) : ℝ) := by
  filter_upwards [rate_limit.eventually (gt_mem_nhds hε)] with j hj
  exact min_eq_right (le_of_lt hj)

theorem cB_tendsto (hε : 0 < ε) : Tendsto (cB ε) atTop (𝓝 0) :=
  rate_limit.congr' ((cB_eventually hε).mono fun _ hj => hj.symm)

/-- Even though the slopes vanish, the accumulated slope on a whole block
eventually dominates the preceding endpoint. -/
theorem cB_cost (hε : 0 < ε) :
    Tendsto (fun j => cB ε j * ((edgeB (j+1):ℝ) - edgeB j)) atTop atTop := by
  have he : Tendsto (fun j => (edgeB j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp edgeB_strict.tendsto_atTop
  refine tendsto_atTop_mono' atTop ?_ he
  filter_upwards [cB_eventually hε, eventually_ge_atTop 1] with j hj hj1
  have hL : (2:ℝ) ≤ edgeB j := by exact_mod_cast edgeB_ge_two hj1
  have hlog := Real.log_le_sub_one_of_pos (show (0:ℝ) < edgeB j by linarith)
  rw [hj, div_mul_eq_mul_div, le_div_iff₀ (edgeB_log_pos j),
    edgeB_square hj1, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) (edgeB j))]

end IBWS
