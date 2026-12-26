module

public import IBWS.Level
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # A global slope bound for dyadic interpolation

The bound on each affine piece is independent of its index. At a dyadic
node the adjacent formulas agree, so the intermediate lengths telescope.
-/

noncomputable section
namespace IBWS.Interp

variable {x : ℕ → ℝ} {s t : ℝ}

private theorem node_bound (hx : Bounded x) (j : ℕ) :
    |node x j| ≤ (1/1000) * 2^j := by
  have h : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [node, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1/1000) * (Real.sqrt 2)^j)]
  exact (mul_le_of_le_one_right (by positivity) (hx j)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h j) (by norm_num))

private theorem line_bound (hx : Bounded x) (j : ℕ) (hst : s ≤ t) :
    |line x j t - line x j s| ≤ 0.02 * (t - s) := by
  have hn : |node x (j+1) - node x j| ≤ 0.02 * 2^j := by
    obtain ⟨hl,hu⟩ := abs_le.mp (node_bound hx j)
    have hnext := node_bound hx (j+1)
    rw [pow_succ] at hnext
    obtain ⟨hl',hu'⟩ := abs_le.mp hnext
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have he : line x j t - line x j s = (t-s) / 2^j * (node x (j+1) - node x j) := by
    unfold line
    ring
  have hp : 0 ≤ (t-s) / 2^j := div_nonneg (sub_nonneg.mpr hst) (by positivity)
  rw [he,abs_mul,abs_of_nonneg hp]
  refine (mul_le_mul_of_nonneg_left hn hp).trans_eq ?_
  rw [mul_left_comm, div_mul_cancel₀ _ (by positivity)]

private theorem line_join (x : ℕ → ℝ) (j : ℕ) :
    line x (j+1) (2^(j+1)) = line x j (2^(j+1)) := by
  have h : (2:ℝ)^(j+1) - 2^j = 2^j := by rw [pow_succ]; ring
  rw [line, sub_self, zero_div, zero_mul, add_zero, line, h, div_self (by positivity),
    one_mul, add_sub_cancel]

private theorem line_chain (hx : Bounded x) {i j : ℕ} (hij : i ≤ j)
    (hs : s ≤ 2^(i+1)) (ht : 2^j ≤ t) (hst : s ≤ t) :
    |line x j t - line x i s| ≤ 0.02 * (t-s) := by
  induction j, hij using Nat.le_induction generalizing t with
  | base => exact line_bound hx i hst
  | succ j hij ih =>
    have hsj : s ≤ 2^(j+1) := hs.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have hleft := ih (t := 2^(j+1)) (pow_le_pow_right₀ (by norm_num) (by omega)) hsj
    have hright := line_bound hx (j+1) ht
    rw [line_join] at hright
    obtain ⟨ha,hb⟩ := abs_le.mp hleft
    obtain ⟨hc,hd⟩ := abs_le.mp hright
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The constant extension below the first dyadic node preserves the bound. -/
theorem curve_lipschitz (hx : Bounded x) {s t : ℝ} (hst : s ≤ t) :
    |curve x t - curve x s| ≤ 0.02 * (t-s) := by
  refine (line_chain hx (level_mono hst) (level_bounds s).2 (level_bounds t).1
    (max_le_max le_rfl hst)).trans ?_
  have h : max 1 t ≤ max 1 s + (t-s) :=
    max_le (by linarith [le_max_left (1:ℝ) s]) (by linarith [le_max_right (1:ℝ) s])
  linarith

end IBWS.Interp
