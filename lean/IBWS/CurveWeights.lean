module

public import IBWS.Torus
public import IBWS.WeightRatio
public import IBWS.Amplitude
public import IBWS.DProfile
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section

/-! # The interpolated weights on the continuous product

The positive tail is deterministic. On the negative tail the relative
power bound gives one modulus of decay for every point of the product.
-/

noncomputable section
open Filter Real MeasureTheory
open scoped Topology
namespace IBWS.Interp

private theorem weights_measurable (i : ℤ) : Measurable (fun y : Y => weights y i) := by
  have hn (j : ℕ) : Measurable (fun y : Y => node (digit y) j) :=
    measurable_const.mul (digit_measurable j)
  have hc (t : ℝ) : Measurable (fun y : Y => curve (digit y) t) :=
    (hn _).add (measurable_const.mul ((hn _).sub (hn _)))
  have ha (n : ℕ) : Measurable (fun y : Y => amp (digit y) n) := by
    by_cases h : n = 0
    · simp [amp,h]
    · simp only [amp, ite_eq_right h]
      exact (measurable_const.add (hc _)).exp
  exact ((ha _).sub measurable_const).exp

theorem edge_measurable (i : ℤ) : Measurable (edge i) :=
  (weights_measurable (i+1)).div (weights_measurable i)

theorem edge_bounds (i : ℤ) (y : Y) : exp (-2) ≤ edge i y ∧ edge i y ≤ 1 :=
  rho_edge (amp_profile (digit_bounded y)) d_profile i

theorem weights_uniform : UniformWeights weights := by
  refine ⟨fun _ _ => exp_pos _, weights_measurable, exp 2, exp_pos _, ?_⟩
  intro y i
  have hp : 0 < weights y i := exp_pos _
  obtain ⟨hl,hu⟩ := edge_bounds i y
  constructor
  · refine (div_le_one hp |>.mp hu).trans ?_
    exact le_mul_of_one_le_left hp.le (one_le_exp_iff.mpr (by norm_num))
  · rw [edge, exp_neg, le_div_iff₀ hp, inv_mul_le_iff₀ (exp_pos _)] at hl
    exact hl

private theorem amp_tail {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ y : Y, amp (digit y) (n+1) - amp (digit y) n ≤ ε := by
  have ht : Tendsto (fun n : ℕ => 2 * (n : ℝ) ^ (0.99 - 1 : ℝ)) atTop (𝓝 0) := by
    rw [show (0.99 - 1 : ℝ) = -(0.01 : ℝ) by norm_num]
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 0.01)).comp
        tendsto_natCast_atTop_atTop).const_mul 2
  filter_upwards [ht.eventually_lt_const hε, eventually_gt_atTop 0] with n hn hn0
  intro y
  rw [rpow_sub_one (by positivity : (n : ℝ) ≠ 0), ← mul_div_assoc] at hn
  exact ((amp_profile (digit_bounded y)).slope n hn0).trans
    ((div_le_div_of_nonneg_right (amp_uniform (digit_bounded y) hn0)
      (by positivity)).trans hn.le)

theorem edge_uniform : ∀ ε : ℝ, 0 < ε → ∀ᶠ i : ℤ in cofinite, ∀ y : Y, 1-ε ≤ edge i y := by
  intro ε hε
  obtain ⟨m, hm⟩ := eventually_atTop.mp (amp_tail hε)
  obtain ⟨n, hn⟩ := eventually_atTop.mp (d_profile.sublinear.eventually_lt_const hε)
  filter_upwards [(Set.finite_Icc (-(m : ℤ)) (n : ℤ)).eventually_cofinite_notMem] with i hi
  intro y
  unfold edge weights rho
  rw [← exp_sub]
  apply le_trans _ (add_one_le_exp _)
  rw [Set.mem_Icc] at hi
  by_cases h : i < 0
  · rw [show (-i).toNat = (-(i+1)).toNat + 1 by omega, show i.toNat = (i+1).toNat by omega]
    linarith only [hm (-(i+1)).toNat (by omega) y]
  · rw [show (i+1).toNat = i.toNat + 1 by omega, show (-i).toNat = (-(i+1)).toNat by omega]
    linarith only [d_profile.slope i.toNat (by omega), hn i.toNat (by omega)]

end IBWS.Interp
