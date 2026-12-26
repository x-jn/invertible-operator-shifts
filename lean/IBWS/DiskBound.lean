module

public import IBWS.DiscreteScale
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Uniform disk bound for a discrete growth scale

The slope reserved in the definition of the scale leaves a summable
geometric factor even at the outer edge of the disk. -/

open Real
namespace IBWS.Interp

variable {a : ℕ → ℝ} {b : ℕ → ℂ} {C t : ℝ} {z : ℂ}

private theorem radial_term (hm : Major a b C) (ha : Regular a)
    (ht : 0 < t) (ht' : t ≤ 1) (hz : ‖z‖ ≤ 1-t/8) (j : ℕ) :
    ‖b j * z^j‖ ≤ exp (C + scale a t) * (1-t/16)^j := by
  have hr : 0 ≤ 1-t/16 := by linarith
  have hq : ‖z‖ ≤ exp (-(t/32)) * (1-t/16) := by
    apply hz.trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp (-(t/32))) hr)
    nlinarith
  rw [norm_mul, norm_pow]
  calc
    _ ≤ exp (C + a j) * (exp (-(t/32)) * (1-t/16))^j :=
      mul_le_mul (hm j) (pow_le_pow_left₀ (norm_nonneg _) hq j)
        (pow_nonneg (norm_nonneg _) _) (exp_pos _).le
    _ ≤ _ := by
      rw [mul_pow, ← mul_assoc, ← exp_natCast_mul, ← exp_add]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr j)
      exact exp_le_exp.mpr (by linarith [ha.le_scale ht j])

/-- The constant multiplying the growth scale is independent of the additive
coefficient bound. This also applies to products with very small coefficients. -/
theorem Major.disk (hm : Major a b C) (ha : Regular a)
    (ht : 0 < t) (ht' : t ≤ 1) (hz : ‖z‖ ≤ 1-t/8) :
    ‖series b z‖ ≤ exp (C + 200*scale a t) := by
  have hr : 0 ≤ 1-t/16 := by linarith
  have hs := (hasSum_geometric_of_lt_one hr (by linarith)).mul_left (exp (C+scale a t))
  refine (tsum_of_norm_bounded hs (radial_term hm ha ht ht' hz)).trans ?_
  rw [sub_sub_cancel, inv_div,
    show C+200*scale a t = (C+scale a t) + 199*scale a t by ring, exp_add (C+scale a t)]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  apply le_trans _ (add_one_le_exp _)
  rw [show 16/t = 16*(1/t) by ring]
  linarith [one_div_pos.mpr ht, ha.scale_lower ht ht']

end IBWS.Interp
