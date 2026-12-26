module

public import IBWS.StrongSpec

@[expose] public section

/-! # Powers of the positive root of the modulus

The argument uses nonnegative exponents throughout, so no inverse or
injectivity of the original operator is required. -/
namespace IBWS

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem rootPower_nonneg (V : Op H) (m : ℕ) : 0 ≤ rootPower V m :=
  CFC.rpow_nonneg

theorem rootPower_pow (V : Op H) (m : ℕ) (hm : 0 < m) :
    (rootPower V m) ^ m = CFC.abs (V ^ m) := by
  have hp : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [← CFC.rpow_natCast _ m (rootPower_nonneg V m), rootPower,
    CFC.rpow_rpow_of_exponent_nonneg _ _ _ (inv_nonneg.mpr hp.le) hp.le (CFC.abs_nonneg _),
    inv_mul_cancel₀ hp.ne', CFC.rpow_one _ (CFC.abs_nonneg _)]

/-- The positive modulus of an operator preserves its norm on each vector. -/
theorem modulus_apply_norm (A : Op H) (v : H) : ‖CFC.abs A v‖ = ‖A v‖ := by
  have h : ContinuousLinearMap.adjoint (CFC.abs A) ∘L CFC.abs A =
      ContinuousLinearMap.adjoint A ∘L A := by
    change star (CFC.abs A) * CFC.abs A = star A * A
    rw [(IsSelfAdjoint.of_nonneg (CFC.abs_nonneg A)).star_eq, CFC.abs_mul_abs]
  rw [ContinuousLinearMap.apply_norm_eq_sqrt_inner_adjoint_left,
    ContinuousLinearMap.apply_norm_eq_sqrt_inner_adjoint_left A, h]

theorem rootPower_norm (V : Op H) (m : ℕ) (hm : 0 < m) (v : H) :
    ‖((rootPower V m)^m) v‖ = ‖(V^m) v‖ := by
  rw [rootPower_pow V m hm, modulus_apply_norm]

theorem rootPower_bound (V D : Op H) (n : ℕ → ℕ) (hd : D ∘L V = V ∘L D) :
    PowerBound (fun j => rootPower V (n j)) n D := by
  have hc : Commute D V := hd
  refine ⟨‖D‖, norm_nonneg _, ?_⟩
  intro j hj v
  rw [rootPower_norm V _ hj, rootPower_norm V _ hj]
  have e : (V ^ n j) (D v) = D ((V ^ n j) v) :=
    DFunLike.congr_fun (hc.pow_right (n j)).eq.symm v
  rw [e]
  exact D.le_opNorm _

end IBWS
