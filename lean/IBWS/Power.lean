module

public import IBWS.Common
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

/-! # Powers of a shift and its adjoint

An input at coordinate `i` travels to `i+n` under the shift and to `i-n`
under its adjoint. The two coefficient products telescope in opposite
directions. Both identities hold for arbitrary vectors.
-/

noncomputable section
open MeasureTheory
open ContinuousLinearMap (adjoint)

namespace IBWS

variable {α : Type} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℤ → ℝ} {T : V₂ μ →L[ℂ] V₂ μ}

/-- The adjoint acts by the same real weights and the reverse displacement. -/
theorem adjoint_coord (hT : Realizes T w 1) (f : V₂ μ) (i : ℤ) :
    ∀ᵐ x ∂μ, (adjoint T f i) x = ((w x (i+1) / w x i : ℝ) : ℂ) * (f (i+1)) x := by
  let A (v : H₂ μ) : H₂ μ := T (lp.single 2 i v) (i+1)
  have hA (v : H₂ μ) : ∀ᵐ x ∂μ, (A v) x = ((w x (i+1) / w x i : ℝ) : ℂ) * v x := by
    simpa only [A, lp.single_apply_self, one_mul] using hT (lp.single 2 i v) i
  have hsingle (v : H₂ μ) : T (lp.single 2 i v) = lp.single 2 (i+1) (A v) := by
    apply lp.ext
    funext j
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, j = k+1 := ⟨j-1, by omega⟩
    by_cases hk : k = i
    · subst k
      rw [lp.single_apply_self]
    · rw [lp.single_apply_ne _ _ _ (show k+1 ≠ i+1 by omega)]
      apply Lp.eq_zero_iff_ae_eq_zero.mpr
      filter_upwards [hT (lp.single 2 i v) k, Lp.coeFn_zero ℂ 2 μ] with x hx hz
      rw [hx, lp.single_apply_ne _ _ _ hk, hz, Pi.zero_apply, mul_zero]
  have he : adjoint T f i = A (f (i+1)) := by
    apply ext_inner_left ℂ
    intro v
    rw [← lp.inner_single_left (𝕜 := ℂ) i v (adjoint T f),
      ContinuousLinearMap.adjoint_inner_right, hsingle, lp.inner_single_left]
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hA v, hA (f (i+1))] with x h₁ h₂
    rw [h₁, h₂, ← smul_eq_mul, ← smul_eq_mul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
  rw [he]
  exact hA _

theorem shift_pow_coord (hw : UniformWeights w) (hT : Realizes T w 1)
    (f : V₂ μ) (i : ℤ) (n : ℕ) :
    ∀ᵐ x ∂μ, ((T ^ n) f (i + n)) x = ((w x (i+n) / w x i : ℝ) : ℂ) * (f i) x := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, add_zero]
    exact .of_forall fun x => by rw [div_self (hw.1 x i).ne', Complex.ofReal_one, one_mul]; rfl
  | succ n ih =>
    rw [pow_succ', Nat.cast_succ, ← add_assoc]
    change ∀ᵐ x ∂μ, (T ((T ^ n) f) (i + n + 1)) x = _
    filter_upwards [hT ((T ^ n) f) (i+n), ih] with x hx h
    rw [hx, h, one_mul, ← mul_assoc, ← Complex.ofReal_mul, div_mul_div_cancel₀ (hw.1 x _).ne']

theorem adjoint_pow_coord (hw : UniformWeights w) (hT : Realizes T w 1)
    (f : V₂ μ) (i : ℤ) (n : ℕ) :
    ∀ᵐ x ∂μ, ((adjoint T ^ n) f (i - n)) x =
      ((w x i / w x (i-n) : ℝ) : ℂ) * (f i) x := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, sub_zero]
    exact .of_forall fun x => by rw [div_self (hw.1 x i).ne', Complex.ofReal_one, one_mul]; rfl
  | succ n ih =>
    rw [pow_succ', Nat.cast_succ]
    change ∀ᵐ x ∂μ, (adjoint T ((adjoint T ^ n) f) (i - (n+1 : ℤ))) x = _
    filter_upwards [adjoint_coord hT ((adjoint T ^ n) f) (i - (n+1 : ℤ)), ih] with x hx h
    rw [hx, show i - (n + 1 : ℤ) + 1 = i - n by omega, h, ← mul_assoc, ← Complex.ofReal_mul,
      mul_comm (_ / _ : ℝ) (_ / _), div_mul_div_cancel₀ (hw.1 x _).ne']

end IBWS
