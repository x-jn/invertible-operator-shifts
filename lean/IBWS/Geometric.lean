module

public import IBWS.StrongSpec
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

@[expose] public section

/-! # Geometric means of commuting positive edge operators -/

noncomputable section
open NormedSpace
namespace IBWS

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem meanLog_sa (F : ℕ → Op H) (m : ℕ) : IsSelfAdjoint (meanLog F m) := by
  unfold meanLog
  exact IsSelfAdjoint.smul (star_trivial _) (isSelfAdjoint_sum _ fun _ _ => .log)

theorem geometric_nonneg (F : ℕ → Op H) (m : ℕ) : 0 ≤ geometric F m :=
  (meanLog_sa F m).exp_nonneg

variable {a b : ℝ} {F : ℕ → Op H}

omit [CompleteSpace H] in
theorem InBand.strictlyPositive {X : Op H} (h : InBand a b X) (ha : 0 < a) :
    IsStrictlyPositive X := by
  refine IsUnit.isStrictlyPositive ((spectrum.zero_notMem_iff ℝ).mp ?_) h.1
  exact fun hz => ha.not_ge (h.2 hz).1

private theorem exp_sum_log (ha : 0 < a) (hb : ∀ i, InBand a b (F i))
    (hc : ∀ i j, Commute (F i) (F j)) (m : ℕ) :
    exp (∑ r ∈ Finset.range m, CFC.log (F r)) = transport F m := by
  let +nondep : NormedAlgebra ℚ (Op H) := .restrictScalars ℚ ℂ (Op H)
  induction m with
  | zero => simp [transport]
  | succ m ih =>
    have hcom : Commute (CFC.log (F m)) (∑ r ∈ Finset.range m, CFC.log (F r)) :=
      Commute.sum_right _ _ _ fun r _ => ((hc r m).cfc_real Real.log).symm.cfc_real Real.log
    rw [Finset.sum_range_succ, add_comm, exp_add_of_commute hcom,
      CFC.exp_log _ ((hb m).strictlyPositive ha), ih, transport]

/-- Taking the power cancels the averaging factor and recovers the ordered transport. -/
theorem geometric_pow (ha : 0 < a) (hb : ∀ i, InBand a b (F i))
    (hc : ∀ i j, Commute (F i) (F j)) (m : ℕ) (hm : 0 < m) :
    geometric F m ^ m = transport F m := by
  let +nondep : NormedAlgebra ℚ (Op H) := .restrictScalars ℚ ℂ (Op H)
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [geometric, ← exp_nsmul, meanLog, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hm']
  exact exp_sum_log ha hb hc m

end IBWS
