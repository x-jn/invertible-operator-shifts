module

public import IBWS.Truncate
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Polynomial.Fourier
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Polynomial

/-! # Laurent cuts on an annulus

The lower estimate is supplied by Parseval on the unit circle. For the upper
estimate we undo the common shift of the two factors, keeping the exponents
in the symmetric interval from `-2*M` to `2*M`.
-/

@[expose] public section
noncomputable section

namespace IBWS

/-- The symmetric Laurent cut at radius `M` in the index set. -/
def laurentCut (F : ℤ → ℂ) (M : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ Finset.Icc (-(M : ℤ)) M, F i * z ^ i

theorem laurentCut_analyticAt (F : ℤ → ℂ) (M : ℕ) {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (laurentCut F M) z := by
  unfold laurentCut
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  exact analyticAt_const.fun_mul (analyticAt_id.fun_zpow hz)

/-- Some point of the unit circle realizes at least the norm of any prescribed
coefficient. The polynomial may be zero. -/
theorem exists_eval_unit_ge_coeff (P : Polynomial ℂ) (k : ℕ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖P.coeff k‖ ≤ ‖P.eval z‖ := by
  have hs : (Metric.sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  have hc : Continuous (fun z : ℂ => ‖P.eval z‖ ^ 2) := P.continuous.norm.pow 2
  obtain ⟨z, hz, hmax⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn hs hc.continuousOn
  refine ⟨z, by simpa [Metric.mem_sphere] using hz, le_of_sq_le_sq ?_ (norm_nonneg _)⟩
  calc
    ‖P.coeff k‖ ^ 2 ≤ ∑ i ∈ P.support, ‖P.coeff i‖ ^ 2 := by
      by_cases h : k ∈ P.support
      · exact Finset.single_le_sum (f := fun i => ‖P.coeff i‖ ^ 2)
          (fun _ _ => sq_nonneg _) h
      · have hk : P.coeff k = 0 := not_ne_iff.mp (mt Polynomial.mem_support_iff.mpr h)
        rw [hk, norm_zero, zero_pow (by decide : 2 ≠ 0)]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    _ = Real.circleAverage (fun w => ‖P.eval w‖ ^ 2) 0 1 := P.sum_sq_norm_coeff_eq_circleAverage
    _ ≤ ‖P.eval z‖ ^ 2 := by
      apply Real.circleAverage_mono_on_of_le_circle hc.continuousOn.circleIntegrable'
      intro w hw
      exact hmax (by simpa only [abs_one] using hw : w ∈ Metric.sphere (0 : ℂ) 1)

theorem laurentCut_point (F : ℤ → ℂ) (M : ℕ) (i : ℤ) (hi : |i| ≤ (M : ℤ)) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖F i‖ ≤ ‖laurentCut F M z‖ := by
  obtain ⟨z, hz, h⟩ := exists_eval_unit_ge_coeff (cutPoly F M) (i + M).toNat
  have hz' : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ one_ne_zero)
  rw [cutPoly_coeff F M i hi, cutPoly_eval F M z hz', norm_mul, norm_pow, hz, one_pow, one_mul] at h
  exact ⟨z, hz, h⟩

/-- The ordinary polynomial associated to the cut of the product. -/
theorem cutPoly_mul (F b : ℤ → ℂ) (M : ℕ) :
    cutPoly F M * cutPoly b M =
    cutPoly (fun p => ((cutPoly F M) * (cutPoly b M)).coeff (p + 2*(M : ℤ)).toNat)
      (2*M) := by
  ext k
  rw [cutPoly_coeff_nat]
  split
  · rw [show ((k : ℤ) - ↑(2*M : ℕ) + 2*(M : ℤ)).toNat = k by omega]
  · have hd := Polynomial.natDegree_mul_le_of_le (cutPoly_degree F M) (cutPoly_degree b M)
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd (by omega))

/-- Product as a Laurent cut. This formula involves neither a limit nor an
infinite expansion of either factor. -/
theorem laurentCut_mul (F b : ℤ → ℂ) (M : ℕ) (z : ℂ) (hz : z ≠ 0) :
    laurentCut F M z * laurentCut b M z =
    laurentCut (fun p => ((cutPoly F M) * (cutPoly b M)).coeff (p + 2*(M : ℤ)).toNat)
      (2*M) z := by
  have h := congrArg (Polynomial.eval z) (cutPoly_mul F b M)
  rw [Polynomial.eval_mul, cutPoly_eval F M z hz, cutPoly_eval b M z hz,
    cutPoly_eval _ (2*M) z hz, show z ^ (2*M) = z^M * z^M by rw [two_mul, pow_add],
    mul_mul_mul_comm] at h
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero M hz) (pow_ne_zero M hz)) h

/-- Sum a pointwise bound over the entire cut, including both endpoints. -/
theorem laurentCut_bound_of_terms (F : ℤ → ℂ) (M : ℕ) (z : ℂ) (K : ℝ)
    (h : ∀ i : ℤ, |i| ≤ (M : ℤ) → ‖F i‖ * ‖z‖ ^ i ≤ K) :
    ‖laurentCut F M z‖ ≤ (2 * (M : ℝ) + 1) * K := by
  calc
    ‖laurentCut F M z‖ ≤ ∑ _i ∈ Finset.Icc (-(M : ℤ)) M, K := by
      refine norm_sum_le_of_le _ fun i hi => ?_
      rw [norm_mul, norm_zpow]
      exact h i (abs_le.mpr (Finset.mem_Icc.mp hi))
    _ = (2 * (M : ℝ) + 1) * K := by
      rw [Finset.sum_const, nsmul_eq_mul, Int.card_Icc,
        show ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 by omega]
      push_cast
      rfl

/-- Control each signed power by the width of the annulus in logarithmic radius. -/
theorem zpow_le_exp_abs {z : ℂ} {r : ℝ} (hz : z ≠ 0) (hr : |Real.log ‖z‖| ≤ r) (i : ℤ) :
    ‖z‖ ^ i ≤ Real.exp (r * |(i : ℝ)|) := by
  rw [← Real.exp_log (zpow_pos (norm_pos_iff.mpr hz) i), Real.log_zpow, Real.exp_le_exp]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hr (abs_nonneg _)

/-- Exponential decay of the centred coefficients compensates for the
growth of powers throughout a logarithmic annulus. -/
theorem laurentCut_bound (F : ℤ → ℂ) (M : ℕ) (z : ℂ) (U r : ℝ)
    (hz : z ≠ 0) (hr : |Real.log ‖z‖| ≤ r)
    (hF : ∀ i : ℤ, |i| ≤ (M : ℤ) → ‖F i‖ ≤ U * Real.exp (-r * |(i : ℝ)|)) :
    ‖laurentCut F M z‖ ≤ (2 * (M : ℝ) + 1) * U := by
  refine laurentCut_bound_of_terms F M z U ?_
  intro i hi
  calc
    ‖F i‖ * ‖z‖ ^ i ≤ U * Real.exp (-r * |(i : ℝ)|) * Real.exp (r * |(i : ℝ)|) :=
      mul_le_mul (hF i hi) (zpow_le_exp_abs hz hr i) (zpow_nonneg (norm_nonneg _) i)
        ((norm_nonneg _).trans (hF i hi))
    _ = U := by rw [neg_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- The product only pays for the largest possible signed exponent `2*M`. -/
theorem laurentCut_mul_bound (F b : ℤ → ℂ) (M : ℕ) (z : ℂ) (U r : ℝ)
    (hz : z ≠ 0) (hr : |Real.log ‖z‖| ≤ r)
    (h : ∀ k : ℕ, ‖((cutPoly F M) * (cutPoly b M)).coeff k‖ ≤ U) :
    ‖laurentCut F M z * laurentCut b M z‖ ≤
      (4 * (M : ℝ) + 1) * U * Real.exp (2 * M * r) := by
  rw [laurentCut_mul F b M z hz, mul_assoc, mul_comm (2 * (M : ℝ)) r]
  have h4 : (4 : ℝ) * M = 2 * ((2*M : ℕ) : ℝ) := by push_cast; ring
  rw [h4]
  refine laurentCut_bound_of_terms _ _ _ _ ?_
  intro i hi
  have hi' : |(i : ℝ)| ≤ 2 * M := by exact_mod_cast hi
  have he := (zpow_le_exp_abs hz hr i).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi' ((abs_nonneg _).trans hr)))
  exact mul_le_mul (h _) he (zpow_nonneg (norm_nonneg _) i) ((norm_nonneg _).trans (h 0))

end IBWS
