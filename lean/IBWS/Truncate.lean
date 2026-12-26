module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! # Finite bilateral cuts

The index shift is performed on integers before taking the natural exponent.
Only indices in the closed cut occur in the polynomial. -/

@[expose] public section

namespace IBWS
open Polynomial

/-- Multiply a Laurent cut by `X^M` to obtain an ordinary polynomial. -/
noncomputable def cutPoly (F : ℤ → ℂ) (M : ℕ) : Polynomial ℂ :=
  ∑ i ∈ Finset.Icc (-(M : ℤ)) M, C (F i) * Polynomial.X ^ (i + M).toNat

theorem cutPoly_coeff (F : ℤ → ℂ) (M : ℕ) (i : ℤ) (hi : |i| ≤ (M : ℤ)) :
    (cutPoly F M).coeff (i + M).toNat = F i := by
  have hi' := abs_le.mp hi
  rw [cutPoly, finsetSum_coeff, Finset.sum_eq_single_of_mem i (Finset.mem_Icc.mpr hi')]
  · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro j hj hji
    rw [Finset.mem_Icc] at hj
    rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]

theorem cutPoly_degree (F : ℤ → ℂ) (M : ℕ) : (cutPoly F M).natDegree ≤ 2*M := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [cutPoly, finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_Icc] at hi
  rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]

/-- A coefficient on the full natural-number axis, with zeros beyond the cut. -/
theorem cutPoly_coeff_nat (F : ℤ → ℂ) (M k : ℕ) :
    (cutPoly F M).coeff k = if k ≤ 2*M then F ((k : ℤ) - M) else 0 := by
  split
  · have h := cutPoly_coeff F M (k - (M : ℤ)) (by rw [abs_le]; omega)
    simpa using h
  · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (cutPoly_degree F M) (by omega))

/-- Multiplication retains exactly the pairs in the two-sided cut. -/
theorem cutPoly_mul_coeff (F b : ℤ → ℂ) (M k : ℕ) :
    ((cutPoly F M) * (cutPoly b M)).coeff k =
      ∑' i : ℤ, if |i| ≤ (M : ℤ) ∧ |((k : ℤ) - 2*M) - i| ≤ (M : ℤ)
        then F i * b (((k : ℤ) - 2*M) - i) else 0 := by
  rw [tsum_eq_sum (s := Finset.Icc (-(M : ℤ)) M)]
  · rw [cutPoly, Finset.sum_mul, finsetSum_coeff]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', cutPoly_coeff_nat]
    by_cases h : |((k : ℤ) - 2*M) - i| ≤ (M : ℤ)
    · have hl := abs_le.mp h
      rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left ⟨abs_le.mpr hi, h⟩]
      rw [show ((k - (i + M).toNat : ℕ) : ℤ) - M = ((k : ℤ) - 2*M) - i by omega]
    · have h' : ¬ (|i| ≤ (M : ℤ) ∧ |((k : ℤ) - 2*M) - i| ≤ (M : ℤ)) := fun hh => h hh.2
      rw [ite_eq_right h']
      rw [abs_le] at h
      split_ifs <;> first | omega | exact mul_zero _
  · intro i hi
    rw [Finset.mem_Icc] at hi
    exact ite_eq_right fun h => hi (abs_le.mp h.1)

/-- At a nonzero argument we may undo the shift in the Laurent exponents. -/
theorem cutPoly_eval (F : ℤ → ℂ) (M : ℕ) (z : ℂ) (hz : z ≠ 0) :
    (cutPoly F M).eval z =
      z ^ M * ∑ i ∈ Finset.Icc (-(M : ℤ)) M, F i * z ^ i := by
  rw [cutPoly, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_Icc] at hi
  have he : z ^ (i + M).toNat = z ^ i * z ^ M := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_add₀ hz, zpow_natCast]
  rw [eval_mul, eval_C, eval_pow, eval_X, he]
  ac_rfl

end IBWS
