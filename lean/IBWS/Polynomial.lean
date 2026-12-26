module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.Data.Nat.Choose.Bounds

/-! # Fixed coefficient bounds for products of two cut polynomials

The bounds use the multiplicative Mahler measure and the coefficient sup
norm. They are independent of the shift model and of all choices of fibres.
-/

public section

namespace IBWS
open Polynomial

theorem coeff_budget (P : Polynomial ℂ) (i d : ℕ) (hd : P.natDegree ≤ d) :
    ‖P.coeff i‖ ≤ (2 : ℝ)^d * P.mahlerMeasure := by
  refine (P.norm_coeff_le_choose_mul_mahlerMeasure i).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ P.mahlerMeasure_nonneg
  have h : P.natDegree.choose i ≤ 2 ^ d :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hd)
  exact_mod_cast h

theorem coeff_pair (P Q : Polynomial ℂ) (i j M : ℕ)
    (hp : P.natDegree ≤ 2*M) (hq : Q.natDegree ≤ 2*M) :
    ‖P.coeff i * Q.coeff j‖ ≤ (2 : ℝ)^(4*M) * (P*Q).mahlerMeasure := by
  rw [norm_mul]
  have hP := coeff_budget P i (2*M) hp
  have hQ := coeff_budget Q j (2*M) hq
  calc
    _ ≤ (2 : ℝ)^(2*M) * P.mahlerMeasure * ((2 : ℝ)^(2*M) * Q.mahlerMeasure) :=
      mul_le_mul hP hQ (norm_nonneg _) ((norm_nonneg _).trans hP)
    _ = _ := by
      rw [Polynomial.mahlerMeasure_mul, show 4*M = 2*M + 2*M by omega, pow_add]
      ring

/-- Upper bound supplied by a uniform estimate on all coefficients of the product. -/
theorem coeff_pair_sup (P Q : Polynomial ℂ) (i j M : ℕ) (δ : ℝ)
    (hp : P.natDegree ≤ 2*M) (hq : Q.natDegree ≤ 2*M)
    (hb : ∀ k : ℕ, ‖(P*Q).coeff k‖ ≤ δ) :
    ‖P.coeff i * Q.coeff j‖ ≤
      (2 : ℝ)^(4*M) * (Real.sqrt (((P*Q).natDegree : ℝ) + 1) * δ) := by
  refine (coeff_pair P Q i j M hp hq).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (P*Q).mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm.trans ?_
  obtain ⟨k, hk⟩ := (P*Q).exists_eq_supNorm
  exact mul_le_mul_of_nonneg_left (hk.trans_le (hb k)) (Real.sqrt_nonneg _)

end IBWS
