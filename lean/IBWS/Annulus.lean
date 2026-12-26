module

public import IBWS.BasicsB
public import IBWS.Laurent
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Analytic estimates on the common annulus

A radial displacement at most `t ≤ 1/2` costs at most `2t` in logarithmic
radius. We use this on the full annulus for each factor and on the smaller
disk around one for the product. The two unit-circle lower bounds are
uniform in the tilt and need not be attained at the same point.
-/

noncomputable section
namespace IBWS
open Real

private theorem annulus_log {z : ℂ} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hz : |‖z‖ - 1| ≤ t) : z ≠ 0 ∧ |log ‖z‖| ≤ 2*t := by
  obtain ⟨hl, hu⟩ := abs_le.mp hz
  have hhalf : 1/2 ≤ ‖z‖ := by linarith
  have hpos : 0 < ‖z‖ := by linarith
  have hinv : ‖z‖⁻¹ ≤ 1 + 2*t := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    linarith [mul_le_mul_of_nonneg_left hhalf ht]
  refine ⟨norm_pos_iff.mp hpos, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [one_sub_inv_le_log_of_pos hpos]
  · linarith [log_le_sub_one_of_pos hpos]

/-- Both centred factors obey the same analytic and norm bounds. -/
theorem annulus_factor (F : ℤ → ℂ) (L M : ℕ) (c C : ℝ)
    (hc : 0 < c) (hc1 : c ≤ 1) (hC : 1 ≤ C)
    (hf : ∀ i : ℤ, |i| ≤ (M : ℤ) →
      ‖F i‖ ≤ C * exp (4 * L) * exp (-c * |(i : ℝ)|)) :
    (∀ z : ℂ, |‖z‖ - 1| ≤ c/8 → AnalyticAt ℂ (laurentCut F M) z) ∧
    (∀ z : ℂ, |‖z‖ - 1| ≤ c/8 → ‖laurentCut F M z‖ ≤ exp (upperB C L M)) := by
  have hlog (z : ℂ) (hz : |‖z‖ - 1| ≤ c/8) : z ≠ 0 ∧ |log ‖z‖| ≤ c := by
    obtain ⟨hne, hr⟩ := annulus_log (by positivity) (by linarith) hz
    exact ⟨hne, by linarith⟩
  refine ⟨fun z hz => laurentCut_analyticAt F M (hlog z hz).1, ?_⟩
  intro z hz
  obtain ⟨hne, hr⟩ := hlog z hz
  refine (laurentCut_bound F M z (C * exp (4 * L)) c hne hr hf).trans_eq ?_
  rw [upperB, exp_add, exp_add, exp_log (by positivity : 0 < 2 * (M : ℝ) + 1),
    exp_log (by linarith : 0 < C), mul_assoc]

/-- A product of centred cuts has rapidly decreasing modulus on the common disk. -/
theorem annulus_prod (F b : ℤ → ℂ) (L M : ℕ) (c C : ℝ)
    (hc : 0 < c) (hc1 : c ≤ 1) (hC : 1 ≤ C)
    (h : ∀ k : ℕ, ‖(cutPoly F M * cutPoly b M).coeff k‖ ≤ C * exp (16 * L - c * M)) :
    ∀ z : ℂ, ‖z-1‖ ≤ c/16 → ‖laurentCut F M z * laurentCut b M z‖ ≤ exp (prodB C L M c) := by
  intro z hz
  have hrad : |‖z‖ - 1| ≤ c/16 := by
    have h' := abs_norm_sub_norm_le z 1
    rw [norm_one] at h'
    exact h'.trans hz
  obtain ⟨hne, hr⟩ := annulus_log (by positivity) (by linarith) hrad
  calc
    _ ≤ (4 * (M : ℝ) + 1) * (C * exp (16 * L - c * M)) * exp (2 * M * (c/8)) :=
      laurentCut_mul_bound F b M z _ (c/8) hne (by linarith) h
    _ = exp (log (4 * (M : ℝ) + 1) + log C + (16 * L - c * M) + 2 * M * (c/8)) := by
      rw [exp_add, exp_add, exp_add, exp_log (by positivity : 0 < 4 * (M : ℝ) + 1),
        exp_log (by linarith : 0 < C)]
      ac_rfl
    _ = exp (prodB C L M c) := by unfold prodB; congr 1; ring

private theorem tilted_point (F : ℤ → ℂ) (M : ℕ) (a : ℤ) (c D : ℝ)
    (hc : 0 < c) (hc1 : c ≤ 1) (ha : F a ≠ 0) (hm : |a| ≤ (M : ℤ))
    (hD : |(a : ℝ)| - log ‖F a‖ ≤ D) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ exp (-D) ≤ ‖laurentCut (tilt F c) M z‖ := by
  obtain ⟨z, hz, hv⟩ := laurentCut_point (tilt F c) M a hm
  have hca : c * (a : ℝ) ≤ |(a : ℝ)| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hc.le).trans
      (mul_le_of_le_one_left (abs_nonneg _) hc1)
  refine ⟨z, hz, le_trans ?_ hv⟩
  calc
    exp (-D) ≤ exp (log ‖F a‖ + -c * a) := exp_le_exp.mpr (by linarith)
    _ = ‖tilt F c a‖ := by
      rw [tilt, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _),
        exp_add, exp_log (norm_pos_iff.mpr ha)]

/-- A common loss and a common minimum cut size work for both nonzero
coefficients, simultaneously for every allowed tilt. -/
theorem annulus_good {F b : ℤ → ℂ} (hne : ∃ a d, F a * b d ≠ 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ N : ℕ, ∀ M ≥ N, ∀ c : ℝ, 0 < c → c ≤ 1 →
      (∃ z : ℂ, ‖z‖ = 1 ∧ exp (-D) ≤ ‖laurentCut (tilt F c) M z‖) ∧
      (∃ z : ℂ, ‖z‖ = 1 ∧ exp (-D) ≤ ‖laurentCut (tilt b c) M z‖) := by
  obtain ⟨a, d, had⟩ := hne
  obtain ⟨ha, hd⟩ := mul_ne_zero_iff.mp had
  let A := |(a : ℝ)| - log ‖F a‖
  let B := |(d : ℝ)| - log ‖b d‖
  refine ⟨max 0 (max A B), le_max_left _ _, max a.natAbs d.natAbs, ?_⟩
  intro M hm c hc hc1
  constructor
  · exact tilted_point F M a c _ hc hc1 ha (by rw [abs_le]; omega)
      ((le_max_left A B).trans (le_max_right _ _))
  · exact tilted_point b M d c _ hc hc1 hd (by rw [abs_le]; omega)
      ((le_max_right A B).trans (le_max_right _ _))

end IBWS
