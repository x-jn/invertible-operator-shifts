module

public import IBWS.DirectSpec

@[expose] public section

/-! # Transporting a lower bound along a short arc -/

noncomputable section
open Real Filter Metric
open scoped Topology
namespace IBWS.Interp.Direct

private theorem chord_le (x y : ℝ) :
    ‖Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I)‖ ≤ |x-y| := by
  have he : Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I) =
      (Complex.exp (Complex.I * ((x-y : ℝ) : ℂ)) - 1) * Complex.exp (y * Complex.I) := by
    rw [sub_mul, one_mul, ← Complex.exp_add, Complex.ofReal_sub]
    congr 2
    ring
  rw [he, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := x-y)

private theorem arc_chain {f : ℂ → ℂ} {t U B : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1) (hU : 0 ≤ U) (hB : 0 ≤ B)
    (ha : ∀ z, Belt t z → AnalyticAt ℂ f z) (hb : ∀ z, Belt t z → ‖f z‖ ≤ exp U)
    (a : ℕ → ℂ) (hunit : ∀ i, ‖a i‖ = 1) (hstep : ∀ i, ‖a (i+1) - a i‖ ≤ t/8)
    (hl : Low f t B (a 0)) (n : ℕ) :
    ∃ q : ℂ, ‖q - rad t (a n)‖ ≤ t/8 ∧ exp (U - 7^n * (U+B)) ≤ ‖f q‖ := by
  induction n with
  | zero =>
    obtain ⟨q, hq, hv⟩ := hl
    exact ⟨q, hq, by simpa using hv⟩
  | succ n ih =>
    obtain ⟨q, hq, hv⟩ := ih
    let d := rad t (a (n+1))
    have hd : ‖d‖ = 1-t := by
      rw [show d = rad t (a (n+1)) from rfl, rad, norm_mul,
        Complex.norm_of_nonneg (sub_nonneg.mpr ht'), hunit, mul_one]
    have hmove : ‖d - rad t (a n)‖ ≤ t/8 := by
      dsimp only [d, rad]
      rw [← mul_sub, norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr ht')]
      exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ht.le)).trans (hstep n)
    have hdq : ‖d - q‖ ≤ t/4 := by
      have h := dist_triangle d (rad t (a n)) q
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_sub_rev (rad t (a n)) q] at h
      linarith only [h, hq, hmove]
    have hinside (z : ℂ) (hz : ‖z - q‖ ≤ ‖d - q‖) : Belt t z := by
      have h := dist_triangle z q d
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_sub_rev q d] at h
      have hr := abs_le.mp (abs_norm_sub_norm_le z d)
      constructor <;> linarith only [h, hz, hdq, hd, hr.1, hr.2, ht]
    obtain ⟨r, hr, hv'⟩ := rotate_good (q := q) (d := d) (K := 7^n * (U+B)) (by positivity)
      (fun z hz => ha z (hinside z hz)) (fun z hz => hb z (hinside z hz)) hv
    refine ⟨r, ?_, ?_⟩
    · change ‖r - d‖ ≤ t/8
      linarith only [hr, hdq]
    · rw [pow_succ', mul_assoc]
      exact hv'

private theorem arc_cost {t : ℝ} (ht : 0 < t) :
    (7 : ℝ) ^ ⌈1/(20000*t)⌉₊ ≤ exp (3 + 1/(10000*t)) := by
  have h7 : (7 : ℝ) ≤ exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    nlinarith [exp_one_gt_d9]
  refine (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7) h7 _).trans ?_
  rw [← exp_natCast_mul, exp_le_exp]
  have h : (1/(20000*t) + 1) * 2 ≤ 3 + 1/(10000*t) := by
    field_simp
    linarith
  linarith only [h, Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/(20000*t))]

/-- Subdivide the arc into chords of length at most `t/8`. Each rotation
keeps the witness within `t/8` of the next center. -/
theorem arc {f : ℂ → ℂ} {x y t U B : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1/16) (hU : 0 ≤ U) (hB : 0 ≤ B)
    (hxy : |x-y| ≤ 1/1000000)
    (ha : ∀ z, Belt t z → AnalyticAt ℂ f z) (hb : ∀ z, Belt t z → ‖f z‖ ≤ exp U)
    (hl : Low f t B (Complex.exp (x * Complex.I))) :
    Low f t (exp (3 + 1/(10000*t)) * (U+B)) (Complex.exp (y * Complex.I)) := by
  let n := ⌈1/(20000*t)⌉₊
  have hn : 1/(20000*t) ≤ n := Nat.le_ceil _
  have hn0 : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hn
  have hδ : |(x-y) / n| ≤ t/8 := by
    rw [abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
    linarith only [hxy, (div_le_iff₀ (by positivity : 0 < 20000*t)).mp hn]
  let a (i : ℕ) := Complex.exp (((x - i * ((x-y) / n) : ℝ) : ℂ) * Complex.I)
  have h0 : a 0 = Complex.exp (x * Complex.I) := by
    simp only [a, Nat.cast_zero, zero_mul, sub_zero]
  have hend : a n = Complex.exp (y * Complex.I) := by
    simp only [a, mul_div_cancel₀ _ hn0.ne', sub_sub_cancel]
  have hstep (i : ℕ) : ‖a (i+1) - a i‖ ≤ t/8 := by
    refine (chord_le _ _).trans ?_
    rw [Nat.cast_add, Nat.cast_one,
      show x - ((i : ℝ) + 1) * ((x-y) / n) - (x - i * ((x-y) / n)) =
        -((x-y) / n) by ring, abs_neg]
    exact hδ
  obtain ⟨q, hq, hv⟩ := arc_chain ht (by linarith) hU hB ha hb a
    (fun _ => Complex.norm_exp_ofReal_mul_I _) hstep (by rwa [h0]) n
  rw [hend] at hq
  refine ⟨q, hq, (exp_le_exp.mpr ?_).trans hv⟩
  have hc : (7 : ℝ)^n ≤ exp (3 + 1/(10000*t)) := arc_cost ht
  linarith only [hU, mul_le_mul_of_nonneg_right hc (add_nonneg hU hB)]

end IBWS.Interp.Direct
