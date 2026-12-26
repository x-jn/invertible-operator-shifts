module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Propagation on a thin annulus

To move a lower bound we apply the maximum modulus principle to a product
of seven rotations. Every direction is within half a radian of an integer
from −3 through 3. At a point where the product is large, *all* seven factors
have useful lower bounds, including one in the desired direction.
-/

noncomputable section
open Metric
namespace IBWS

private def cis (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

private theorem norm_cis (t : ℝ) : ‖cis t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I t

private theorem cis_arg {z : ℂ} (hz : ‖z‖ = 1) : cis z.arg = z := by
  simpa only [cis, hz, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I z

private theorem cis_sub_le (a b : ℝ) : ‖cis a - cis b‖ ≤ |a-b| := by
  have he : cis a - cis b = (Complex.exp (Complex.I * ((a-b : ℝ) : ℂ)) - 1) * cis b := by
    unfold cis
    rw [sub_mul, one_mul, ← Complex.exp_add, Complex.ofReal_sub]
    congr 2
    ring
  rw [he, norm_mul, norm_cis, mul_one]
  simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a-b)

private def angles : Finset ℤ := Finset.Icc (-3) 3

private theorem card_angles : angles.card = 7 := by decide

private theorem angle_net {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ k ∈ angles, ‖cis k - z‖ ≤ 1/2 := by
  let k := ⌊z.arg + (1/2 : ℝ)⌋
  have hlo : (k : ℝ) ≤ z.arg + 1/2 := Int.floor_le _
  have hhi : z.arg + 1/2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hm : -4 < k := by
    exact_mod_cast (show (-4 : ℝ) < k by linarith [Real.pi_lt_d2, Complex.neg_pi_lt_arg z])
  have hp : k < 4 := by
    exact_mod_cast (show (k : ℝ) < 4 by linarith [Real.pi_lt_d2, Complex.arg_le_pi z])
  refine ⟨k, Finset.mem_Icc.mpr (by omega), ?_⟩
  calc
    _ = ‖cis k - cis z.arg‖ := by rw [cis_arg hz]
    _ ≤ |(k : ℝ) - z.arg| := cis_sub_le _ _
    _ ≤ 1/2 := abs_le.mpr ⟨by linarith, by linarith⟩

private theorem factor_lower {v : ℤ → ℂ} {k : ℤ} (hk : k ∈ angles)
    {U K : ℝ} (hb : ∀ i, ‖v i‖ ≤ Real.exp U)
    (hprod : Real.exp (U - K) ^ 7 ≤ ‖∏ i ∈ angles, v i‖) :
    Real.exp (U - 7*K) ≤ ‖v k‖ := by
  have he : (angles.erase k).card = 6 := by
    rw [Finset.card_erase_of_mem hk, card_angles]
  have hrest : (∏ i ∈ angles.erase k, ‖v i‖) ≤ Real.exp U ^ 6 := by
    calc
      _ ≤ ∏ _i ∈ angles.erase k, Real.exp U :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hb i)
      _ = _ := by rw [Finset.prod_const, he]
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < Real.exp U ^ 6)).mp
  calc
    _ = Real.exp (U - K) ^ 7 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      norm_num
      ring
    _ ≤ ‖∏ i ∈ angles, v i‖ := hprod
    _ = ‖v k‖ * ∏ i ∈ angles.erase k, ‖v i‖ := by
      rw [Complex.norm_prod]
      exact (Finset.mul_prod_erase angles (fun i => ‖v i‖) hk).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hrest (norm_nonneg _)

public theorem rotate_good {f : ℂ → ℂ} {q d : ℂ} {U K : ℝ} (hK : 0 ≤ K)
    (ha : ∀ z, ‖z - q‖ ≤ ‖d - q‖ → AnalyticAt ℂ f z)
    (hb : ∀ z, ‖z - q‖ ≤ ‖d - q‖ → ‖f z‖ ≤ Real.exp U)
    (hq : Real.exp (U - K) ≤ ‖f q‖) :
    ∃ z, ‖z - d‖ ≤ ‖d - q‖ / 2 ∧ Real.exp (U - 7*K) ≤ ‖f z‖ := by
  by_cases hd : d = q
  · subst d
    exact ⟨q, by simp, le_trans (Real.exp_le_exp.mpr (by linarith)) hq⟩
  let F (t : ℂ) := ∏ i ∈ angles, f (q + cis i * t)
  have hr (i : ℤ) (t : ℂ) : ‖q + cis i * t - q‖ = ‖t‖ := by
    rw [add_sub_cancel_left, norm_mul, norm_cis, one_mul]
  have hF : DifferentiableOn ℂ F (closedBall 0 ‖d - q‖) := by
    refine DifferentiableOn.fun_finsetProd (f := fun i : ℤ => fun t => f (q + cis i * t)) ?_
    intro i _ t ht
    have hi : DifferentiableAt ℂ (fun z => q + cis i * z) t := by fun_prop
    exact ((ha _ ((hr i t).trans_le (mem_closedBall_zero_iff.mp ht))).differentiableAt.comp
      t hi).differentiableWithinAt
  have h0 : (0 : ℂ) ∈ closedBall 0 ‖d - q‖ := mem_closedBall_self (norm_nonneg _)
  obtain ⟨t, ht, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    isBounded_closedBall ⟨0, h0⟩ (isClosed_closedBall.diffContOnCl_iff.mpr hF)
  have htn : ‖t‖ = ‖d - q‖ := by
    simpa only [mem_sphere_iff_norm, sub_zero] using frontier_closedBall_subset_sphere ht
  have ht0 : t ≠ 0 := norm_ne_zero_iff.mp (htn.trans_ne (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hd)))
  have hunit : ‖(d - q) / t‖ = 1 := by rw [norm_div, ← htn, div_self (norm_ne_zero_iff.mpr ht0)]
  obtain ⟨k, hk, hdir⟩ := angle_net hunit
  refine ⟨q + cis k * t, ?_, ?_⟩
  · calc
      _ = ‖(cis k - (d - q) / t) * t‖ := by
        rw [sub_mul, div_mul_cancel₀ _ ht0]
        congr 1
        ring
      _ ≤ 1/2 * ‖t‖ := by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hdir (norm_nonneg _)
      _ = _ := by rw [htn]; ring
  · refine factor_lower (v := fun i => f (q + cis i * t)) hk
      (fun i => hb _ ((hr i t).trans_le htn.le)) ?_
    calc
      _ ≤ ‖f q‖ ^ 7 := pow_le_pow_left₀ (Real.exp_pos _).le hq _
      _ = ‖F 0‖ := by simp only [F, mul_zero, add_zero, Finset.prod_const, card_angles, norm_pow]
      _ ≤ ‖F t‖ := hmax (subset_closure h0)

private theorem steps_cost {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    (7 : ℝ) ^ ⌈112 / c⌉₊ ≤ Real.exp (230 / c) := by
  have h7 : (7 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  refine (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7) h7 _).trans ?_
  rw [← Real.exp_natCast_mul, Real.exp_le_exp]
  have hh : (112 / c + 1) * 2 ≤ 230 / c := by
    field_simp
    linarith
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 112 / c)]

private theorem near_circle {d q z : ℂ} {c : ℝ} (hd : ‖d‖ = 1)
    (hqd : ‖d - q‖ ≤ c/16) (hz : ‖z - q‖ ≤ ‖d - q‖) :
    |‖z‖ - 1| ≤ c/8 := by
  rw [← hd]
  refine (abs_norm_sub_norm_le z d).trans ?_
  have ht := dist_triangle z q d
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_sub_rev q d] at ht
  linarith

private theorem chain {f : ℂ → ℂ} {c U K : ℝ} (hc : 0 < c) (hK : 0 ≤ K)
    (ha : ∀ z : ℂ, |‖z‖ - 1| ≤ c/8 → AnalyticAt ℂ f z)
    (hb : ∀ z : ℂ, |‖z‖ - 1| ≤ c/8 → ‖f z‖ ≤ Real.exp U)
    (a : ℕ → ℂ) (ha1 : ∀ i, ‖a i‖ = 1) (ha2 : ∀ i, ‖a (i+1) - a i‖ ≤ c/32)
    (hgood : Real.exp (U - K) ≤ ‖f (a 0)‖) (n : ℕ) :
    ∃ q : ℂ, ‖q - a n‖ ≤ c/32 ∧ Real.exp (U - 7^n * K) ≤ ‖f q‖ := by
  induction n with
  | zero =>
    exact ⟨a 0, by rw [sub_self, norm_zero]; positivity, by simpa using hgood⟩
  | succ n ih =>
    obtain ⟨q, hq, hval⟩ := ih
    have hdist : ‖a (n+1) - q‖ ≤ c/16 := by
      have ht := dist_triangle (a (n+1)) (a n) q
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_sub_rev (a n) q] at ht
      linarith [ha2 n]
    have hclose := fun z hz => near_circle (z := z) (ha1 (n+1)) hdist hz
    obtain ⟨r, hr, hval'⟩ := rotate_good (f := f) (d := a (n+1)) (q := q)
      (K := 7^n * K) (by positivity)
      (fun z hz => ha _ (hclose z hz)) (fun z hz => hb _ (hclose z hz)) hval
    refine ⟨r, by linarith, ?_⟩
    rw [pow_succ, mul_comm (7^n : ℝ), mul_assoc]
    exact hval'

/-- Transport one nonzero lower bound to a fixed disk about 1.
The deficit in the logarithmic bound grows by at most a factor of
`exp (230/c)`. This estimate does not depend on any polynomial degree. -/
public theorem propagate (f : ℂ → ℂ) (c U K : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (hK : 0 ≤ K)
    (hhol : ∀ z : ℂ, |‖z‖ - 1| ≤ c/8 → AnalyticAt ℂ f z)
    (hb : ∀ z : ℂ, |‖z‖ - 1| ≤ c/8 → ‖f z‖ ≤ Real.exp U)
    (hgood : ∃ z : ℂ, ‖z‖ = 1 ∧ Real.exp (U - K) ≤ ‖f z‖) :
    ∃ q : ℂ, ‖q - 1‖ ≤ c/32 ∧ Real.exp (U - Real.exp (230/c) * K) ≤ ‖f q‖ := by
  obtain ⟨z, hz, hval⟩ := hgood
  let n := ⌈112 / c⌉₊
  have hn : 112 / c ≤ n := Nat.le_ceil _
  have hn0 : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hn
  have hstep : |z.arg / n| ≤ c/32 := by
    rw [abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
    linarith [Complex.abs_arg_le_pi z, Real.pi_lt_d2, (div_le_iff₀ hc).mp hn]
  let a (i : ℕ) := cis (z.arg - i * (z.arg / n))
  have he0 : a 0 = z := by
    simpa only [a, Nat.cast_zero, zero_mul, sub_zero] using cis_arg hz
  have hen : a n = 1 := by
    simp only [a, mul_div_cancel₀ _ hn0.ne', sub_self, cis, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero]
  have hdist (i : ℕ) : ‖a (i+1) - a i‖ ≤ c/32 := by
    refine (cis_sub_le _ _).trans ?_
    rw [Nat.cast_add, Nat.cast_one,
      show z.arg - ((i : ℝ) + 1) * (z.arg / n) - (z.arg - i * (z.arg / n)) =
        -(z.arg / n) by ring, abs_neg]
    exact hstep
  obtain ⟨q, hq, hval'⟩ := chain hc hK hhol hb a (fun _ => norm_cis _) hdist
    (by rwa [he0]) n
  rw [hen] at hq
  exact ⟨q, hq, le_trans (Real.exp_le_exp.mpr
    (sub_le_sub_left (mul_le_mul_of_nonneg_right (steps_cost hc hc1) hK) _)) hval'⟩

end IBWS
