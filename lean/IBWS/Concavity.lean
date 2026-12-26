module

public import IBWS.EVSpec
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Eventual log-concavity after removing a quadratic factor

For the reflected weight the expression to be checked is
`x / log (x + 2) - 2 * log x` at consecutive integer arguments.
Its second derivative is nonpositive once the logarithm is sufficiently
large and the cube of that logarithm is at most `x / 8`. -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace IBWS.Interp

private def adjusted (x : ℝ) := x / log (x+2) - 2 * log x

private def slopeD (x : ℝ) :=
  (log (x+2) - x / (x+2)) / log (x+2)^2 - 2 / x

private def curvature (x : ℝ) :=
  (2*x - (x+4) * log (x+2)) / ((x+2)^2 * log (x+2)^3) + 2 / x^2

private theorem deriv_adjusted {x : ℝ} (hx : 0 < x) :
    HasDerivAt adjusted (slopeD x) x := by
  have hu : 0 < x+2 := by linarith
  have hl : 0 < log (x+2) := log_pos (by linarith)
  have hlog := ((hasDerivAt_id' x).add_const 2).log hu.ne'
  convert ((hasDerivAt_id' x).div hlog hl.ne').sub
    (((hasDerivAt_id' x).log hx.ne').const_mul 2) using 1
  · rfl
  unfold slopeD
  ring

private theorem deriv_slopeD {x : ℝ} (hx : 0 < x) :
    HasDerivAt slopeD (curvature x) x := by
  have hu : 0 < x+2 := by linarith
  have hl : 0 < log (x+2) := log_pos (by linarith)
  have hid := hasDerivAt_id' x
  have hlog := (hid.add_const 2).log hu.ne'
  have hnum := hlog.sub (hid.div (hid.add_const 2) hu.ne')
  convert (hnum.div (hlog.pow 2) (pow_ne_zero _ hl.ne')).sub
    ((hasDerivAt_const x (2 : ℝ)).div hid hx.ne') using 1
  · rfl
  simp only [curvature, Pi.sub_apply, Pi.div_apply, Pi.pow_apply, Nat.cast_ofNat,
    Nat.reduceSub, pow_one]
  field_simp
  ring

private theorem curvature_nonpos {x : ℝ} (hx : 2 ≤ x) (hl : 4 ≤ log (x+2))
    (hb : log (x+2)^3 ≤ x/8) : curvature x ≤ 0 := by
  have hx' : 0 < x := by linarith
  have hl' : 0 < log (x+2) := by linarith
  have hnum : 2*x - (x+4) * log (x+2) ≤ -2*x := by nlinarith
  have hden : (x+2)^2 * log (x+2)^3 ≤ (2*x)^2 * (x/8) :=
    mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _) hb
      (by positivity) (by positivity)
  unfold curvature
  rw [← le_sub_iff_add_le, zero_sub, ← neg_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hnum (sq_nonneg x), hden,
    show 0 ≤ x^3 by positivity]

private theorem adjusted_concave : ∃ N : ℝ, ConcaveOn ℝ (Ici N) adjusted := by
  have ht : Tendsto (fun x : ℝ => x+2) atTop atTop :=
    tendsto_atTop_mono (fun x => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)) tendsto_id
  have hb := (tendsto_pow_log_div_mul_add_atTop 1 (-2) 3 one_ne_zero).comp ht
  have hgood : ∀ᶠ x : ℝ in atTop, 0 < x ∧ curvature x ≤ 0 := by
    filter_upwards [eventually_ge_atTop (2:ℝ),
      (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 4),
      hb.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8))] with x hx hl h
    have hx' : 0 < x := by linarith
    refine ⟨hx', curvature_nonpos hx hl ?_⟩
    simp only [Function.comp_apply, one_mul, add_neg_cancel_right] at h
    linarith [(div_lt_iff₀ hx').mp h]
  obtain ⟨N,hN⟩ := eventually_atTop.mp hgood
  refine ⟨N, concaveOn_of_hasDerivWithinAt2_nonpos (f' := slopeD) (f'' := curvature)
    (convex_Ici _) ?_ ?_ ?_ ?_⟩
  · intro x hx
    exact (deriv_adjusted (hN x hx).1).continuousAt.continuousWithinAt
  · exact fun x hx => (deriv_adjusted (hN x (interior_subset hx)).1).hasDerivWithinAt
  · exact fun x hx => (deriv_slopeD (hN x (interior_subset hx)).1).hasDerivWithinAt
  · exact fun x hx => (hN x (interior_subset hx)).2

theorem v_concave {a : ℕ → ℝ} (ha : a 0 = 0) : LogConcave (v a) := by
  have hm (n : ℕ) : moment (v a) n = d n := by simp [moment, v, rho, ha]
  obtain ⟨N,hN⟩ := adjusted_concave
  unfold LogConcave
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop N)] with n hn
  have h := hN.2 (show (n:ℝ) ∈ Ici N from hn)
    (show (n:ℝ)+2 ∈ Ici N from le_trans hn (by linarith))
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, show 1/2 * (n:ℝ) + 1/2 * ((n:ℝ)+2) = (n:ℝ)+1 by ring] at h
  simp only [hm, d, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  unfold adjusted at h
  linarith only [h]

end IBWS.Interp
