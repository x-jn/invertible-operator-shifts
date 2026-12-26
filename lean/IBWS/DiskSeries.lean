module

public import IBWS.AnalyticSpec
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

@[expose] public section

/-! # Power series of subexponentially growing scalar sequences

A geometric majorant gives absolute convergence in the open unit disk. The
coefficient estimate follows from Cauchy's estimate for iterated derivatives.
-/

noncomputable section
open Filter Real Metric FormalMultilinearSeries
open scoped NNReal ENNReal
namespace IBWS.Interp

variable {b c : ℕ → ℂ} {z : ℂ}

theorem Slow.summable (hb : Slow b) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Summable (fun n : ℕ => ‖b n‖ * r^n) := by
  obtain ⟨s,hrs,hs⟩ := exists_between hr'
  have hs0 := hr.trans_lt hrs
  obtain ⟨C,hC⟩ := hb (-log s) (neg_pos.mpr (log_neg hs0 hs))
  have hgeom := summable_geometric_of_lt_one (div_nonneg hr hs0.le)
    ((div_lt_one hs0).mpr hrs)
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (hgeom.mul_left (exp C))
  intro j
  refine (mul_le_mul_of_nonneg_right (hC j) (pow_nonneg hr j)).trans_eq ?_
  rw [exp_add, exp_mul_natCast, exp_neg, exp_log hs0, div_pow, div_eq_mul_inv, inv_pow]
  ac_rfl

theorem Slow.absolute (hb : Slow b) (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => ‖b n * z^n‖) := by
  simp only [norm_mul, norm_pow]
  exact hb.summable (norm_nonneg _) hz

private theorem Slow.inside (hb : Slow b) (hz : ‖z‖ < 1) :
    ‖z‖ₑ < (ofScalars ℂ b).radius := by
  obtain ⟨r,hr,hr'⟩ := exists_between hz
  have hr0 := (norm_nonneg z).trans hr.le
  let R : ℝ≥0 := ⟨r,hr0⟩
  refine (show ‖z‖ₑ < (R : ℝ≥0∞) from ENNReal.coe_lt_coe.mpr hr).trans_le ?_
  apply le_radius_of_summable_norm
  simp only [ofScalars_norm]
  exact hb.summable hr0 hr'

private theorem Slow.expansion (hb : Slow b) :
    HasFPowerSeriesOnBall (series b) (ofScalars ℂ b) 0 (ofScalars ℂ b).radius := by
  have he : series b = (ofScalars ℂ b).sum := (ofScalarsSum_eq_tsum b).symm
  rw [he]
  apply FormalMultilinearSeries.hasFPowerSeriesOnBall
  exact bot_le.trans_lt (hb.inside (z := 0) (by simp))

theorem Slow.analytic (hb : Slow b) (hz : ‖z‖ < 1) : AnalyticAt ℂ (series b) z :=
  hb.expansion.analyticAt_of_mem (mem_eball_zero_iff.mpr (hb.inside hz))

theorem Slow.mul (hb : Slow b) (hc : Slow c) (hz : ‖z‖ < 1) :
    series b z * series c z = series (cauchy b c) z := by
  unfold series
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (hb.absolute hz) (hc.absolute hz)]
  refine tsum_congr fun j => ?_
  rw [cauchy, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  calc
    _ = b i * c (j-i) * (z^i * z^(j-i)) := by ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hi']

theorem Slow.coeff (hb : Slow b) {r M : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hu : ∀ z : ℂ, ‖z‖ = r → ‖series b z‖ ≤ M) (n : ℕ) : ‖b n‖ * r ^ n ≤ M := by
  have hd : DifferentiableOn ℂ (series b) (closedBall 0 r) := by
    intro w hw
    have h := hb.analytic ((mem_closedBall_zero_iff.mp hw).trans_lt hr')
    exact h.differentiableAt.differentiableWithinAt
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
    (hd.diffContOnCl_ball (Set.Subset.refl _)) (fun w hw => hu w (mem_sphere_zero_iff_norm.mp hw))
  have he : iteratedDeriv n (series b) 0 = n.factorial • b n := by
    rw [iteratedDeriv_eq_iteratedFDeriv, ← hb.expansion.factorial_smul 1 n, ofScalars_apply_eq,
      one_pow, smul_eq_mul, mul_one]
  rw [he, RCLike.norm_nsmul (K := ℂ), nsmul_eq_mul, le_div_iff₀ (pow_pos hr n),
    mul_assoc, mul_le_mul_iff_right₀ (by positivity)] at h
  exact h

end IBWS.Interp
