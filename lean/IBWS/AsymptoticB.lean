module

public import IBWS.Rates

@[expose] public section

/-! # Comparing the two estimates for the product on the common disk

For a late crossing the propagation factor times `log M` is at most `4 * L`.
Together with `M = L^2` this gives an explicit comparison after clearing the
logarithmic denominator. The cutoff may depend on both fixed coefficients.
-/

open Filter
namespace IBWS

private theorem propagation_cost {L M c : ℝ} (hL : 1 < L) (hM : M = L^2)
    (hc : c = 10000 / Real.log M) :
    Real.exp (230/c) * Real.log M ≤ 4 * L := by
  have hlog : Real.log M = 2 * Real.log L := by
    rw [hM, Real.log_pow, Nat.cast_ofNat]
  have he : 230 / c + Real.log M / 4 ≤ Real.log L := by
    rw [hc, div_div_eq_mul_div, hlog]
    linarith only [Real.log_pos hL]
  calc
    _ ≤ Real.exp (230/c) * (4 * Real.exp (Real.log M / 4)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      linarith only [Real.add_one_le_exp (Real.log M / 4)]
    _ = 4 * Real.exp (230/c + Real.log M / 4) := by rw [Real.exp_add]; ring
    _ ≤ 4 * Real.exp (Real.log L) := by
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by norm_num)
    _ = _ := by rw [Real.exp_log (zero_lt_one.trans hL)]

private theorem compare_budget {C D L M c : ℝ} (hC : 1 ≤ C) (hD : 0 ≤ D)
    (hL : 1 < L) (hCD : Real.log C + D ≤ L) (hM : M = L^2)
    (hc : c = 10000 / Real.log M) :
    let U := Real.log (2 * M + 1) + Real.log C + 4 * L
    Real.log (4 * M + 1) + Real.log C + 16 * L - (3/4) * c * M <
      2 * U - 8 * (Real.exp (230/c) * (U+D)) := by
  let E := Real.exp (230/c)
  let U := Real.log (2 * M + 1) + Real.log C + 4 * L
  have hL0 := zero_lt_one.trans hL
  have hM1 : 1 < M := by rw [hM]; exact one_lt_pow₀ hL (by decide)
  have hM0 := zero_lt_one.trans hM1
  have hlog := Real.log_pos hM1
  have hc0 : 0 < c := hc.symm ▸ div_pos (by norm_num) hlog
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have hcost : E * Real.log M ≤ 4 * L := propagation_cost hL hM hc
  have hsize : Real.log (4 * M + 1) ≤ 8 * L := by
    calc
      _ ≤ Real.log (5 * M) := Real.log_le_log (by positivity) (by linarith only [hM1])
      _ = Real.log 5 + Real.log M := Real.log_mul (by norm_num) hM0.ne'
      _ ≤ _ := by
        have hml := (le_mul_of_one_le_left hlog.le hE).trans hcost
        linarith only [hL, hml, Real.log_le_sub_one_of_pos (show (0:ℝ) < 5 by norm_num)]
  have hU0 : 0 ≤ U := by
    unfold U
    exact add_nonneg (add_nonneg (Real.log_nonneg (by linarith only [hM0]))
      (Real.log_nonneg hC)) (by positivity)
  have hU : U + D ≤ 13 * L := by
    have hs := Real.log_le_log (show 0 < 2 * M + 1 by positivity)
      (show 2 * M + 1 ≤ 4 * M + 1 by linarith only [hM0])
    unfold U
    linarith only [hsize, hs, hCD]
  have hsum : Real.log (4*M+1) + Real.log C + 16*L + 8*(E*(U+D)) ≤ 129 * (E*L) := by
    linarith only [hsize, hCD, hD, le_mul_of_one_le_left hL0.le hE,
      mul_le_mul_of_nonneg_left hU (zero_le_one.trans hE)]
  have hdom : 129 * (E*L) < (3/4) * c * M := by
    rw [show (3/4) * c * M = 7500 * M / Real.log M by rw [hc]; ring,
      lt_div_iff₀ hlog]
    linarith only [mul_le_mul_of_nonneg_right hcost hL0.le, hM, hM0]
  change Real.log (4*M+1) + Real.log C + 16*L - (3/4)*c*M <
    2*U - 8*(E*(U+D))
  linarith only [hsum, hdom, hU0]

/-- On every sufficiently late block the analytic lower bound is strictly
larger than the convolution upper bound. -/
theorem budgetB {ε : ℝ} (hε : 0 < ε) (C D : ℝ) (hC : 1 ≤ C) (hD : 0 ≤ D) :
    ∀ᶠ j in atTop, let L := edgeB j; let M := edgeB (j+1); let c := cB ε j
      let U := upperB C L M
      prodB C L M c < 2 * U - 8 * (Real.exp (230/c) * (U+D)) := by
  have he : Tendsto (fun j => (edgeB j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp edgeB_strict.tendsto_atTop
  filter_upwards [eventually_ge_atTop 1, he.eventually (eventually_ge_atTop (Real.log C+D)),
    cB_eventually hε] with j hj hCD hc
  have hL : (1:ℝ) < edgeB j := by exact_mod_cast (show 1 < edgeB j from edgeB_ge_two hj)
  have hM : (edgeB (j+1):ℝ) = (edgeB j:ℝ)^2 := by rw [edgeB_square hj, Nat.cast_pow]
  exact compare_budget hC hD hL hCD hM hc

end IBWS
