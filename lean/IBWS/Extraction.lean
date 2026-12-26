module

public import IBWS.Regular
public import IBWS.DiskSeries
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Extracting a fixed bilateral coefficient from its shifted Taylor series

The logarithmic cost of Cauchy's radius is at most three times the
weight. Taking a single decay exponent larger by four suffices to remove
every coefficient, including the negative ones. -/

noncomputable section
open Filter Real
open scoped Topology

namespace IBWS.Interp

variable {a : ℕ → ℝ} {F : ℤ → ℂ}

private theorem log_radius {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1 / 4) :
    -(3 / 2) * t ≤ log (1 - t) := by
  have hr : 0 < 1 - t := by linarith
  have hi : (1 - t)⁻¹ ≤ 1 + 3 / 2 * t := by
    rw [inv_le_iff_one_le_mul₀ hr]
    nlinarith
  linarith [one_sub_inv_le_log_of_pos hr]

private theorem index_cost {N j : ℕ} (hN : 0 < N) (hj : j ≤ 2 * N)
    (hp : 0 < a N) (ht : a N / N ≤ 1 / 4) :
    -(3 * a N) ≤ (j : ℝ) * log (1 - a N / N) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hj' : (j : ℝ) ≤ 2 * N := by exact_mod_cast hj
  have htp := div_nonneg hp.le hn.le
  calc
    _ = (2 * N : ℝ) * (-(3 / 2) * (a N / N)) := by
      calc
        _ = -(3 * (a N / N * N)) := by rw [div_mul_cancel₀ _ hn.ne']
        _ = _ := by ring
    _ ≤ (j : ℝ) * (-(3 / 2) * (a N / N)) :=
      mul_le_mul_of_nonpos_right hj' (mul_nonpos_of_nonpos_of_nonneg (by norm_num) htp)
    _ ≤ _ := mul_le_mul_of_nonneg_left (log_radius htp ht) (Nat.cast_nonneg _)

/-- The Taylor coefficient at degree N+k is exactly F k for all sufficiently
large N. Constants depending on the decay exponent are harmless. -/
theorem extract (ha : Regular a) (hs : ∀ N, Slow (cut F N)) {K : ℝ} (hK : 0 ≤ K)
    (bound : ∀ p : ℝ, 0 < p → ∃ D : ℝ, ∀ N : ℕ, 0 < N → a N / N ≤ 1/4 →
      ∀ z : ℂ, ‖z‖ = 1 - a N / N →
      ‖series (cut F N) z‖ ≤ exp (D + (K-p)*a N)) : ∀ k, F k = 0 := by
  obtain ⟨D, hD⟩ := bound (K + 4) (by linarith)
  intro k
  by_contra hk
  have hf := norm_pos_iff.mpr hk
  have small : ∀ᶠ N : ℕ in atTop, a N / N ≤ 1/4 :=
    ha.sublinear.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1/4))
  have large : ∀ᶠ N : ℕ in atTop, D - log ‖F k‖ < a N :=
    ha.grows.eventually (eventually_gt_atTop _)
  obtain ⟨N,hN,hkN,ht,hbig⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((eventually_ge_atTop k.natAbs).and (small.and large))).exists
  let j : ℕ := (k + N).toNat
  have hj : j ≤ 2 * N := by omega
  have he : cut F N j = F k := by unfold cut; congr 1; omega
  have hpos := ha.pos hN
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hr : 0 < 1 - a N / N := by linarith
  have hr' : 1 - a N / N < 1 := sub_lt_self _ (div_pos hpos hn)
  have hc := (hs N).coeff hr hr' (hD N hN ht) j
  rw [he, ← log_le_iff_le_exp (mul_pos hf (pow_pos hr j)),
      log_mul hf.ne' (pow_pos hr j).ne', log_pow] at hc
  linarith [index_cost hN hj hpos ht]

end IBWS.Interp
