module

public import IBWS.DirectPiece
public import IBWS.DirectFirst
public import IBWS.DirectSecond
public import IBWS.DirectSum
public import IBWS.DirectSmall
public import IBWS.DirectScale
public import IBWS.DirectBudget
public import IBWS.DirectGeometry

@[expose] public section

/-! # Product bounds at the two truncations

In the geometric sum estimate, `-log η` is `4/t` at the peak and
`log (32/t)` for the short truncation. The scale absorbs both costs
without changing the coefficient of `-p * a N`. -/

noncomputable section
open Real Filter Metric
open scoped Topology
namespace IBWS.Interp.Direct

/-- The first product bound is uniform over all peaks on the narrow annulus. -/
theorem first {a x : ℕ → ℝ} {F b : ℤ → ℂ} {B C : ℝ} (ha : Regular a) (hx : Regular x)
    (hab : ∀ i, a i ≤ B + x i) (hB : 0 ≤ B) (hC : 0 < C)
    (hs : ∀ L, Slow (cut b L)) (hf : Front F)
    (hw : WeightedBound (pot x) (pot a) F b C) (hz : Vanish F b) : First a F b := by
  refine ⟨17 + 4 * (|log C| + B + 8), by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
    first_piece ha hx hab hB, narrow_belt, belt_log] with t ht hp hnb hl
  intro K hK z hn
  obtain ⟨hz₀,hz₁,_⟩ := hl z (hnb z hn)
  have hg : gap t ≤ 1 :=
    exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) ht.1.le)
  refine (sum_product (η := gap t) hC (hf.cut_slow 0) (hs K) hz₀ hz₁ (exp_pos _) hg
    (piece_bound hC hw hz (hp K hK z hn))).trans (exp_le_exp.mpr ?_)
  rw [gap, log_exp]
  have hscale := ha.scale_lower ht.1 ht.2.le
  have hunit : 1 ≤ 4 * scale a t := ((one_le_div ht.1).mpr ht.2.le).trans hscale
  linarith only [hscale, show -4/t = -4*(1/t) by ring, le_abs_self (log C),
    mul_le_mul_of_nonneg_left hunit (by positivity : 0 ≤ |log C| + B + 8)]

/-- After the improvement the second product bound holds on the entire belt. -/
theorem second {a : ℕ → ℝ} {F b : ℤ → ℂ} {C : ℝ} (ha : Regular a) (hb : Factor a b C)
    (hs : ∀ L, Slow (cut b L)) (hf : Front F) (hr : Rapid a F) (hi : Improved F)
    (hz : Vanish F b) : Second a F b := by
  intro p hp
  obtain ⟨A,hA,hw⟩ := improved_weight ha hb hi hr p
  obtain ⟨D,hD⟩ := second_piece ha hp (quarter_bound ha p) (short_quarter ha p)
    (eventually_short.mono fun _ h => ⟨h.1, h.2.1⟩)
  refine ⟨log A + D + 4, ?_⟩
  filter_upwards [hD, eventually_gt_atTop 0,
    ha.sublinear.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/8))] with N hd hN hu
  intro t z hbelt
  have ht : 0 < t := div_pos (ha.pos hN) (Nat.cast_pos.mpr hN)
  have ht' : t < 1/8 := hu
  have hz₀ : 0 < ‖z‖ := by linarith only [ht', hbelt.1]
  have hz₁ : ‖z‖ < 1 := by linarith only [ht, hbelt.2]
  refine (sum_product hA (hf.cut_slow N) (hs (short t)) hz₀ hz₁
    (by positivity : 0 < t/32) (by linarith only [ht'])
    (piece_bound hA hw hz (hd z hbelt))).trans (exp_le_exp.mpr ?_)
  have hscale := ha.scale_lower ht (by linarith only [ht'])
  have hlog : -log (t/32) ≤ 128 * scale a t := by
    rw [← log_inv, inv_div]
    linarith only [log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 32/t),
      show 32/t = 32*(1/t) by ring, hscale]
  linarith only [hlog, hscale, one_div_pos.mpr ht]

end IBWS.Interp.Direct
