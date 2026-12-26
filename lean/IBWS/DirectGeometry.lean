module

public import IBWS.DirectSpec

@[expose] public section

/-! # Radial and logarithmic neighborhoods of the circle of radius `1 - t` -/

open Real Filter Metric
open scoped Topology
namespace IBWS.Interp.Direct

private theorem small_radius : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ 1/8 := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/8))] with t ht hu
  exact ⟨ht, hu⟩

private theorem gap_quarter {t : ℝ} (ht : 0 < t) : gap t ≤ t/4 := by
  rw [gap, neg_div, exp_neg, ← inv_div (4:ℝ) t]
  exact inv_anti₀ (by positivity) (by linarith only [add_one_le_exp (4/t)])

/-- On radii above one half a radial change costs at most twice as much
in logarithmic radius. -/
private theorem log_diff {x y e : ℝ} (hx : 0 < x) (hy : 1/2 ≤ y)
    (he : 0 ≤ e) (hd : x - y ≤ e/2) : log x - log y ≤ e := by
  have hp : 0 < y := by linarith
  rw [← log_div hx.ne' hp.ne']
  refine (log_le_sub_one_of_pos (div_pos hx hp)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hp]
  linarith only [hd, mul_le_mul_of_nonneg_left hy he]

private theorem radius_log_lower {r x : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1/2)
    (hx : 1 - r ≤ x) : -2*r ≤ log x := by
  have h := log_diff (x := 1) (y := x) (e := 2*r) one_pos (by linarith)
    (by positivity) (by linarith)
  rw [log_one] at h
  linarith only [h]

theorem narrow_belt : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z : ℂ, Narrow t z → Belt t z := by
  filter_upwards [small_radius] with t ht
  obtain ⟨ht, hu⟩ := ht
  rintro z ⟨hz, hd⟩
  unfold slope at hd
  obtain ⟨hl, hh⟩ := abs_le.mp hd
  have hg := gap_quarter ht
  constructor
  · have hr := radius_log_lower ht.le (by linarith) (le_refl (1-t))
    linarith only [hl, hg, hr, ht, log_le_sub_one_of_pos hz]
  · apply (log_le_log_iff hz (by linarith : 0 < 1-t/8)).mp
    have hr := radius_log_lower (r := t/8) (by positivity) (by linarith) (le_refl (1-t/8))
    linarith only [hh, hg, hr, ht, log_le_sub_one_of_pos (by linarith : 0 < 1-t)]

theorem thin_narrow : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z : ℂ, ‖z‖ = 1-t →
    ∀ w ∈ closedBall z (thin t), Narrow t w := by
  filter_upwards [small_radius] with t ht
  obtain ⟨ht, hu⟩ := ht
  intro z hz w hw
  have hg := gap_quarter ht
  have hp : 0 < gap t := exp_pos _
  have hs : thin t ≤ gap t / 2 := by
    have he : thin t = gap t * gap t := by
      rw [thin, gap, ← exp_add, ← add_div]
      norm_num
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left (by linarith : gap t ≤ 1/2) hp.le]
  have hd := (abs_norm_sub_norm_le w z).trans ((mem_closedBall_iff_norm.mp hw).trans hs)
  rw [hz] at hd
  obtain ⟨hl, hh⟩ := abs_le.mp hd
  have hw' : 1/2 ≤ ‖w‖ := by linarith
  have hw0 : 0 < ‖w‖ := by linarith
  refine ⟨hw0, ?_⟩
  rw [slope, ← sub_eq_add_neg, abs_le]
  exact ⟨by linarith only [log_diff (by linarith : 0 < 1-t) hw' hp.le (by linarith)],
    log_diff hw0 (by linarith) hp.le hh⟩

theorem belt_log : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z : ℂ, Belt t z →
    0 < ‖z‖ ∧ ‖z‖ < 1 ∧ -8*t ≤ log ‖z‖ ∧ log ‖z‖ ≤ -t/8 := by
  filter_upwards [small_radius] with t ht
  obtain ⟨ht, hu⟩ := ht
  rintro z ⟨hl, hh⟩
  have hz : 0 < ‖z‖ := by linarith
  refine ⟨hz, by linarith, ?_, ?_⟩
  · linarith only [radius_log_lower (r := 4*t) (by positivity) (by linarith) hl]
  · linarith only [hh, log_le_sub_one_of_pos hz]

end IBWS.Interp.Direct
