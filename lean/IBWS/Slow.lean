module

public import IBWS.Regular

@[expose] public section

/-! # Subexponential growth of the two series in the truncation argument -/

open Filter Real
open scoped Topology
namespace IBWS.Interp

variable {a : ℕ → ℝ} {h : ℕ → ℂ} {F : ℤ → ℂ} {C : ℝ}

theorem d_sublinear : Tendsto (fun n : ℕ => d n / n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => 1 / log (n + 2)) atTop (𝓝 0) :=
    (tendsto_log_atTop.comp ht).const_div_atTop 1
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [d, div_right_comm, div_self (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne']

/-- Absorb any fixed finite prefix into the constant in the exponential. -/
private theorem slow_of_eventually
    (he : ∀ t : ℝ, 0 < t → ∃ D : ℝ, ∀ᶠ j : ℕ in atTop, ‖h j‖ ≤ exp (D + t*j)) :
    Slow h := by
  intro t ht
  obtain ⟨D, hD⟩ := he t ht
  obtain ⟨m, hm⟩ := eventually_atTop.mp hD
  obtain ⟨K, hK⟩ := ((Set.finite_Iio m).image (fun j => log ‖h j‖)).bddAbove
  refine ⟨max D K, fun j => ?_⟩
  rcases le_or_gt m j with hj | hj
  · exact (hm j hj).trans (exp_le_exp.mpr (add_le_add (le_max_left _ _) le_rfl))
  · have hlog : log ‖h j‖ ≤ K := hK (Set.mem_image_of_mem _ hj)
    exact le_exp_of_log_le ((hlog.trans (le_max_right D K)).trans
      (le_add_of_nonneg_right (mul_nonneg ht.le (Nat.cast_nonneg j))))

theorem Major.slow (hm : Major a h C) (ha : Regular a) : Slow h := by
  apply slow_of_eventually
  intro t ht
  refine ⟨C, ?_⟩
  filter_upwards [ha.sublinear.eventually_lt_const ht, eventually_gt_atTop 0] with j hj hj'
  exact (hm j).trans (exp_le_exp.mpr (add_le_add le_rfl
    ((div_lt_iff₀ (Nat.cast_pos.mpr hj' : (0 : ℝ) < j)).mp hj).le))

/-- The negative part of the cut is finite. The remaining coefficients have
exponents bounded by an arbitrarily small positive multiple of the degree. -/
theorem Front.cut_slow (hf : Front F) (N : ℕ) : Slow (cut F N) := by
  obtain ⟨D, hD⟩ := hf
  apply slow_of_eventually
  intro t ht
  obtain ⟨m, hm⟩ := eventually_atTop.mp (d_sublinear.eventually_lt_const ht)
  refine ⟨D, ?_⟩
  filter_upwards [eventually_ge_atTop (N+m+1)] with j hj
  have hpos : (0 : ℝ) < ↑(j-N) := Nat.cast_pos.mpr (by omega)
  have hle : d (j-N) ≤ t * ↑(j-N) := ((div_lt_iff₀ hpos).mp (hm (j-N) (by omega))).le
  rw [cut, ← Int.natCast_sub (by omega : N ≤ j)]
  exact (hD (j-N)).trans (exp_le_exp.mpr (add_le_add le_rfl
    (hle.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) ht.le))))

end IBWS.Interp
