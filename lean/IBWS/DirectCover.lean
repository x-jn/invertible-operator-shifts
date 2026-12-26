module

public import IBWS.DirectSpec

@[expose] public section

/-! # Propagating a lower bound around the circle -/

open Real Filter Metric
open scoped Topology
namespace IBWS.Interp.Direct

private theorem split_arc {x y r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : |x-y| ≤ r+s) : ∃ z : ℝ, |x-z| ≤ r ∧ |z-y| ≤ s := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  refine ⟨max (x-r) (y-s), ?_, ?_⟩
  · rw [abs_le, neg_le_sub_iff_le_add, sub_le_comm]
    exact ⟨max_le (by linarith) (by linarith), le_max_left _ _⟩
  · rw [abs_sub_comm]
    rw [abs_le, neg_le_sub_iff_le_add, sub_le_comm]
    exact ⟨max_le (by linarith) (by linarith), le_max_right _ _⟩

/-- Each halving enlarges the arc by a fixed angle. Its center may depend on the scale. -/
theorem cover_cost {g : ℝ → ℂ → ℂ}
    (base : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ Low (g t) t (cost t) ζ)
    (step : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x y : ℝ, |x-y| ≤ 1/1000000 →
      Low (g (2*t)) (2*t) (cost (2*t)) (Complex.exp (x*Complex.I)) →
      Low (g t) t (cost t) (Complex.exp (y*Complex.I))) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Good (g t) t (cost t) := by
  have unit (ζ : ℂ) (hζ : ‖ζ‖ = 1) : Complex.exp (ζ.arg * Complex.I) = ζ := by
    simpa only [hζ, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I ζ
  have hd : Tendsto (fun t : ℝ => 2*t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [mul_zero] using ht.const_mul 2
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos (by norm_num) ht
  have arc (n : ℕ) : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ ζ : ℂ, ∀ y : ℝ,
      |ζ.arg - y| ≤ (n : ℝ)/1000000 → Low (g t) t (cost t) (Complex.exp (y*Complex.I)) := by
    induction n with
    | zero =>
      filter_upwards [base] with t ht
      obtain ⟨ζ, hζ, h⟩ := ht
      refine ⟨ζ, fun y hy => ?_⟩
      rw [Nat.cast_zero, zero_div, abs_nonpos_iff, sub_eq_zero] at hy
      rwa [← hy, unit ζ hζ]
    | succ n ih =>
      filter_upwards [step, hd.eventually ih] with t ht hprev
      obtain ⟨ζ, hζ⟩ := hprev
      refine ⟨ζ, fun y hy => ?_⟩
      rw [Nat.cast_succ, add_div] at hy
      obtain ⟨z, hz, hzy⟩ := split_arc (by positivity) (by positivity) hy
      exact ht z y hzy (hζ z hz)
  filter_upwards [arc 8000000] with t ht
  obtain ⟨ζ, hζ⟩ := ht
  intro w hw
  have h := hζ w.arg (by
    norm_num
    linarith only [Complex.abs_arg_sub_arg_lt ζ w, Real.pi_le_four])
  rwa [unit w hw] at h

end IBWS.Interp.Direct
