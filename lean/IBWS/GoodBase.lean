module

public import IBWS.AnalyticSpec
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # A uniform lower bound away from the boundary

The identity theorem puts a nonzero value near every centre. The resulting
open cover is increasing in the allowed logarithmic deficit, so one deficit
works on a compact subdisk. -/

open Filter Metric Real Set
open scoped Topology

namespace IBWS.Interp

theorem good_base {f : ℂ → ℂ} (ha : ∀ z : ℂ, ‖z‖ < 1 → AnalyticAt ℂ f z)
    (hn : ∃ z : ℂ, ‖z‖ < 1 ∧ f z ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 1/4 ≤ t → t ≤ 1/2 → Good f t B := by
  let U (B : ℝ) := ⋃ (q : ℂ) (_ : exp (-B) ≤ ‖f q‖), ball q (1/32)
  have hu (B : ℝ) : IsOpen (U B) := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
  have hm : Monotone U := by
    intro B C hBC x hx
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨q, (exp_le_exp.mpr (neg_le_neg hBC)).trans hq, hxq⟩
  have hc : closedBall (0 : ℂ) (3/4) ⊆ ⋃ B, U B := by
    intro x hx
    have hx' : x ∈ ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hx) (by norm_num))
    have hq : ∃ q ∈ ball x (1/32), f q ≠ 0 := by
      by_contra! h
      have he : f =ᶠ[𝓝 x] 0 := by
        filter_upwards [ball_mem_nhds x (by norm_num : (0:ℝ) < 1/32)] with q hq
        exact h q hq
      have hf : AnalyticOnNhd ℂ f (ball 0 1) := fun z hz => ha z (mem_ball_zero_iff.mp hz)
      obtain ⟨z, hz, hne⟩ := hn
      exact hne (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_ball hx' he
        (mem_ball_zero_iff.mpr hz))
    obtain ⟨q, hxq, hne⟩ := hq
    refine mem_iUnion.mpr ⟨-log ‖f q‖, mem_iUnion₂.mpr ⟨q, ?_, mem_ball_comm.mp hxq⟩⟩
    rw [neg_neg, exp_log (norm_pos_iff.mpr hne)]
  obtain ⟨B, hB⟩ := (isCompact_closedBall _ _).elim_directed_cover U hu hc hm.directed_le
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro t ht ht' ζ hζ
  have hx : rad t ζ ∈ closedBall (0 : ℂ) (3/4) := by
    rw [mem_closedBall_zero_iff, rad, norm_mul, hζ, mul_one, Complex.norm_of_nonneg (by linarith)]
    linarith
  obtain ⟨q, hq, hdist⟩ := mem_iUnion₂.mp (hm (le_max_right 0 B) (hB hx))
  exact ⟨q, (mem_ball_iff_norm'.mp hdist).le.trans (by linarith), hq⟩

end IBWS.Interp
