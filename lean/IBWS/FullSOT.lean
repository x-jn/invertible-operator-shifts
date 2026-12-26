module

public import IBWS.StrongSpec
public import Mathlib.Analysis.Normed.Lp.lpHolder

@[expose] public section

/-! # Strong convergence from the coordinate copies of the fibre -/

noncomputable section

open Filter
open scoped Topology

namespace IBWS

/-- A uniformly bounded sequence that converges to the same fibre operator on each
coordinate copy converges strongly to the induced diagonal operator. -/
theorem full_sot {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : ℕ → Op (Seq H)} {X : Op H} {K : ℝ}
    (hA : ∀ m, 0 < m → ‖A m‖ ≤ K)
    (hp : ∀ (i : ℤ) (v : H), Tendsto (fun m => A m (lp.single 2 i v)) atTop
      (𝓝 (lp.single 2 i (X v) : Seq H))) :
    ∃ Y : Op (Seq H), (∀ (f : Seq H) (i : ℤ), Y f i = X (f i)) ∧ SOT A Y := by
  let Y : Op (Seq H) := lp.mapCLM 2 (fun _ : ℤ => X) (norm_nonneg X) (fun _ => le_rfl)
  refine ⟨Y, fun _ _ => rfl, ?_⟩
  intro f
  let cut (g : Seq H) (s : Finset ℤ) : Seq H := ∑ i ∈ s, lp.single 2 i (g i)
  have hcut (g : Seq H) : Tendsto (cut g) atTop (𝓝 g) :=
    lp.hasSum_single ENNReal.ofNat_ne_top g
  have hfin (s : Finset ℤ) :
      Tendsto (fun m => A m (cut f s)) atTop (𝓝 (cut (Y f) s)) := by
    simp only [cut, map_sum]
    exact tendsto_finsetSum s fun i _ => hp i (f i)
  have htail : Tendsto (fun s => K * dist f (cut f s)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := f)).dist (hcut f)).const_mul K
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hthird : 0 < ε / 3 := by positivity
  obtain ⟨s, hs, hys⟩ := ((htail.eventually (gt_mem_nhds hthird)).and
    (Metric.tendsto_nhds.mp (hcut (Y f)) _ hthird)).exists
  filter_upwards [eventually_gt_atTop 0, Metric.tendsto_nhds.mp (hfin s) _ hthird] with m hm hms
  have hleft : dist (A m f) (A m (cut f s)) < ε / 3 := by
    refine lt_of_le_of_lt ?_ hs
    rw [dist_eq_norm, ← map_sub, dist_eq_norm]
    exact (A m).le_of_opNorm_le (hA m hm) _
  exact (dist_triangle4 _ _ _ _).trans_lt
    ((add_lt_add (add_lt_add hleft hms) hys).trans_eq (by ring))

end IBWS
