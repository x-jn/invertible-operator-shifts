module

public import IBWS.StrongSpec
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

@[expose] public section

/-! # Continuous functional calculus along strongly convergent sequences

The compact-domain induction adapts Mathlib's `continuous_cfcHomSuperset_left`
(Jireh Loreaux, copyright 2025, Apache 2.0) to convergence after evaluation
at each vector.
-/

noncomputable section

open Filter
open scoped Topology ContinuousFunctionalCalculus

namespace IBWS

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X Y : Op H} {A : ℕ → Op H}

/-- A strongly convergent sequence of operators is uniformly bounded. -/
theorem SOT.bounded (hA : SOT A X) : ∃ C : ℝ, ∀ j, ‖A j‖ ≤ C := by
  apply banach_steinhaus
  intro v
  simpa [bddAbove_def, Set.forall_mem_range] using (hA v).norm.bddAbove_range

theorem SOT.mul (hA : SOT A X) {B : ℕ → Op H} (hB : SOT B Y) :
    SOT (fun j => A j * B j) (X * Y) := by
  intro v
  obtain ⟨C, hC⟩ := hA.bounded
  have hz : Tendsto (fun j => B j v - Y v) atTop (𝓝 0) := by
    simpa using (hB v).sub (tendsto_const_nhds (x := Y v))
  have hzero : Tendsto (fun j => A j (B j v - Y v)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => (A j).le_of_opNorm_le (hC j) _) ?_
    simpa using hz.norm.const_mul C
  change Tendsto (fun j => A j (B j v)) atTop (𝓝 (X (Y v)))
  simpa only [map_sub, sub_add_cancel, zero_add] using hzero.add (hA (Y v))

private theorem cfc_dist_apply {s : Set ℝ} [CompactSpace s]
    (hx : IsSelfAdjoint X) (hs : spectrum ℝ X ⊆ s) (f g : C(s, ℝ)) (v : H) :
    dist (cfcHomSuperset hx hs f v) (cfcHomSuperset hx hs g v) ≤ dist f g * ‖v‖ := by
  rw [dist_eq_norm]
  change ‖(cfcHomSuperset hx hs f - cfcHomSuperset hx hs g) v‖ ≤ _
  rw [← map_sub]
  apply ContinuousLinearMap.le_of_opNorm_le
  rw [dist_eq_norm, cfcHomSuperset_apply]
  rw [(isometry_cfcHom (R := ℝ) X hx).norm_map_of_map_zero (map_zero (cfcHom hx))]
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro i
  exact (f - g).norm_coe_le_norm ⟨i, hs i.property⟩

private theorem sot_cfc_compact (hA : SOT A X) (ha : ∀ j, IsSelfAdjoint (A j))
    (hx : IsSelfAdjoint X) {s : Set ℝ} [CompactSpace s] (hs : ∀ j, spectrum ℝ (A j) ⊆ s)
    (hsx : spectrum ℝ X ⊆ s) (f : C(s, ℝ)) :
    SOT (fun j => cfcHomSuperset (ha j) (hs j) f) (cfcHomSuperset hx hsx f) := by
  induction f using ContinuousMap.induction_on_of_compact with
  | const r =>
    have he : ContinuousMap.const s r = algebraMap ℝ C(s, ℝ) r := rfl
    simp only [he, AlgHomClass.commutes]
    exact fun _ => tendsto_const_nhds
  | id => simpa only [cfcHomSuperset_id] using hA
  | star_id =>
    simp only [map_star, cfcHomSuperset_id, fun j => (ha j).star_eq, hx.star_eq]
    exact hA
  | add f g hf hg =>
    simp only [map_add]
    exact fun v => (hf v).add (hg v)
  | mul f g hf hg => simpa only [map_mul] using hf.mul hg
  | frequently f hf =>
    intro v
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hthird : 0 < ε / 3 := by positivity
    obtain ⟨δ, hδ, hδv⟩ := exists_pos_mul_lt hthird ‖v‖
    rw [mul_comm] at hδv
    obtain ⟨g, hg, hlim⟩ := frequently_iff.mp hf (Metric.closedBall_mem_nhds f hδ)
    have hgf : dist g f * ‖v‖ < ε / 3 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Metric.mem_closedBall.mp hg)
        (norm_nonneg v)) hδv
    filter_upwards [Metric.tendsto_nhds.mp (hlim v) _ hthird] with j hj
    have hleft := (cfc_dist_apply (ha j) (hs j) f g v).trans_lt
      (by rwa [dist_comm] : dist f g * ‖v‖ < ε / 3)
    have hright := (cfc_dist_apply hx hsx g f v).trans_lt hgf
    exact (dist_triangle4 _ _ _ _).trans_lt
      ((add_lt_add (add_lt_add hleft hj) hright).trans_eq (by ring))

/-- A continuous real function preserves strong convergence of self-adjoint operators. -/
theorem SOT.cfc (hA : SOT A X) (ha : ∀ j, IsSelfAdjoint (A j)) (hx : IsSelfAdjoint X)
    (f : ℝ → ℝ) (hf : Continuous f) : SOT (fun j => cfc f (A j)) (cfc f X) := by
  obtain ⟨C, hC⟩ := hA.bounded
  let s := Metric.closedBall (0 : ℝ) (max C ‖X‖)
  have : CompactSpace s := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hs : ∀ j, spectrum ℝ (A j) ⊆ s := fun j =>
    (spectrum.subset_closedBall_norm (A j)).trans
      (Metric.closedBall_subset_closedBall ((hC j).trans (le_max_left _ _)))
  have hsx : spectrum ℝ X ⊆ s :=
    (spectrum.subset_closedBall_norm X).trans (Metric.closedBall_subset_closedBall (le_max_right _ _))
  have he {Z : Op H} (hz : IsSelfAdjoint Z) (hsz : spectrum ℝ Z ⊆ s) :
      cfcHomSuperset hz hsz ⟨_, (hf.continuousOn (s := s)).domRestrict⟩ = _root_.cfc f Z := by
    rw [cfc_apply _ _ hz hf.continuousOn]
    rfl
  simpa only [he] using sot_cfc_compact hA ha hx hs hsx ⟨_, hf.continuousOn.domRestrict⟩

end IBWS
