module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

@[expose] public section

/-! # A weak-operator test for vanishing of compact operators -/

open Filter
open scoped Topology

namespace IBWS

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A finite-rank map factors through the compact identity on its range. -/
theorem finiteRank_compact (D : H →L[ℂ] H)
    (hd : FiniteDimensional ℂ (LinearMap.range D.toLinearMap)) : IsCompactOperator D := by
  have hc := (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ)).2 hd
  exact (hc.comp_clm D.rangeRestrict).clm_comp (LinearMap.range D.toLinearMap).subtypeL

/-- A contractive sequence with weak operator limit I/2 detects compact maps
through its off-diagonal compressions. Only the image under the compact
operator is passed to a norm-convergent subsequence. -/
theorem compact_test [CompleteSpace H] {P : ℕ → H →L[ℂ] H}
    (hp : ∀ k, ‖P k‖ ≤ 1)
    (hw : ∀ u v : H, Tendsto (fun k => inner ℂ u (P k v)) atTop
      (𝓝 (inner ℂ u ((2:ℂ)⁻¹ • v))))
    (B : H →L[ℂ] H) (hb : IsCompactOperator B)
    (ht : Tendsto (fun k => ‖P k ∘L B ∘L (1 - P k)‖) atTop (𝓝 0)) :
    B = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  change B v = 0
  have hP (k : ℕ) (u : H) : ‖P k u‖ ≤ ‖u‖ := by
    simpa only [one_mul] using (P k).le_of_opNorm_le (hp k) u
  obtain ⟨K, hK, hsub⟩ := hb.image_closedBall_subset_compact (‖v‖ + ‖v‖)
  have hmem (k : ℕ) : B (v - P k v) ∈ K := by
    refine hsub ⟨v - P k v, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_sub_le _ _).trans (add_le_add_right (hP k v) _)
  obtain ⟨w, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  change Tendsto (fun n => B (v - P (φ n) v)) atTop (𝓝 w) at hlim
  have htop := hφ.tendsto_atTop
  -- Uniform contractivity lets us replace the compact images by w.
  have hsmall : Tendsto (fun n => P (φ n) (B (v - P (φ n) v))) atTop (𝓝 0) := by
    refine squeeze_zero_norm
      (fun n => (P (φ n) ∘L B ∘L (1 - P (φ n))).le_opNorm v) ?_
    simpa only [Function.comp_def, zero_mul] using (ht.comp htop).mul_const ‖v‖
  have herr : Tendsto (fun n => P (φ n) (B (v - P (φ n) v) - w)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => hP (φ n) _) ?_
    simpa only [sub_self, norm_zero] using (hlim.sub_const w).norm
  have hw0 : Tendsto (fun n => P (φ n) w) atTop (𝓝 0) := by
    simpa only [map_sub, sub_sub_cancel, sub_self] using hsmall.sub herr
  have hzero : w = 0 := by
    have hi := tendsto_nhds_unique ((hw w w).comp htop)
      ((tendsto_const_nhds (x := w)).inner hw0)
    simpa [inner_smul_right, inner_self_eq_zero] using hi
  -- The same subsequence has weak limit Bv/2, tested against Bv.
  rw [hzero] at hlim
  have hweak := (hw (ContinuousLinearMap.adjoint B (B v)) v).comp htop
  simp only [Function.comp_def, ContinuousLinearMap.adjoint_inner_left,
    inner_smul_right] at hweak
  have hstrong := (tendsto_const_nhds (x := B v)).inner (𝕜 := ℂ) hlim
  simp only [map_sub, inner_sub_right, inner_zero_right] at hstrong
  have hz : (1 - (2 : ℂ)⁻¹) * inner ℂ (B v) (B v) = 0 := by
    rw [sub_mul, one_mul]
    exact tendsto_nhds_unique (tendsto_const_nhds.sub hweak) hstrong
  exact inner_self_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by norm_num))

end IBWS
