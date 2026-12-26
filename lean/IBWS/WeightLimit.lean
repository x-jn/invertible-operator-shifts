module

public import IBWS.EdgesB
public import IBWS.Measure

@[expose] public section

/-! # Almost sure fibre limits and uniform edge decay for the second system

The logarithm decreases in the integer coordinate. On blocks of negative
sign it drops on the positive half-line, and on blocks of positive sign it
grows towards the negative end. The cost of a single such block eventually
exceeds any prescribed bound. -/

open Filter MeasureTheory
open scoped Topology
namespace IBWS

variable {ε : ℝ}

private theorem logB_at_pos (ε : ℝ) (x : X) (n : ℕ) :
    logB ε x (n : ℤ) = radialB ε x (-1) n := by
  simp [logB]

private theorem logB_at_neg (ε : ℝ) (x : X) (n : ℕ) :
    logB ε x (-(n : ℤ)) = radialB ε x 1 n := by
  rw [logB_of_nonpos ε x (neg_nonpos.mpr (Int.natCast_nonneg n)), Int.natAbs_neg,
    Int.natAbs_natCast]

/-- Both signs occur arbitrarily late on almost every fibre. -/
theorem logB_limits (hε : 0 < ε) :
    ∀ᵐ x ∂μX, Tendsto (logB ε x) atTop atBot ∧ Tendsto (logB ε x) atBot atTop := by
  filter_upwards [μX_ae_interior] with x hx
  obtain ⟨m, hm⟩ := eventually_atTop.mp hx
  have h0 := logB_zero ε x
  have ha := logB_anti hε x
  constructor
  · refine tendsto_atBot.mpr fun a => ?_
    obtain ⟨J, hJ⟩ := eventually_atTop.mp ((cB_cost hε).eventually (eventually_ge_atTop (-a / 2)))
    obtain ⟨j, hj, hs⟩ := (sigma_signs hm J).2
    filter_upwards [eventually_ge_atTop (edgeB (j+1) : ℤ)] with i hi
    refine (ha hi).trans ?_
    have h := (ha (Int.natCast_nonneg (edgeB j))).trans_eq h0
    rw [logB_at_pos] at h
    rw [logB_at_pos, radialB_in_block ε x (-1) (edgeB_strict (Nat.lt_succ_self j)).le le_rfl,
      hs, Int.cast_neg, Int.cast_one]
    linarith only [h, hJ j hj]
  · refine tendsto_atTop.mpr fun a => ?_
    obtain ⟨J, hJ⟩ := eventually_atTop.mp ((cB_cost hε).eventually (eventually_ge_atTop (a / 2)))
    obtain ⟨j, hj, hs⟩ := (sigma_signs hm J).1
    filter_upwards [eventually_le_atBot (-(edgeB (j+1) : ℤ))] with i hi
    refine le_trans ?_ (ha hi)
    have h := h0.symm.trans_le (ha (neg_nonpos.mpr (Int.natCast_nonneg (edgeB j))))
    rw [logB_at_neg] at h
    rw [logB_at_neg, radialB_in_block ε x 1 (edgeB_strict (Nat.lt_succ_self j)).le le_rfl,
      hs, Int.cast_one]
    linarith only [h, hJ j hj]

theorem wB_limits (hε : 0 < ε) :
    ∀ᵐ x ∂μX, Tendsto (wB ε x) atTop (𝓝 0) ∧ Tendsto (wB ε x) atBot atTop := by
  filter_upwards [logB_limits hε] with x hx
  exact ⟨Real.tendsto_exp_atBot.comp hx.1, Real.tendsto_exp_atTop.comp hx.2⟩

theorem tendsto_radiusB : Tendsto radiusB cofinite atTop := by
  rw [← Nat.cofinite_eq_atTop]
  apply Tendsto.cofinite_of_finite_preimage_singleton
  intro n
  refine (Set.finite_Icc (-(n:ℤ) - 1) (n:ℤ)).subset ?_
  intro i hi
  change radiusB i = n at hi
  rw [Set.mem_Icc]
  unfold radiusB at hi
  split at hi <;> omega

theorem aB_tail (hε : 0 < ε) :
    Tendsto (fun i : ℤ => 1 - Real.exp (-2 * costB ε (radiusB i))) cofinite (𝓝 0) := by
  have hc : Tendsto (fun i => costB ε (radiusB i)) cofinite (𝓝 0) :=
    (cB_tendsto hε).comp ((tendsto_block edgeB_strict).comp tendsto_radiusB)
  simpa using ((hc.const_mul (-2)).rexp.const_sub 1)

end IBWS
