module

public import IBWS.ConstructionA
public import IBWS.Midpoint

@[expose] public section

/-! # Neither tail of the two-point weights has a strong limit

At the midpoint edges the orthogonal projections converge weakly to half
the identity. The projection identity for the squared norm rules out norm
convergence on every nonzero vector. Reflection about the origin interchanges
the two weight values, giving the same obstruction on the other half-line.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace IBWS
variable {P A B : ℤ → FibreOp} {T R : ShiftOp}

private def midEdge (k : ℕ) : ℤ := edgeA (midIndex k)

private theorem midEdge_tendsto : Tendsto midEdge atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (edgeA_strict.tendsto_atTop.comp tendsto_midIndex)

private theorem midEdge_family (hs : SystemA P A B T R) :
    MidFamily (fun k => P (midEdge k)) := by
  intro k
  have he : (fun x => if aA (midEdge k) x = 1 then (1 : ℝ) else 0) = mid k := by
    funext x
    rw [midEdge, aA_eq, hA_step_nonneg x (by positivity), Int.natAbs_natCast,
      block_eq edgeA_strict le_rfl (edgeA_strict (Nat.lt_succ_self _)), sigma_midIndex]
    by_cases ht : 2^k ≤ (x k).val <;> norm_num [ht, mid]
  rw [← he]
  exact hs.pMult _

private theorem projection_recovery (hs : SystemA P A B T R) (i : ℤ) (v : Fibre) :
    (1 - (65536 : ℂ)⁻¹)⁻¹ • (A i v - (65536 : ℂ)⁻¹ • v) = P i v := by
  have h : A i v - (65536 : ℂ)⁻¹ • v = (1 - (65536 : ℂ)⁻¹) • P i v := by
    rw [hs.formula, smul_sub, sub_smul, one_smul]
    abel
  rw [h, inv_smul_smul₀ (by norm_num : 1 - (65536 : ℂ)⁻¹ ≠ 0)]

private theorem reflected_action (hs : SystemA P A B T R) (v : Fibre) (i : ℤ) :
    (1 + (65536 : ℂ)⁻¹) • v - A (-i-1) v = A i v := by
  apply Lp.ext
  filter_upwards [hs.mult i v, hs.mult (-i-1) v,
    Lp.coeFn_sub ((1 + (65536 : ℂ)⁻¹) • v) (A (-i-1) v),
    Lp.coeFn_smul (1 + (65536 : ℂ)⁻¹) v] with x ha hb hsub hsm
  have he : hA x (-i-1+1) - hA x (-i-1) = -(hA x (i+1) - hA x i) := by
    rw [show -i-1+1 = -i by omega, show -i-1 = -(i+1) by omega]
    simp only [hA, Int.natAbs_neg, neg_sub]
  rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, ha, hb, ← sub_mul]
  congr 1
  rw [aA_eq, aA_eq, he]
  rcases hA_step x i with h | h <;> norm_num [h]

/-- Even on a single nonzero vector, the positive weights fail to converge. -/
theorem SystemA.no_limit_pos (hs : SystemA P A B T R) {v : Fibre} (hv : v ≠ 0) (w : Fibre) :
    ¬ Tendsto (fun i : ℤ => A i v) atTop (𝓝 w) := by
  intro ht
  let c := (65536 : ℂ)⁻¹
  let z := (1-c)⁻¹ • (w - c • v)
  have hP : Tendsto (fun k => P (midEdge k) v) atTop (𝓝 z) := by
    have h := ((ht.comp midEdge_tendsto).sub (tendsto_const_nhds (x := c • v))).const_smul
      (1-c)⁻¹
    exact h.congr' (Eventually.of_forall fun k => projection_recovery hs (midEdge k) v)
  have hz : z = (2 : ℂ)⁻¹ • v := by
    apply ext_inner_left ℂ
    intro u
    exact tendsto_nhds_unique ((tendsto_const_nhds (x := u)).inner hP)
      ((midEdge_family hs).weak u v)
  have hp : inner ℂ z z = inner ℂ v z := by
    apply tendsto_nhds_unique (hP.inner hP)
    refine ((tendsto_const_nhds (x := v)).inner hP).congr' (Eventually.of_forall ?_)
    intro k
    obtain ⟨_,_,hi,hself⟩ := hs.proj (midEdge k)
    change inner ℂ v (P (midEdge k) v) = inner ℂ (P (midEdge k) v) (P (midEdge k) v)
    rw [hself, ← ContinuousLinearMap.comp_apply, hi]
  rw [hz, inner_smul_left] at hp
  have hn : inner ℂ v ((2 : ℂ)⁻¹ • v) ≠ 0 := by
    rw [inner_smul_right]
    exact mul_ne_zero (by norm_num) (mt inner_self_eq_zero.mp hv)
  exact (show starRingEnd ℂ ((2 : ℂ)⁻¹) ≠ 1 by rw [map_inv₀, map_ofNat]; norm_num)
    (mul_right_cancel₀ hn (hp.trans (one_mul _).symm))

/-- The reflected sequence has no limit either. -/
theorem SystemA.no_limit_neg (hs : SystemA P A B T R) {v : Fibre} (hv : v ≠ 0) (w : Fibre) :
    ¬ Tendsto (fun i : ℤ => A i v) atBot (𝓝 w) := by
  intro ht
  have hneg : Tendsto (fun i : ℤ => -i-1) atTop atBot := by
    apply tendsto_atBot.mpr
    intro j
    filter_upwards [eventually_ge_atTop (-j)] with i hi
    omega
  exact hs.no_limit_pos hv _ (((tendsto_const_nhds (x := (1 + (65536 : ℂ)⁻¹) • v)).sub
    (ht.comp hneg)).congr' (Eventually.of_forall (reflected_action hs v)))

private theorem nonzero_vector (hs : SystemA P A B T R) : ∃ v : Fibre, v ≠ 0 := by
  by_contra! h
  exact (hs.proj 0).1 (ContinuousLinearMap.ext fun v => h (P 0 v))

theorem noStrongA (hs : SystemA P A B T R) :
    ¬ ∃ L : FibreOp, ∀ v : Fibre, Tendsto (fun i : ℤ => A i v) atTop (𝓝 (L v)) := by
  rintro ⟨L,hL⟩
  obtain ⟨v,hv⟩ := nonzero_vector hs
  exact hs.no_limit_pos hv (L v) (hL v)

theorem noStrongA_neg (hs : SystemA P A B T R) :
    ¬ ∃ L : FibreOp, ∀ v : Fibre, Tendsto (fun i : ℤ => A i v) atBot (𝓝 (L v)) := by
  rintro ⟨L,hL⟩
  obtain ⟨v,hv⟩ := nonzero_vector hs
  exact hs.no_limit_neg hv (L v) (hL v)

end IBWS
