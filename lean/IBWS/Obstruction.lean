module

public import IBWS.StrongCFC
public import IBWS.OrderLimit
public import IBWS.Windows
public import IBWS.WindowSpectrum

@[expose] public section

/-! # A common obstruction for all operators satisfying a power estimate

Two disjoint continuous spectral windows suffice. We pass to a strong limit
only after obtaining a norm bound for the product of the two windows. -/

open Filter
open scoped Topology
namespace IBWS
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : ℕ → Op H} {X D : Op H} {n : ℕ → ℕ} {a b : ℝ}

private theorem windows_zero (hA : ∀ j, 0 ≤ A j) (hn : Tendsto n atTop atTop)
    (hlim : SOT A X) (ha : 0 < a) (hab : a < b) (hd : PowerBound A n D) (v : H) :
    cfc (highWin b) X (D (cfc (lowWin a) X v)) = 0 := by
  have hb := ha.trans hab
  have hsa : ∀ j, IsSelfAdjoint (A j) := fun j => IsSelfAdjoint.of_nonneg (hA j)
  have hx := IsSelfAdjoint.of_nonneg (hlim.nonneg hA)
  have hl := hlim.cfc hsa hx (lowWin a) (lowWin_continuous a)
  have hh := hlim.cfc hsa hx (highWin b) (highWin_continuous b)
  have hconst : SOT (fun _ => D) D := fun _ => tendsto_const_nhds
  have hp := ((hh.mul (hconst.mul hl)) v).norm
  obtain ⟨K,hK,hd⟩ := hd
  have hpw : Tendsto (fun j => (a/b)^(n j) * (K * ‖v‖)) atTop (𝓝 0) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg ha.le hb.le) ((div_lt_one hb).mpr hab)).comp hn
    simpa only [Function.comp_def,zero_mul] using (ht.mul_const (K * ‖v‖))
  have ht : Tendsto (fun j => ‖cfc (highWin b) (A j) (D (cfc (lowWin a) (A j) v))‖)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpw
      (Eventually.of_forall fun _ => norm_nonneg _)
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hb _), mul_comm]
    refine (highWin_bound (hA j) hb _ _).trans ((hd j hj _).trans ?_)
    exact (mul_le_mul_of_nonneg_left (lowWin_bound (hA j) ha _ v) hK).trans_eq
      (mul_left_comm K _ _)
  exact norm_eq_zero.mp (tendsto_nhds_unique hp ht)

omit [CompleteSpace H] in
private theorem nonzero_image {L : Op H} (h : L ≠ 0) : ∃ v : H, L v ≠ 0 := by
  by_contra! hz
  exact h (ContinuousLinearMap.ext hz)

/-- One pair of nonzero vectors annihilates every admissible compression.
The bound K may depend on the tested operator. -/
theorem power_obstruction (hA : ∀ j, 0 ≤ A j) (hn : Tendsto n atTop atTop)
    (hlim : SOT A X) (hns : Nonscalar X) :
    ∃ f u : H, f ≠ 0 ∧ u ≠ 0 ∧ ∀ D : Op H, PowerBound A n D → inner ℂ u (D f) = 0 := by
  obtain ⟨a,b,ha,hab,hl,hh⟩ := window_pair (hlim.nonneg hA) hns
  obtain ⟨v,hv⟩ := nonzero_image hl
  obtain ⟨w,hw⟩ := nonzero_image hh
  have hsym : IsSelfAdjoint (cfc (highWin b) X) := cfc_predicate _ _
  refine ⟨_,_,hv,hw,fun D hd => ?_⟩
  refine (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsym w (D (cfc (lowWin a) X v))).trans ?_
  simp only [ContinuousLinearMap.coe_coe, windows_zero hA hn hlim ha hab hd v,inner_zero_right]

end IBWS
