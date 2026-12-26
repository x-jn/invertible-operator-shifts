module

public import IBWS.Tilt
public import IBWS.Annulus
public import IBWS.AsymptoticB
public import IBWS.Propagation
public import IBWS.Joint

@[expose] public section

/-! # Scalar uniqueness with vanishing slopes

Both Laurent polynomials have a fixed positive lower bound somewhere on the
unit circle. Propagation places those bounds on one disk, where Poisson–Jensen
contradicts the estimate obtained from the vanishing convolutions. -/

open Filter Real
namespace IBWS

theorem uniqueB {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (h g : ℤ → ℝ)
    (hcros : CrossingB ε h g) (F b : ℤ → ℂ)
    (hf : ConvPair (fun i => exp (h i)) (fun i => exp (g i)) F b) : False := by
  obtain ⟨C,hC,hcoeff⟩ := tilted_bounds hf
  obtain ⟨D,hD,N,hgood⟩ := annulus_good hf.nonzero
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (budgetB hε C D hC hD)
  obtain ⟨j,hj,hcut⟩ := hcros (max N J)
  let c := cB ε j
  let L := edgeB j
  let M := edgeB (j+1)
  let U := upperB C L M
  have hc : 0 < c := cB_pos hε j
  have hc1 : c ≤ 1 := (cB_le ε j).trans hε1
  have hU : 0 ≤ U := by
    unfold U upperB
    exact add_nonneg (add_nonneg (log_nonneg (by simp)) (log_nonneg hC)) (by positivity)
  have hK := add_nonneg hU hD
  have hM : N ≤ M := (le_max_left _ _).trans
    (hj.trans ((Nat.le_succ j).trans (edgeB_strict.id_le _)))
  obtain ⟨hF,hb,hprod⟩ := hcoeff L M c hc hcut
  obtain ⟨hfa,hfb⟩ := annulus_factor _ L M c C hc hc1 hC hF
  obtain ⟨hga,hgb⟩ := annulus_factor _ L M c C hc hc1 hC hb
  obtain ⟨hf0,hg0⟩ := hgood M hM c hc hc1
  have eq : U - (U + D) = -D := by ring
  have pf := propagate _ c U (U+D) hc hc1 hK hfa hfb (by rw [eq]; exact hf0)
  have pg := propagate _ c U (U+D) hc hc1 hK hga hgb (by rw [eq]; exact hg0)
  have hl := joint_center _ _ c U (exp (230/c) * (U+D)) (prodB C L M c)
    hc hc1 (mul_nonneg (exp_pos _).le hK) hfa hga hfb hgb pf pg
    (annulus_prod _ _ L M c C hc hc1 hC hprod)
  exact (hJ j ((le_max_right _ _).trans hj)).not_ge hl

end IBWS
