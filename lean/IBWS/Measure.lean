module

public import IBWS.Common
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.Haar.Basic

@[expose] public section

/-! Normalized additive Haar probability on the compact product of cyclic groups.
Translation invariance alone gives the needed one-coordinate marginals.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal

namespace IBWS

def wholeX : TopologicalSpace.PositiveCompacts X :=
  ⟨⟨univ, isCompact_univ⟩, by simp⟩

/-- Uniform probability on the space of letters. -/
def μX : Measure X := Measure.addHaarMeasure wholeX

instance : μX.IsAddHaarMeasure := by unfold μX; infer_instance

instance : IsProbabilityMeasure μX :=
  ⟨Measure.addHaarMeasure_self (K₀ := wholeX)⟩

/-- Each particular value of the `k`-th digit has probability `1 / q k`. -/
theorem μX_coord (k : ℕ) (a : ZMod (q k)) :
    μX {x : X | x k = a} = (q k : ℝ≥0∞)⁻¹ := by
  have h (b : ZMod (q k)) :
      μX ((fun x : X => x k) ⁻¹' {b}) = μX {x : X | x k = a} := by
    let t : X := Pi.single k (a - b)
    have ht : t k + b = a := by simp [t]
    rw [← measure_preimage_add μX t {x : X | x k = a}]
    congr 1
    ext x
    change x k = b ↔ t k + x k = a
    exact ⟨fun e => e.symm ▸ ht, fun e => add_left_cancel (e.trans ht.symm)⟩
  have hs := sum_measure_preimage_singleton (μ := μX) (f := fun x : X => x k)
    Finset.univ (fun b _ => (measurable_pi_apply k) (measurableSet_singleton b))
  simp only [h, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    Finset.coe_univ, preimage_univ, measure_univ] at hs
  have hq : (q k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [← ENNReal.inv_mul_cancel_left hq (ENNReal.natCast_ne_top _) (b := μX _), hs, mul_one]

/-- The geometric sum over all coordinates is finite, so almost every sequence
eventually avoids any prescribed sequence of individual digits. -/
theorem μX_ae_avoid (a : X) :
    ∀ᵐ x ∂μX, ∀ᶠ k in atTop, x k ≠ a k := by
  apply ae_eventually_notMem (s := fun k => {x : X | x k = a k})
  simp only [μX_coord, q, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow,
    ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
  finiteness

/-- Almost surely every sufficiently late digit is strictly inside its range. -/
theorem μX_ae_interior :
    ∀ᵐ x ∂μX, ∀ᶠ k in atTop, 0 < (x k).val ∧ (x k).val + 1 < q k := by
  let last : X := fun k => ((q k - 1 : ℕ) : ZMod (q k))
  filter_upwards [μX_ae_avoid 0, μX_ae_avoid last] with x hx hy
  filter_upwards [hx, hy] with k h0 h1
  have hq : 0 < q k := NeZero.pos _
  have ha : (x k).val ≠ 0 := mt (ZMod.val_eq_zero _).mp h0
  have hb : (x k).val ≠ q k - 1 := by
    intro he
    apply h1
    apply ZMod.val_injective
    exact he.trans (ZMod.val_natCast_of_lt (by omega)).symm
  have hc := (x k).val_lt
  omega

end IBWS
