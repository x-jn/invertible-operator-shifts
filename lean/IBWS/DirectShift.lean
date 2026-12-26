module

public import IBWS.DirectWeights
public import IBWS.Pair
public import IBWS.CurveCompare
public import IBWS.TorusOverlap
public import IBWS.Localization

@[expose] public section

/-! # Transitivity of the interpolated shift by two-sided truncation -/

open MeasureTheory
namespace IBWS.Interp

/-- Only the bilateral convolution and the two weighted norm bounds
are used after the localized pair has been chosen. -/
theorem curve_separates_direct {T : V₂ ν →L[ℂ] V₂ ν} (hT : Realizes T weights 1) :
    Separates T := by
  intro f u hf hu
  by_contra! h
  obtain ⟨i,hA,ha⟩ := nonzero_coord hf
  obtain ⟨j,hB,hb⟩ := nonzero_coord hu
  obtain ⟨m,τ,D,hτ,hD,hpos,hrise⟩ := torus_overlap _ _ hA hB ha hb
  have loc := localized weights_uniform hT hτ hD
    ⟨_,Real.exp_pos _,fun y hy => weights_le (hrise y hy)⟩ f u h
  have hsq : ∀ᵐ y ∂ν, Summable (fun k : ℤ => ‖(f k) (τ y)‖ ^ 2) :=
    hτ.quasiMeasurePreserving.ae (ae_l2 f)
  obtain ⟨y,⟨⟨hyu,hyD⟩,hyf⟩,hzero,hfy,huy⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
      (ae_restrict_of_ae (loc.and (hsq.and (ae_l2 u))))
  obtain ⟨F,b,hpair⟩ := make_pair (weights (τ y)) (weights y)
    (weights_uniform.1 (τ y)) (weights_uniform.1 y)
    (fun k => (f k) (τ y)) (fun k => (u k) y) hfy huy
    ⟨i,hyf⟩ ⟨j,hyu⟩ (hzero hyD)
  exact Direct.no_pair (amp_regular (digit_bounded (τ y))) (amp_regular (digit_bounded y))
    (fun p _ => amp_rises (hrise y hyD) p) hpair

end IBWS.Interp
