module

public import IBWS.CurveCompare
public import IBWS.TorusOverlap
public import IBWS.CPair
public import IBWS.EVBridge
public import IBWS.Localization

@[expose] public section

/-! # Transitivity on the continuous product, conditional on the indicated external result -/

open MeasureTheory
namespace IBWS.Interp

theorem curve_separates (ev : EV58) {T : V₂ ν →L[ℂ] V₂ ν} (hT : Realizes T weights 1) :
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
  have hr := hrise y hyD
  obtain ⟨F,hf',⟨C,hC,hbound⟩,ht,hb'⟩ := make_ev_pair (w := v (amp (digit y)))
    (weights_uniform.1 (τ y)) (fun i => Real.exp_pos _) (translated_bound hr)
    hfy huy ⟨i,hyf⟩ ⟨j,hyu⟩ (by simpa only [reflected,neg_neg] using hzero hyD)
  obtain ⟨hfront,hrapid⟩ := front_rapid hr hC hbound
  exact ev_contradiction ev (amp_regular (digit_bounded y)) (amp_profile (digit_bounded y))
    hf' hfront hrapid ht hb'

end IBWS.Interp
