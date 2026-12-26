module

public import IBWS.Overlap
public import IBWS.Pair
public import IBWS.Localization
public import IBWS.Transitivity

@[expose] public section

/-! # Reduction to scalar uniqueness

The two positive-measure sets are fixed before choosing the translation.
Only the integer-indexed equations are intersected after localization. -/

open MeasureTheory
namespace IBWS

/-- A bound uniform over all fibres with the stated prefix tolerance. -/
def PrefixBound (w : X → ℤ → ℝ) : Prop :=
  ∀ m : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ x y : X, Late x y m → ∀ i, w y i ≤ K * w x i

theorem separates_of_unique {w : X → ℤ → ℝ} {s : ℝ} {T : V₂ μX →L[ℂ] V₂ μX}
    (hw : UniformWeights w) (hT : Realizes T w s) (hp : PrefixBound w)
    (huq : ∀ (x y : X) (m : ℕ), Late x y m →
      ∀ F b : ℤ → ℂ, ConvPair (w x) (w y) F b → False) : Separates T := by
  intro f u hf hu
  by_contra! h
  obtain ⟨i, hA, ha⟩ := nonzero_coord hf
  obtain ⟨j, hB, hb⟩ := nonzero_coord hu
  obtain ⟨m,τ,D,hτ,hD,hpos,hlate⟩ := overlap _ _ hA hB ha hb
  obtain ⟨K,hK,hbound⟩ := hp m
  have loc := localized hw hT hτ hD
    ⟨K,hK,fun y hy => hbound (τ y) y (hlate y hy)⟩ f u h
  have hsq : ∀ᵐ y ∂μX, Summable (fun k : ℤ => ‖(f k) (τ y)‖ ^ 2) :=
    hτ.quasiMeasurePreserving.ae (ae_l2 f)
  obtain ⟨y,⟨⟨hyu,hyD⟩,hyf⟩,hzero,hfy,huy⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
      (ae_restrict_of_ae (loc.and (hsq.and (ae_l2 u))))
  obtain ⟨F,b,hpair⟩ := make_pair (w (τ y)) (w y) (hw.1 (τ y)) (hw.1 y)
    (fun k => (f k) (τ y)) (fun k => (u k) y) hfy huy
    ⟨i,hyf⟩ ⟨j,hyu⟩ (hzero hyD)
  exact huq (τ y) y m (hlate y hyD) F b hpair

end IBWS
