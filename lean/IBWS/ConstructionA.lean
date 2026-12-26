module

public import IBWS.Dimension
public import IBWS.WeightsA
public import IBWS.TwoPoint

@[expose] public section

/-! # One witness for all the conclusions of Theorem A -/

namespace IBWS
noncomputable section

/-- The stronger version also records the inverse on every coordinate,
strictly positive weights, and both characterizations of transitivity. -/
structure SystemA (P A B : ℤ → Fibre →L[ℂ] Fibre) (T R : Space →L[ℂ] Space) : Prop
    extends TwoPointData aA P A B where
  right : ∀ (f : Space) (i : ℤ), T f (i+1) = A i (f i)
  left : ∀ (f : Space) (i : ℤ), R f i = B i (f (i+1))
  rt : R ∘L T = 1
  tr : T ∘L R = 1
  normT : ‖T‖ = 1
  normR : ‖R‖ = 65536
  positive : ∀ i, (A i).IsPositive
  order : ∀ i, (65536 : ℂ)⁻¹ • (1 : Fibre →L[ℂ] Fibre) ≤ A i ∧ A i ≤ 1
  sep : Separates T
  dense : Transitive T
  hyper : TrivialHyperlat T

theorem theoremA_full :
    ∃ (P A B : ℤ → Fibre →L[ℂ] Fibre) (T R : Space →L[ℂ] Space), SystemA P A B T R := by
  obtain ⟨P,A,B,h⟩ := twoPointData aA aA_measurable aA_cases aA_one aA_small
  obtain ⟨T,R,hT,hR,rt,tr,t,r,t',r'⟩ :=
    exists_shift A B 1 65536 (by norm_num) (by norm_num)
      (fun i => (h.normA i).le) (fun i => (h.normB i).le) h.ba h.ab
  have hs : Separates T := by
    apply separatesA
    intro f i
    rw [hT]
    exact h.mult i (f i)
  exact ⟨P,A,B,T,R,h,hT,hR,rt,tr,le_antisymm t ((h.normA 0).symm.le.trans (t' 0)),
    le_antisymm r ((h.normB 0).symm.le.trans (r' 0)), h.positive, h.orderBounds, hs,
    hs.trivial.transitive, hs.trivial⟩

theorem witnessA : TwoPointExample Fibre := by
  obtain ⟨P,A,B,T,R,h⟩ := theoremA_full
  exact ⟨P,A,T,R,h.proj,h.pcomm,h.formula,h.acomm,h.right,h.rt,h.tr,h.normT,h.normR,h.hyper⟩

end
end IBWS
