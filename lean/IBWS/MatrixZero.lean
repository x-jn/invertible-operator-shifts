module

public import IBWS.ConstructionA
public import IBWS.FibreSpec

@[expose] public section

/-! # From the central block to the whole commutant

Compact members of the commutant form a two-sided ideal. Consequently,
testing the central block on every member of this ideal also tests the
matrix coefficients between two commutant orbits. -/

namespace IBWS

variable {P A B : ℤ → FibreOp} {T R : ShiftOp}

private theorem comp_commutes {C D : ShiftOp}
    (hC : C ∘L T = T ∘L C) (hD : D ∘L T = T ∘L D) :
    (C ∘L D) ∘L T = T ∘L (C ∘L D) := by
  rw [ContinuousLinearMap.comp_assoc, hD, ← ContinuousLinearMap.comp_assoc, hC,
    ContinuousLinearMap.comp_assoc]

/-- In the transitive example the vanishing of the central block of every
compact member of the commutant forces all those operators to vanish. -/
theorem noCompact_of_origin (hs : SystemA P A B T R)
    (h0 : ∀ D : ShiftOp, IsCompactOperator D → D ∘L T = T ∘L D →
      ∀ v : Fibre, D (lp.single 2 0 v) 0 = 0) : NoCompact T := by
  have hn : ∃ v : Fibre, v ≠ 0 := by
    by_contra! h
    exact (hs.proj 0).1 (ContinuousLinearMap.ext fun v => h (P 0 v))
  obtain ⟨v,hv⟩ := hn
  let e : Space := lp.single 2 0 v
  have he : e ≠ 0 := by
    intro h
    exact hv ((lp.single_apply_self (E := fun _ : ℤ => Fibre) 2 0 v).symm.trans
      (congrArg (fun x : Space => x 0) h))
  have hz (D : ShiftOp) (hc : IsCompactOperator D) (hd : D ∘L T = T ∘L D) :
      D e = 0 := by
    by_contra h
    obtain ⟨C,hC,hne⟩ := hs.sep (D e) e h he
    have hblock : C (D e) 0 = 0 :=
      h0 (C ∘L D) (hc.clm_comp C) (comp_commutes hC hd) v
    exact hne ((lp.inner_single_left 0 v (C (D e))).trans (by rw [hblock, inner_zero_right]))
  intro D hc hd
  have hsub : (orbit T e : Set Space) ⊆ {x | D x = 0} := by
    rintro _ ⟨C,hC,rfl⟩
    exact hz (D ∘L C) (hc.comp_clm C) (comp_commutes hd hC)
  exact ContinuousLinearMap.ext fun x =>
    closure_minimal hsub (isClosed_eq D.continuous continuous_const) (hs.dense e he x)

end IBWS
