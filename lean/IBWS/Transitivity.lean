module

public import IBWS.Common
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

@[expose] public section

/-! # Separation, dense commutant orbits, and closed hyperinvariant subspaces -/

noncomputable section
open scoped InnerProductSpace
namespace IBWS

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The algebraic orbit of a single vector is already a linear subspace. -/
def orbit (T : E →L[ℂ] E) (f : E) : Submodule ℂ E where
  carrier := {v | ∃ C : E →L[ℂ] E, C ∘L T = T ∘L C ∧ C f = v}
  zero_mem' := ⟨0, by ext; simp, rfl⟩
  add_mem' := by
    rintro _ _ ⟨A,hA,rfl⟩ ⟨B,hB,rfl⟩
    refine ⟨A+B, ?_, rfl⟩
    ext x
    simpa using congrArg₂ (· + ·) (DFunLike.congr_fun hA x) (DFunLike.congr_fun hB x)
  smul_mem' := by
    rintro c _ ⟨A,hA,rfl⟩
    refine ⟨c • A, ?_, rfl⟩
    ext x
    simpa using congrArg (fun u : E => c • u) (DFunLike.congr_fun hA x)

def Transitive (T : E →L[ℂ] E) : Prop :=
  ∀ f : E, f ≠ 0 → Dense (orbit T f : Set E)

variable {T : E →L[ℂ] E}

theorem TrivialHyperlat.transitive (hT : TrivialHyperlat T) : Transitive T := by
  intro f hf
  let M := orbit T f
  have hfM : f ∈ M := ⟨1, by ext; simp, rfl⟩
  have hM : ∀ B : E →L[ℂ] E, B ∘L T = T ∘L B → ∀ x ∈ M.topologicalClosure,
      B x ∈ M.topologicalClosure := by
    intro B hB
    refine (show Set.MapsTo B (M : Set E) (M : Set E) from ?_).closure B.continuous
    rintro _ ⟨A,hA,rfl⟩
    refine ⟨B ∘L A, ?_, rfl⟩
    rw [ContinuousLinearMap.comp_assoc, hA, ← ContinuousLinearMap.comp_assoc, hB,
      ContinuousLinearMap.comp_assoc]
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply (hT M.topologicalClosure M.isClosed_topologicalClosure hM).resolve_left
  intro h
  exact hf (by simpa [h] using M.le_topologicalClosure hfM)

theorem Transitive.separates (hT : Transitive T) : Separates T := by
  intro f u hf hu
  by_contra! h
  have hz : (orbit T f : Set E) ⊆ {v | inner ℂ u v = 0} := by
    rintro _ ⟨A,hA,rfl⟩
    exact h A hA
  have hcl : IsClosed {v | inner ℂ u v = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  exact hu (inner_self_eq_zero.mp (closure_minimal hz hcl (hT f hf u)))

theorem Separates.trivial [CompleteSpace E] (hT : Separates T) : TrivialHyperlat T := by
  intro M hM hinv
  by_cases h0 : M = ⊥
  · exact Or.inl h0
  right
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have : CompleteSpace M := hM.completeSpace_coe
  apply Submodule.orthogonal_eq_bot_iff.mp
  by_contra hu
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu
  obtain ⟨C,hC,h⟩ := hT f u hf0 hu0
  exact h ((M.mem_orthogonal' u).mp hu _ (hinv C hC f hf))

theorem trivialHyperlat_iff_transitive [CompleteSpace E] :
    TrivialHyperlat T ↔ Transitive T :=
  ⟨TrivialHyperlat.transitive, fun h => h.separates.trivial⟩

theorem trivialHyperlat_iff_separates [CompleteSpace E] :
    TrivialHyperlat T ↔ Separates T :=
  ⟨fun h => h.transitive.separates, Separates.trivial⟩

end IBWS
