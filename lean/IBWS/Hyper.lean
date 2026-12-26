module

public import IBWS.StrongSpec
public import IBWS.Transitivity

@[expose] public section

/-! # Existence of a nontrivial closed hyperinvariant subspace -/

namespace IBWS
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {V : Op H}

theorem hasHyper_iff_not_trivial : HasHyper V ↔ ¬ TrivialHyperlat V := by
  constructor
  · rintro ⟨M,hM,h0,h1,h⟩ ht
    exact (ht M hM h).elim h0 h1
  · intro h
    unfold TrivialHyperlat at h
    push Not at h
    obtain ⟨M,hM,hinv,h0,h1⟩ := h
    exact ⟨M,hM,h0,h1,hinv⟩

theorem hasHyper_iff_not_separates [CompleteSpace H] : HasHyper V ↔ ¬ Separates V := by
  rw [hasHyper_iff_not_trivial, trivialHyperlat_iff_separates]

end IBWS
