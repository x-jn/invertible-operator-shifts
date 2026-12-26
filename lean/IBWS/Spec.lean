module

public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

/- Fixed target. The hyperinvariance test ranges over the whole commutant. -/
open scoped ENNReal

namespace IBWS

abbrev Seq (H : Type) [NormedAddCommGroup H] := lp (fun _ : ℤ => H) 2

def TrivialHyperlat {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (T : V →L[ℂ] V) : Prop :=
  ∀ M : Submodule ℂ V, IsClosed (M : Set V) →
    (∀ B : V →L[ℂ] V, B ∘L T = T ∘L B → ∀ x ∈ M, B x ∈ M) →
    M = ⊥ ∨ M = ⊤

def TwoPointExample (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] : Prop :=
  ∃ (P A : ℤ → H →L[ℂ] H) (T R : Seq H →L[ℂ] Seq H),
    (∀ n : ℤ, P n ≠ 0 ∧ P n ≠ 1 ∧ P n ∘L P n = P n ∧
      ∀ v w : H, inner ℂ (P n v) w = inner ℂ v (P n w)) ∧
    (∀ m n : ℤ, P m ∘L P n = P n ∘L P m) ∧
    (∀ (n : ℤ) (v : H), A n v = P n v + (65536 : ℂ)⁻¹ • (v - P n v)) ∧
    (∀ m n : ℤ, A m ∘L A n = A n ∘L A m) ∧
    (∀ (x : Seq H) (n : ℤ), T x (n + 1) = A n (x n)) ∧
    (R ∘L T = 1) ∧ (T ∘L R = 1) ∧ ‖T‖ = 1 ∧ ‖R‖ = 65536 ∧
    TrivialHyperlat T

/-- No hypotheses. The fibre and the operators must actually be constructed. -/
def TheoremA : Prop :=
  ∃ (H : Type) (_g : NormedAddCommGroup H) (_i : InnerProductSpace ℂ H)
    (_c : CompleteSpace H), TopologicalSpace.SeparableSpace H ∧
    ¬ FiniteDimensional ℂ H ∧ TwoPointExample H

end IBWS
